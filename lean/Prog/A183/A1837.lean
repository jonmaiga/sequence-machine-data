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
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C036
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C008
import Seq.B002.C000
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C001
import Seq.B005.C002
import Seq.B008.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C019
import Seq.Opaque.C020
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A183701: Number of (n+1) X (n+1) 0..3 arrays with every 2 X 2 subblock nonsingular.

The programs for A183701, there is no canonical definition to state claims against.
-/

/-! ## A183701.P408648333162750061

`A183710((n+1)²+n²)`
-/

namespace A183701.P408648333162750061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 ((n + 1) ^ 2 + n ^ 2)

end

end A183701.P408648333162750061

/-! ## A183701.P178672605066115655

`record[gcd(A114327(n), A183710(n+1))]`
-/

namespace A183701.P178672605066115655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A183710 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183701.P178672605066115655

/-!
# A183702: Number of (n+1) X 2 0..3 arrays with every 2 X 2 subblock nonsingular.

The programs for A183702, there is no canonical definition to state claims against.
-/

/-! ## A183702.P7522564523325336825

`ogf((192+360x)/(1-11x-24x^2))`
-/

namespace A183702.P7522564523325336825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [192, 360] [1, -11, -24] n

end

end A183702.P7522564523325336825

/-! ## A183702.P1372881830943625180

`A183710(∑[n]+1)`
-/

namespace A183702.P1372881830943625180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183702.P1372881830943625180

/-! ## A183702.P7346663220375128191

`record[root(A183710(n+1), A059268(n))]`
-/

namespace A183702.P7346663220375128191
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183710 (n + 1) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183702.P7346663220375128191

/-! ## A183702.P6225975390032767733

`record[root(A183710(n+1), A002260(n+1))]`
-/

namespace A183702.P6225975390032767733
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183710 (n + 1) : ℝ) ^ (1 / (A002260 (n + 1) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183702.P6225975390032767733

/-!
# A183703: Number of (n+1) X 3 0..3 arrays with every 2 X 2 subblock nonsingular.

The programs for A183703, there is no canonical definition to state claims against.
-/

/-! ## A183703.P12811979194521156096

`A183710(∑[n+1]+2)`
-/

namespace A183703.P12811979194521156096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183703.P12811979194521156096

/-! ## A183703.P10774540130423990693

`record[root(A183710(n+2), A059268(n))]`
-/

namespace A183703.P10774540130423990693
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183710 (n + 2) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183703.P10774540130423990693

/-! ## A183703.P88863013713348867

`record[A183710(Δ[A003453(n+5)])]`
-/

namespace A183703.P88863013713348867
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183703.P88863013713348867

/-! ## A183703.P14910058519217885562

`record[A183710(record[A316669(n+2)])]`
-/

namespace A183703.P14910058519217885562
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316669 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183703.P14910058519217885562

/-! ## A183703.P4746631712710041674

`record[A183710(A198453(n+1))]`
-/

namespace A183703.P4746631712710041674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (A198453 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183703.P4746631712710041674

/-!
# A183704: Number of (n+1)X4 0..3 arrays with every 2X2 subblock nonsingular.

The programs for A183704, there is no canonical definition to state claims against.
-/

/-! ## A183704.P6453219912227127059

`A183710(∑[n+2]+4)`
-/

namespace A183704.P6453219912227127059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183704.P6453219912227127059

/-!
# A183705: Number of (n+1)X5 0..3 arrays with every 2X2 subblock nonsingular.

The programs for A183705, there is no canonical definition to state claims against.
-/

/-! ## A183705.P1958279380751338686

`A183710(A055999(n)+10)`
-/

namespace A183705.P1958279380751338686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (A055999 n + 10).toNat

end

end A183705.P1958279380751338686

/-! ## A183705.P7822838298206325142

`A183710(A155212(n)+5)`
-/

namespace A183705.P7822838298206325142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183710 (A155212 n + 5).toNat

end

end A183705.P7822838298206325142

/-!
# A183711: 1/20 of the number of (n+1) X (n+1) 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183711, there is no canonical definition to state claims against.
-/

/-! ## A183711.P3983212621558092142

`A183719(∑[4*n]+1)`
-/

namespace A183711.P3983212621558092142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183719 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183711.P3983212621558092142

/-!
# A183712: 1/20 of the number of (n+1) X 3 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183712, the canonical program `A183712.P17767484336011408450` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183712 has offset 1).

The definition of A183712 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183712.P6297323751471549703

`ogf((5+2x-2x^2)/(1-3x-x^2+x^3))`
-/

namespace A183712.P6297323751471549703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, 2, -2] [1, -3, -1, 1] n

end

end A183712.P6297323751471549703

namespace A183712

/-- `ogf((5+2x-2x^2)/(1-3x-x^2+x^3))` -/
def P6297323751471549703.Spec : Prop :=
  ∀ n, P6297323751471549703.a n = A183712 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6297323751471549703.correct : P6297323751471549703.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183712, Nat.add_sub_cancel, A183712.P6297323751471549703.a, A183712.P17767484336011408450.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183712

/-! ## A183712.P17767484336011408450

`3*a(n-1)+a(n-2)-a(n-3)` with `a(0)=5, a(1)=17, a(2)=54`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183712

/-- `3*a(n-1)+a(n-2)-a(n-3)` -/
def P17767484336011408450.Spec : Prop :=
  ∀ n, P17767484336011408450.a n = A183712 (n + 1)

theorem P17767484336011408450.correct : P17767484336011408450.Spec := by
  intro n
  simp only [A183712, Nat.add_sub_cancel]

end A183712

/-! ## A183712.P5472637559408162763

`A030186(n+1)+A033505(n+1)`
-/

namespace A183712.P5472637559408162763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030186 (n + 1) + A033505 (n + 1)

end

end A183712.P5472637559408162763

namespace A183712

/-- `A030186(n+1)+A033505(n+1)` -/
def P5472637559408162763.Spec : Prop :=
  ∀ n, P5472637559408162763.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5472637559408162763.correct : P5472637559408162763.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P5472637559408162763.a, A183712.P17767484336011408450.a] [A030186, A030186.P5552931916037222847.a, A033505, A033505.P10349863168395895412.a]

end A183712

/-! ## A183712.P3644296477879694191

`A030186(n+2)-a(n-1)` with `a(0)=5`
-/

namespace A183712.P3644296477879694191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A030186 (n + 2) - a (n - 1)

end

end A183712.P3644296477879694191

namespace A183712

/-- `A030186(n+2)-a(n-1)` -/
def P3644296477879694191.Spec : Prop :=
  ∀ n, P3644296477879694191.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3644296477879694191.correct : P3644296477879694191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P3644296477879694191.a, A183712.P17767484336011408450.a] [A030186, A030186.P5552931916037222847.a]

end A183712

/-! ## A183712.P16851138183866333616

`A181301(n+2)-A033505(n)`
-/

namespace A183712.P16851138183866333616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181301 (n + 2) - A033505 n

end

end A183712.P16851138183866333616

namespace A183712

/-- `A181301(n+2)-A033505(n)` -/
def P16851138183866333616.Spec : Prop :=
  ∀ n, P16851138183866333616.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16851138183866333616.correct : P16851138183866333616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P16851138183866333616.a, A183712.P17767484336011408450.a] [A033505, A033505.P10349863168395895412.a, A181301, A181301.P1335141616400074036.f1, A181301.P1335141616400074036.a]

end A183712

/-! ## A183712.P5571161593400336228

`A033505(n+1)+Δ[A033505(n)]`
-/

namespace A183712.P5571161593400336228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033505 (n + 1) + (f1 (n + 1) - f1 n)

end

end A183712.P5571161593400336228

namespace A183712

/-- `A033505(n+1)+Δ[A033505(n)]` -/
def P5571161593400336228.Spec : Prop :=
  ∀ n, P5571161593400336228.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5571161593400336228.correct : P5571161593400336228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P5571161593400336228.f1, A183712.P5571161593400336228.a, A183712.P17767484336011408450.a] [A033505, A033505.P10349863168395895412.a]

end A183712

/-! ## A183712.P15906654485571270003

`∑[A030186(n)]+2*A030186(n+1)`
-/

namespace A183712.P15906654485571270003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030186 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * A030186 (n + 1)

end

end A183712.P15906654485571270003

namespace A183712

/-- `∑[A030186(n)]+2*A030186(n+1)` -/
def P15906654485571270003.Spec : Prop :=
  ∀ n, P15906654485571270003.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15906654485571270003.correct : P15906654485571270003.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P15906654485571270003.f1, A183712.P15906654485571270003.a, A183712.P17767484336011408450.a] [A030186, A030186.P5552931916037222847.a]

end A183712

/-! ## A183712.P16907948900293521518

`A181301(n+2)-A365967(2*n+1)`
-/

namespace A183712.P16907948900293521518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181301 (n + 2) - A365967 (2 * n + 1)

end

end A183712.P16907948900293521518

namespace A183712

/-- `A181301(n+2)-A365967(2*n+1)` -/
def P16907948900293521518.Spec : Prop :=
  ∀ n, P16907948900293521518.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16907948900293521518.correct : P16907948900293521518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P16907948900293521518.a, A183712.P17767484336011408450.a] [A181301, A181301.P1335141616400074036.f1, A181301.P1335141616400074036.a, A365967, A365967.P7090874062961927176.a]

end A183712

/-! ## A183712.P9119213653914764944

`A316726(n+1)+A316726(n)-A030186(n)`
-/

namespace A183712.P9119213653914764944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316726 (n + 1) + (A316726 n - A030186 n)

end

end A183712.P9119213653914764944

namespace A183712

/-- `A316726(n+1)+A316726(n)-A030186(n)` -/
def P9119213653914764944.Spec : Prop :=
  ∀ n, P9119213653914764944.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9119213653914764944.correct : P9119213653914764944.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P9119213653914764944.a, A183712.P17767484336011408450.a] [A030186, A030186.P5552931916037222847.a, A316726, A316726.P609439699001129141.a]

end A183712

/-! ## A183712.P1281278392547402845

`A220563(n+1)+A220563(n+2)-A030186(n)`
-/

namespace A183712.P1281278392547402845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220563 (n + 1) + (A220563 (n + 2) - A030186 n)

end

end A183712.P1281278392547402845

namespace A183712

/-- `A220563(n+1)+A220563(n+2)-A030186(n)` -/
def P1281278392547402845.Spec : Prop :=
  ∀ n, P1281278392547402845.a n = A183712 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1281278392547402845.correct : P1281278392547402845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P1281278392547402845.a, A183712.P17767484336011408450.a] [A030186, A030186.P5552931916037222847.a, A220563, A220563.P1251323492166087584.a]

end A183712

/-! ## A183712.P1276080527614361470

`Δ[Δ[A030186(n+1)/2]]`
-/

namespace A183712.P1276080527614361470
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030186 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183712.P1276080527614361470

namespace A183712

/-- `Δ[Δ[A030186(n+1)/2]]` -/
def P1276080527614361470.Spec : Prop :=
  ∀ n, P1276080527614361470.a n = (A183712 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1276080527614361470.correct : P1276080527614361470.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183712] [A183712.P1276080527614361470.f2, A183712.P1276080527614361470.f1, A183712.P1276080527614361470.a, A183712.P17767484336011408450.a] [A030186, A030186.P5552931916037222847.a]

end A183712

/-!
# A183713: 1/20 of the number of (n+1) X 4 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183713, the canonical program `A183713.P8890872339014886556` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183713 has offset 1).

The definition of A183713 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 158 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183713.P8890872339014886556

`ogf((12+30x-4x^2-38x^3-8x^4+4x^5)/(1-2x-10x^2+10x^4+2x^5-x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183713

/-- `ogf((12+30x-4x^2-38x^3-8x^4+4x^5)/(1-2x-10x^2+10x^4+2x^5-x^6))` -/
def P8890872339014886556.Spec : Prop :=
  ∀ n, P8890872339014886556.a n = A183713 (n + 1)

theorem P8890872339014886556.correct : P8890872339014886556.Spec := by
  intro n
  simp only [A183713, Nat.add_sub_cancel]

end A183713

/-! ## A183713.P10388373169642167237

`A183719(∑[n+2]+4)`
-/

namespace A183713.P10388373169642167237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183719 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183713.P10388373169642167237

namespace A183713

/-- `A183719(∑[n+2]+4)` -/
def P10388373169642167237.Spec : Prop :=
  ∀ n, P10388373169642167237.a n = A183713 (n + 1)

end A183713

/-!
# A183714: 1/20 of the number of (n+1) X 5 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183714, there is no canonical definition to state claims against.
-/

/-! ## A183714.P15720762453364726899

`A183719(∑[n+5]+5-2*n)`
-/

namespace A183714.P15720762453364726899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183719 (∑ j ∈ Finset.range (n + 1), f1 j + 5 - 2 * n)

end

end A183714.P15720762453364726899

/-!
# A183715: 1/20 of the number of (n+1) X 6 0..4 arrays with every 2X2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183715, there is no canonical definition to state claims against.
-/

/-! ## A183715.P12502687143342372020

`A183719(A374005(n+1))`
-/

namespace A183715.P12502687143342372020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183719 (A374005 (n + 1)).toNat

end

end A183715.P12502687143342372020

/-!
# A183717: 1/20 of the number of (n+1) X 8 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183717, there is no canonical definition to state claims against.
-/

/-! ## A183717.P412935069494144935

`A183719(A374008(n+1))`
-/

namespace A183717.P412935069494144935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183719 (A374008 (n + 1)).toNat

end

end A183717.P412935069494144935

/-!
# A183718: 1/20 of the number of (n+1) X 9 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183718, there is no canonical definition to state claims against.
-/

/-! ## A183718.P12873994974251931221

`A183719(A374009(n+1))`
-/

namespace A183718.P12873994974251931221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183719 (A374009 (n + 1)).toNat

end

end A183718.P12873994974251931221

/-!
# A183719: T(n,k) = 1/20 of the number of (n+1) X (k+1) 0..4 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease.

The programs for A183719, there is no canonical definition to state claims against.
-/

/-! ## A183719.P2992397465436339636

`A317118(A032555(n+1))+A141678(n+1)`
-/

namespace A183719.P2992397465436339636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317118 (A032555 (n + 1)).toNat + A141678 (n + 1)

end

end A183719.P2992397465436339636

/-!
# A183720: 1/12 the number of (n+1) X (n+1) 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183720, there is no canonical definition to state claims against.
-/

/-! ## A183720.P3307054212660013913

`A183729(∑[4*n]+1)`
-/

namespace A183720.P3307054212660013913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183720.P3307054212660013913

/-!
# A183721: 1/12 the number of (n+1) X 2 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183721, the canonical program `A183721.P5391968255876009605` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183721 has offset 1).

The definition of A183721 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183721.P5391968255876009605

`ogf((x+4x^2+2x^3-4x^4+x^5)/(1-8x+11x^2+23x^3-6x^4-7x^5+2x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183721

/-- `ogf((x+4x^2+2x^3-4x^4+x^5)/(1-8x+11x^2+23x^3-6x^4-7x^5+2x^6))` -/
def P5391968255876009605.Spec : Prop :=
  ∀ n, P5391968255876009605.a n = A183721 (n + 1)

theorem P5391968255876009605.correct : P5391968255876009605.Spec := by
  intro n
  simp only [A183721, Nat.add_sub_cancel]

end A183721

/-! ## A183721.P7940299198299021781

`A183729(∑[n]+1)`
-/

namespace A183721.P7940299198299021781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183721.P7940299198299021781

namespace A183721

/-- `A183729(∑[n]+1)` -/
def P7940299198299021781.Spec : Prop :=
  ∀ n, P7940299198299021781.a n = A183721 (n + 1)

end A183721

/-! ## A183721.P7581369656733492508

`record[A010054(n)*A183729(n+1)]`
-/

namespace A183721.P7581369656733492508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183729 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183721.P7581369656733492508

namespace A183721

/-- `record[A010054(n)*A183729(n+1)]` -/
def P7581369656733492508.Spec : Prop :=
  ∀ n, P7581369656733492508.a n = A183721 (n + 1)

end A183721

/-! ## A183721.P2398381445894171322

`record[A183729(n+1)/A010048(n)]`
-/

namespace A183721.P2398381445894171322
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183729 (n + 1) : ℚ) / (A010048 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183721.P2398381445894171322

namespace A183721

/-- `record[A183729(n+1)/A010048(n)]` -/
def P2398381445894171322.Spec : Prop :=
  ∀ n, P2398381445894171322.a n = (A183721 (n + 1) : ℚ)

end A183721

/-! ## A183721.P14792412840376605703

`record[A183729(n+1)/A022166(n)]`
-/

namespace A183721.P14792412840376605703
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183729 (n + 1) : ℚ) / (A022166 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183721.P14792412840376605703

namespace A183721

/-- `record[A183729(n+1)/A022166(n)]` -/
def P14792412840376605703.Spec : Prop :=
  ∀ n, P14792412840376605703.a n = (A183721 (n + 1) : ℚ)

end A183721

/-!
# A183722: 1/12 the number of (n+1) X 3 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183722, the canonical program `A183722.P17616961307318316149` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183722 has offset 1).

The definition of A183722 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183722.P17616961307318316149

`ogf((1-12x+37x^2+169x^3-113x^4-68x^5+18x^6+15x^7-x^8-x^9)/(1-14x+36x^2+115x^3-125x^4-164x^5+155x^6+29x^7-34x^8-x^9+2x^10))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183722

/-- `ogf((1-12x+37x^2+169x^3-113x^4-68x^5+18x^6+15x^7-x^8-x^9)/(1-14x+36x^2+115x^3-125x^4-164x^5+155x^6+29x^7-34x^8-x^9+2x^10))` -/
def P17616961307318316149.Spec : Prop :=
  ∀ n, P17616961307318316149.a n = A183722 (n + 1)

theorem P17616961307318316149.correct : P17616961307318316149.Spec := by
  intro n
  simp only [A183722, Nat.add_sub_cancel]

end A183722

/-! ## A183722.P5230682670040019819

`A183729(∑[n+1]+2)`
-/

namespace A183722.P5230682670040019819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183722.P5230682670040019819

namespace A183722

/-- `A183729(∑[n+1]+2)` -/
def P5230682670040019819.Spec : Prop :=
  ∀ n, P5230682670040019819.a n = A183722 (n + 1)

end A183722

/-! ## A183722.P15409594142738488719

`record[A010054(n)*A183729(n+2)]`
-/

namespace A183722.P15409594142738488719
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183729 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183722.P15409594142738488719

namespace A183722

/-- `record[A010054(n)*A183729(n+2)]` -/
def P15409594142738488719.Spec : Prop :=
  ∀ n, P15409594142738488719.a n = A183722 (n + 1)

end A183722

/-! ## A183722.P9805185065611375018

`record[A183729(n+3)/A049460(n)]`
-/

namespace A183722.P9805185065611375018
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183729 (n + 3) : ℚ) / (A049460 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183722.P9805185065611375018

namespace A183722

/-- `record[A183729(n+3)/A049460(n)]` -/
def P9805185065611375018.Spec : Prop :=
  ∀ n, P9805185065611375018.a n = (A183722 (n + 1) : ℚ)

end A183722

/-! ## A183722.P4942439407138829281

`record[gcd(A002262(n), A183729(n+2))]`
-/

namespace A183722.P4942439407138829281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A183729 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183722.P4942439407138829281

namespace A183722

/-- `record[gcd(A002262(n), A183729(n+2))]` -/
def P4942439407138829281.Spec : Prop :=
  ∀ n, (P4942439407138829281.a n : ℤ) = A183722 (n + 1)

end A183722

/-!
# A183723: 1/12 the number of (n+1) X 4 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183723, there is no canonical definition to state claims against.
-/

/-! ## A183723.P3001110123434740591

`A183729(∑[n+2]+4)`
-/

namespace A183723.P3001110123434740591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183723.P3001110123434740591

/-!
# A183724: 1/12 the number of (n+1) X 5 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183724, there is no canonical definition to state claims against.
-/

/-! ## A183724.P9532031524649955871

`A183729(A055999(n)+10)`
-/

namespace A183724.P9532031524649955871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A055999 n + 10).toNat

end

end A183724.P9532031524649955871

/-! ## A183724.P2344292616608354947

`A183729(A141214(n+1))`
-/

namespace A183724.P2344292616608354947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A141214 (n + 1)).toNat

end

end A183724.P2344292616608354947

/-!
# A183725: 1/12 the number of (n+1) X 6 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183725, there is no canonical definition to state claims against.
-/

/-! ## A183725.P7029998927322941047

`A183729(A155212(n)+13)`
-/

namespace A183725.P7029998927322941047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A155212 n + 13).toNat

end

end A183725.P7029998927322941047

/-! ## A183725.P4086820543161622152

`A183729(Δ[A264443(n)])`
-/

namespace A183725.P4086820543161622152
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (f1 (n + 1) - f1 n).toNat

end

end A183725.P4086820543161622152

/-!
# A183726: 1/12 the number of (n+1) X 7 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183726, there is no canonical definition to state claims against.
-/

/-! ## A183726.P533174424305061952

`A183729(A056115(n)+21)`
-/

namespace A183726.P533174424305061952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A056115 n + 21).toNat

end

end A183726.P533174424305061952

/-! ## A183726.P7554519119671811929

`A183729(A374007(n+1))`
-/

namespace A183726.P7554519119671811929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A374007 (n + 1)).toNat

end

end A183726.P7554519119671811929

/-!
# A183727: 1/12 the number of (n+1) X 8 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183727, there is no canonical definition to state claims against.
-/

/-! ## A183727.P7309145277909916407

`A183729(eq[11, A066657(n)])`
-/

namespace A183727.P7309145277909916407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066657 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A183727.P7309145277909916407

/-! ## A183727.P11423857237909701518

`A183729(A374008(n+1))`
-/

namespace A183727.P11423857237909701518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A374008 (n + 1)).toNat

end

end A183727.P11423857237909701518

/-!
# A183728: 1/12 the number of (n+1) X 9 0..5 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183728, there is no canonical definition to state claims against.
-/

/-! ## A183728.P5340431314657105843

`A183729(A374009(n+1))`
-/

namespace A183728.P5340431314657105843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183729 (A374009 (n + 1)).toNat

end

end A183728.P5340431314657105843

/-!
# A183730: 1/16 the number of (n+1) X 2 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183730, there is no canonical definition to state claims against.
-/

/-! ## A183730.P7587299371231170245

`A183738(∑[n]+1)`
-/

namespace A183730.P7587299371231170245
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183730.P7587299371231170245

/-! ## A183730.P44056631831244057

`record[A183738(n+1)/A154984(n)]`
-/

namespace A183730.P44056631831244057
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A183738 (n + 1) : ℚ) / (A154984 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183730.P44056631831244057

/-! ## A183730.P17878029086916333873

`record[gcd(A002262(n), A183738(n+1))]`
-/

namespace A183730.P17878029086916333873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A183738 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183730.P17878029086916333873

/-!
# A183731: 1/16 the number of (n+1) X 3 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183731, there is no canonical definition to state claims against.
-/

/-! ## A183731.P11947613886338336482

`A183738(∑[n+1]+2)`
-/

namespace A183731.P11947613886338336482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183731.P11947613886338336482

/-! ## A183731.P10956426387573115999

`record[gcd(A002262(n), A183738(n+2))]`
-/

namespace A183731.P10956426387573115999
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A183738 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183731.P10956426387573115999

/-!
# A183732: 1/16 the number of (n+1) X 4 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183732, there is no canonical definition to state claims against.
-/

/-! ## A183732.P665497209945912666

`A183738(∑[n+2]+4)`
-/

namespace A183732.P665497209945912666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183732.P665497209945912666

/-!
# A183733: 1/16 the number of (n+1) X 5 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183733, there is no canonical definition to state claims against.
-/

/-! ## A183733.P4394221899220227530

`A183738(A052905(n)+9)`
-/

namespace A183733.P4394221899220227530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (A052905 n + 9).toNat

end

end A183733.P4394221899220227530

/-!
# A183734: 1/16 the number of (n+1) X 6 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183734, there is no canonical definition to state claims against.
-/

/-! ## A183734.P5950020930004931286

`A183738(A374005(n+1))`
-/

namespace A183734.P5950020930004931286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (A374005 (n + 1)).toNat

end

end A183734.P5950020930004931286

/-! ## A183734.P16989565057030164510

`A183738(Δ[A264443(n)])`
-/

namespace A183734.P16989565057030164510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (f1 (n + 1) - f1 n).toNat

end

end A183734.P16989565057030164510

/-!
# A183735: 1/16 the number of (n+1) X 7 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183735, there is no canonical definition to state claims against.
-/

/-! ## A183735.P13703669953887086375

`A183738(eq[4, A191532(n)]+2)`
-/

namespace A183735.P13703669953887086375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191532 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 2)

end

end A183735.P13703669953887086375

/-!
# A183736: 1/16 the number of (n+1) X 8 0..7 arrays with every 2 X 2 subblock strictly increasing clockwise or counterclockwise with one decrease, and at least two adjacent blocks having the same increasing direction.

The programs for A183736, there is no canonical definition to state claims against.
-/

/-! ## A183736.P10766846191325201889

`A183738(A034856(n+6)-4)`
-/

namespace A183736.P10766846191325201889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183738 (A034856 (n + 6) - 4).toNat

end

end A183736.P10766846191325201889

/-!
# A183739: Number of (n+1) X (n+1) 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183739, there is no canonical definition to state claims against.
-/

/-! ## A183739.P694067973064589573

`A183748((n+1)²+n²)`
-/

namespace A183739.P694067973064589573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 ((n + 1) ^ 2 + n ^ 2)

end

end A183739.P694067973064589573

/-!
# A183740: Number of (n+1) X 2 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183740, there is no canonical definition to state claims against.
-/

/-! ## A183740.P959241741209036605

`A183748(∑[n]+1)`
-/

namespace A183740.P959241741209036605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183740.P959241741209036605

/-! ## A183740.P7704183878702574018

`record[(2-A193592(n))*A183748(n+1)]`
-/

namespace A183740.P7704183878702574018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A193592 n) * A183748 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183740.P7704183878702574018

/-!
# A183741: Number of (n+1) X 3 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183741, there is no canonical definition to state claims against.
-/

/-! ## A183741.P11357981809324716772

`A183748(∑[n+1]+2)`
-/

namespace A183741.P11357981809324716772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183741.P11357981809324716772

/-! ## A183741.P18346116124101166551

`record[A183748(A112367(n)+2)]`
-/

namespace A183741.P18346116124101166551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (A112367 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183741.P18346116124101166551

/-! ## A183741.P5279998854726841817

`record[A183748(A193592(n)+A014132(n+1))]`
-/

namespace A183741.P5279998854726841817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (A193592 n + A014132 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183741.P5279998854726841817

/-! ## A183741.P14751785021619662334

`record[A183748(abs(A201163(n)))]`
-/

namespace A183741.P14751785021619662334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183741.P14751785021619662334

/-! ## A183741.P9370826378806034889

`record[A183748(A000096(val(n+1, 2)+1))]`
-/

namespace A183741.P9370826378806034889
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (A000096 (SequenceMachineLib.valuation (n + 1) 2 + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183741.P9370826378806034889

/-!
# A183742: Number of (n+1) X 4 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183742, there is no canonical definition to state claims against.
-/

/-! ## A183742.P15385119694493882430

`A183748(∑[n+2]+4)`
-/

namespace A183742.P15385119694493882430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183742.P15385119694493882430

/-!
# A183743: Number of (n+1) X 5 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183743, there is no canonical definition to state claims against.
-/

/-! ## A183743.P12003886801396586496

`A183748(A167614(n+2)+1)`
-/

namespace A183743.P12003886801396586496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (A167614 (n + 2) + 1).toNat

end

end A183743.P12003886801396586496

/-! ## A183743.P454149718797336312

`A183748(Δ[A034857(n+1)])`
-/

namespace A183743.P454149718797336312
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (f1 (n + 1) - f1 n).toNat

end

end A183743.P454149718797336312

/-!
# A183744: Number of (n+1) X 6 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183744, there is no canonical definition to state claims against.
-/

/-! ## A183744.P7427802255956581878

`A183748(∑[n+4]+11)`
-/

namespace A183744.P7427802255956581878
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (∑ j ∈ Finset.range (n + 1), f1 j + 11)

end

end A183744.P7427802255956581878

/-!
# A183745: Number of (n+1) X 7 0..2 arrays with equal numbers of 2 X 2 subblocks with sum over 4 and with sum under 4.

The programs for A183745, there is no canonical definition to state claims against.
-/

/-! ## A183745.P4313239076558543906

`A183748(eq[11, A099375(n)]+1)`
-/

namespace A183745.P4313239076558543906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183748 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A183745.P4313239076558543906

/-!
# A183749: Number of (n+1) X (n+1) 0..3 arrays with equal numbers of 2 X 2 subblocks with sum over 6 and with sum under 6.

The programs for A183749, there is no canonical definition to state claims against.
-/

/-! ## A183749.P875289736438575029

`A183756((n+1)²+n²)`
-/

namespace A183749.P875289736438575029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 ((n + 1) ^ 2 + n ^ 2)

end

end A183749.P875289736438575029

/-!
# A183750: Number of (n+1) X 2 0..3 arrays with equal numbers of 2 X 2 subblocks with sum over 6 and with sum under 6.

The programs for A183750, there is no canonical definition to state claims against.
-/

/-! ## A183750.P5550390299771451372

`A183756(∑[n]+1)`
-/

namespace A183750.P5550390299771451372
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183750.P5550390299771451372

/-! ## A183750.P12799757422216524287

`record[root(A183756(n+1), A008279(n))]`
-/

namespace A183750.P12799757422216524287
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183756 (n + 1) : ℝ) ^ (1 / (A008279 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183750.P12799757422216524287

/-! ## A183750.P795022355791264687

`record[root(A183756(n+1), A059268(n))]`
-/

namespace A183750.P795022355791264687
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183756 (n + 1) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183750.P795022355791264687

/-! ## A183750.P8262311268541603577

`record[root(A183756(n+1), A193738(n))]`
-/

namespace A183750.P8262311268541603577
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183756 (n + 1) : ℝ) ^ (1 / (A193738 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183750.P8262311268541603577

/-!
# A183751: Number of (n+1) X 3 0..3 arrays with equal numbers of 2 X 2 subblocks with sum over 6 and with sum under 6.

The programs for A183751, there is no canonical definition to state claims against.
-/

/-! ## A183751.P8438435170186511495

`A183756(∑[n+1]+2)`
-/

namespace A183751.P8438435170186511495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183751.P8438435170186511495

/-! ## A183751.P3135309550471839523

`record[A183756(A112367(n)+2)]`
-/

namespace A183751.P3135309550471839523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (A112367 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183751.P3135309550471839523

/-! ## A183751.P11562537325831350517

`record[root(A183756(n+2), A059268(n))]`
-/

namespace A183751.P11562537325831350517
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A183756 (n + 2) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183751.P11562537325831350517

/-! ## A183751.P4158906012884781072

`record[A183756(abs(A201163(n)))]`
-/

namespace A183751.P4158906012884781072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 |A201163 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183751.P4158906012884781072

/-! ## A183751.P3250185257198428671

`record[A183756(Δ[A003453(n+5)])]`
-/

namespace A183751.P3250185257198428671
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183751.P3250185257198428671

/-!
# A183752: Number of (n+1) X 4 0..3 arrays with equal numbers of 2 X 2 subblocks with sum over 6 and with sum under 6.

The programs for A183752, there is no canonical definition to state claims against.
-/

/-! ## A183752.P17023254273722231335

`A183756(∑[n+2]+4)`
-/

namespace A183752.P17023254273722231335
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183752.P17023254273722231335

/-!
# A183754: Number of (n+1) X 6 0..3 arrays with equal numbers of 2 X 2 subblocks with sum over 6 and with sum under 6.

The programs for A183754, there is no canonical definition to state claims against.
-/

/-! ## A183754.P1716117953339506859

`A183756(Δ[A023545(n+1)])`
-/

namespace A183754.P1716117953339506859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (f1 (n + 1) - f1 n).toNat

end

end A183754.P1716117953339506859

/-!
# A183755: Number of (n+1) X 7 0..3 arrays with equal numbers of 2 X 2 subblocks with sum over 6 and with sum under 6.

The programs for A183755, there is no canonical definition to state claims against.
-/

/-! ## A183755.P2599882563951844233

`A183756(eq[11, A099375(n)]+1)`
-/

namespace A183755.P2599882563951844233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099375 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183756 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A183755.P2599882563951844233

/-!
# A183757: Unlabeled super-Catalan numbers: patterns of nonintersecting chords joining unlabeled points on a circle.

The programs for A183757, there is no canonical definition to state claims against.
-/

/-! ## A183757.P12872814659191706537

`A117268(A030762(n+2))`
-/

namespace A183757.P12872814659191706537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117268 (A030762 (n + 2)).toNat

end

end A183757.P12872814659191706537

/-!
# A183758: Unlabeled super-Catalan numbers: patterns of nonintersecting chords joining unlabeled points on a flippable circle.

The programs for A183758, there is no canonical definition to state claims against.
-/

/-! ## A183758.P6447415119832669335

`A065361(A049449(n!))`
-/

namespace A183758.P6447415119832669335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065361 (A049449 (Nat.factorial n)).toNat

end

end A183758.P6447415119832669335

/-! ## A183758.P4442181427951616795

`A215406(A150272(n+1))`
-/

namespace A183758.P4442181427951616795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215406 (A150272 (n + 1)).toNat

end

end A183758.P4442181427951616795

/-! ## A183758.P7202384197766005608

`A089860(A007773(n+2))`
-/

namespace A183758.P7202384197766005608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089860 (A007773 (n + 2)).toNat

end

end A183758.P7202384197766005608

/-!
# A183761: Number of 2 X 2 nonsingular 0..n matrices with rows in increasing order.

The programs for A183761, the canonical program `A183761.P5340774791652619797` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183761 has offset 1).

The definition of A183761 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A062801, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A183761.P5340774791652619797

`A062801(n+1)/2`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A183761

/-- `A062801(n+1)/2` -/
def P5340774791652619797.Spec : Prop :=
  ∀ n, P5340774791652619797.a n = (A183761 (n + 1) : ℚ)

end A183761

/-! ## A183761.P12417280033156710005

`Δ[∑[A062801(n)]/2]`
-/

namespace A183761.P12417280033156710005
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062801 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A183761.P12417280033156710005

namespace A183761

/-- `Δ[∑[A062801(n)]/2]` -/
def P12417280033156710005.Spec : Prop :=
  ∀ n, P12417280033156710005.a n = (A183761 (n + 1) : ℚ)

end A183761

/-! ## A183761.P3590595224493523861

`(n+2)²²-A210290(n+1)`
-/

namespace A183761.P3590595224493523861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2) ^ 2 : ℤ) - A210290 (n + 1)

end

end A183761.P3590595224493523861

namespace A183761

/-- `(n+2)²²-A210290(n+1)` -/
def P3590595224493523861.Spec : Prop :=
  ∀ n, P3590595224493523861.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P4396526750861356264

`∑[2*(n+1)]²-A211058(n+1)`
-/

namespace A183761.P4396526750861356264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - A211058 (n + 1)

end

end A183761.P4396526750861356264

namespace A183761

/-- `∑[2*(n+1)]²-A211058(n+1)` -/
def P4396526750861356264.Spec : Prop :=
  ∀ n, P4396526750861356264.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P10024399684032736364

`A211059(n+1)+(2*n+3)*(n+1)²`
-/

namespace A183761.P10024399684032736364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211059 (n + 1) + ((2 * n + 3) * (n + 1) ^ 2 : ℤ)

end

end A183761.P10024399684032736364

namespace A183761

/-- `A211059(n+1)+(2*n+3)*(n+1)²` -/
def P10024399684032736364.Spec : Prop :=
  ∀ n, P10024399684032736364.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P8514937421360545118

`A210373(n+1)+A210372(n+1)`
-/

namespace A183761.P8514937421360545118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210373 (n + 1) + A210372 (n + 1)

end

end A183761.P8514937421360545118

namespace A183761

/-- `A210373(n+1)+A210372(n+1)` -/
def P8514937421360545118.Spec : Prop :=
  ∀ n, P8514937421360545118.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P2871002457643067885

`A210290(n+1)-A059306(n+1)`
-/

namespace A183761.P2871002457643067885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210290 (n + 1) - A059306 (n + 1)

end

end A183761.P2871002457643067885

namespace A183761

/-- `A210290(n+1)-A059306(n+1)` -/
def P2871002457643067885.Spec : Prop :=
  ∀ n, P2871002457643067885.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P12810506831738713038

`A000583(n+2)%A210290(n+1)`
-/

namespace A183761.P12810506831738713038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000583 (n + 2)) (A210290 (n + 1))

end

end A183761.P12810506831738713038

namespace A183761

/-- `A000583(n+2)%A210290(n+1)` -/
def P12810506831738713038.Spec : Prop :=
  ∀ n, P12810506831738713038.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P4328589621753172000

`A210372(n+1)+A210370(n+1)/2`
-/

namespace A183761.P4328589621753172000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A210372 (n + 1) : ℚ) + (A210370 (n + 1) : ℚ) / 2

end

end A183761.P4328589621753172000

namespace A183761

/-- `A210372(n+1)+A210370(n+1)/2` -/
def P4328589621753172000.Spec : Prop :=
  ∀ n, P4328589621753172000.a n = (A183761 (n + 1) : ℚ)

end A183761

/-! ## A183761.P10873239433718650703

`A210371(n+1)+A210373(n+1)-A059306(n+1)`
-/

namespace A183761.P10873239433718650703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210371 (n + 1) + (A210373 (n + 1) - A059306 (n + 1))

end

end A183761.P10873239433718650703

namespace A183761

/-- `A210371(n+1)+A210373(n+1)-A059306(n+1)` -/
def P10873239433718650703.Spec : Prop :=
  ∀ n, P10873239433718650703.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P1361682884420907998

`A210369(n+1)+A210370(n+1)-A210290(n+1)`
-/

namespace A183761.P1361682884420907998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210369 (n + 1) + (A210370 (n + 1) - A210290 (n + 1))

end

end A183761.P1361682884420907998

namespace A183761

/-- `A210369(n+1)+A210370(n+1)-A210290(n+1)` -/
def P1361682884420907998.Spec : Prop :=
  ∀ n, P1361682884420907998.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P4159275460701694669

`A210290(n+1)+A210372(n+1)-A210371(n+1)`
-/

namespace A183761.P4159275460701694669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210290 (n + 1) + (A210372 (n + 1) - A210371 (n + 1))

end

end A183761.P4159275460701694669

namespace A183761

/-- `A210290(n+1)+A210372(n+1)-A210371(n+1)` -/
def P4159275460701694669.Spec : Prop :=
  ∀ n, P4159275460701694669.a n = A183761 (n + 1)

end A183761

/-! ## A183761.P10261256948134880095

`A210369(n+1)+A210373(n+1)-A210371(n+1)`
-/

namespace A183761.P10261256948134880095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210369 (n + 1) + (A210373 (n + 1) - A210371 (n + 1))

end

end A183761.P10261256948134880095

namespace A183761

/-- `A210369(n+1)+A210373(n+1)-A210371(n+1)` -/
def P10261256948134880095.Spec : Prop :=
  ∀ n, P10261256948134880095.a n = A183761 (n + 1)

end A183761

/-!
# A183762: Number of 2 X 2 nonsingular 0..n matrices with rows and columns in increasing order.

The programs for A183762, there is no canonical definition to state claims against.
-/

/-! ## A183762.P5269048614499459965

`∑[∑[A328369(A080663(n+1))]]`
-/

namespace A183762.P5269048614499459965
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328369 (A080663 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183762.P5269048614499459965

/-!
# A183763: Number of 2 X 2 nonsingular 0..n matrices with a(1,1) <= a(1,2) <= a(2,1) <= a(2,2).

The programs for A183763, there is no canonical definition to state claims against.
-/

/-! ## A183763.P12295645897113677139

`∑[A008778(n)-A180772(n+1)]`
-/

namespace A183763.P12295645897113677139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008778 n - A180772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183763.P12295645897113677139

/-! ## A183763.P7420162472584666560

`A005582(n+1)-∑[A174088(n+1)]`
-/

namespace A183763.P7420162472584666560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005582 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183763.P7420162472584666560

/-! ## A183763.P7182424550644392271

`∑[∑[A034856(n+1)]-A180772(n+1)]`
-/

namespace A183763.P7182424550644392271
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034856 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A180772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183763.P7182424550644392271

/-! ## A183763.P8351808049685897631

`A007318(A052905(n+3))-A183764(n+1)`
-/

namespace A183763.P8351808049685897631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A052905 (n + 3)).toNat - A183764 (n + 1)

end

end A183763.P8351808049685897631

/-! ## A183763.P2434236291806363991

`A007318(eq[3, A219347(n)])-A183764(n+1)`
-/

namespace A183763.P2434236291806363991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n) - A183764 (n + 1)

end

end A183763.P2434236291806363991

/-!
# A183764: Number of 2 X 2 singular 0..n matrices with a(1,1) <= a(1,2) <= a(2,1) <= a(2,2).

The programs for A183764, the canonical program `A183764.P17512530686883695841` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183764 has offset 1).

The definition of A183764 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 200 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183764.P17512530686883695841

`∑[A180772(n+1)]+(n+2)²`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A183764

/-- `∑[A180772(n+1)]+(n+2)²` -/
def P17512530686883695841.Spec : Prop :=
  ∀ n, P17512530686883695841.a n = A183764 (n + 1)

theorem P17512530686883695841.correct : P17512530686883695841.Spec := by
  intro n
  simp only [A183764, Nat.add_sub_cancel]

end A183764

/-! ## A183764.P14279795465069275226

`∑[A174088(n+1)+2+n]+1`
-/

namespace A183764.P14279795465069275226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174088 (n + 1) + 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A183764.P14279795465069275226

namespace A183764

/-- `∑[A174088(n+1)+2+n]+1` -/
def P14279795465069275226.Spec : Prop :=
  ∀ n, P14279795465069275226.a n = A183764 (n + 1)

end A183764

/-! ## A183764.P7115733029781503848

`A253145(n+1)+∑[A174088(n+1)]`
-/

namespace A183764.P7115733029781503848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183764.P7115733029781503848

namespace A183764

/-- `A253145(n+1)+∑[A174088(n+1)]` -/
def P7115733029781503848.Spec : Prop :=
  ∀ n, P7115733029781503848.a n = A183764 (n + 1)

end A183764

/-! ## A183764.P11615508321411171599

`A000217(n+2)+∑[A174088(n+1)]`
-/

namespace A183764.P11615508321411171599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174088 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183764.P11615508321411171599

namespace A183764

/-- `A000217(n+2)+∑[A174088(n+1)]` -/
def P11615508321411171599.Spec : Prop :=
  ∀ n, P11615508321411171599.a n = A183764 (n + 1)

end A183764

/-! ## A183764.P11603593894742423637

`A000290(n+2)+∑[A180772(n+1)]`
-/

namespace A183764.P11603593894742423637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A183764.P11603593894742423637

namespace A183764

/-- `A000290(n+2)+∑[A180772(n+1)]` -/
def P11603593894742423637.Spec : Prop :=
  ∀ n, P11603593894742423637.a n = A183764 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11603593894742423637.correct : P11603593894742423637.Spec := by
  intro n
  simp only [A183764, Nat.add_sub_cancel, A183764.P11603593894742423637.f1, A183764.P11603593894742423637.a, A183764.P17512530686883695841.f1, A183764.P17512530686883695841.a, A000290, A000290.P12206242496348924484.a, A180772, A180772.P1089154253406948827.a, A174088, A174088.P3336557888488504044.a, A000188, A000188.P18128357374562736993.f1, A000188.P18128357374562736993.a, A018804, A018804.P4748681952283325633.f1, A018804.P4748681952283325633.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A183764

/-!
# A183766: 1/32 the number of (2n+1) X 4 binary arrays with equal numbers of 2 X 2 subblocks with sum mod two being 0 and 1.

The programs for A183766, there is no canonical definition to state claims against.
-/

/-! ## A183766.P10181874914932862309

`4^n*A028329(3*(n+1))`
-/

namespace A183766.P10181874914932862309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A028329 (3 * (n + 1))

end

end A183766.P10181874914932862309

/-! ## A183766.P4228407098511567208

`2*A000984(3*(n+1))*4^n`
-/

namespace A183766.P4228407098511567208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000984 (3 * (n + 1)) * (4 ^ n : ℤ))

end

end A183766.P4228407098511567208

/-! ## A183766.P393567084993545371

`A004171(n+1)*A187366(n)`
-/

namespace A183766.P393567084993545371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 (n + 1) * A187366 n

end

end A183766.P393567084993545371

/-! ## A183766.P1194176131992543115

`A000984(3*(n+1))*A004171(n)`
-/

namespace A183766.P1194176131992543115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (3 * (n + 1)) * A004171 n

end

end A183766.P1194176131992543115

/-! ## A183766.P14341696944327479404

`2*A000079(n)²*A066802(n+1)`
-/

namespace A183766.P14341696944327479404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000079 n ^ 2 * A066802 (n + 1)

end

end A183766.P14341696944327479404

/-!
# A183767: 1/32 the number of (n+1) X 5 binary arrays with equal numbers of 2 X 2 subblocks with sum mod two being 0 and 1.

The programs for A183767, there is no canonical definition to state claims against.
-/

/-! ## A183767.P5794286701757935182

`2^(n+1)*C(4*(n+1), 2*(n+1))`
-/

namespace A183767.P5794286701757935182
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1) * Nat.choose (4 * (n + 1)) (2 * (n + 1))

end

end A183767.P5794286701757935182

/-! ## A183767.P14625617019352383007

`2^(n+1)*A001448(n+1)`
-/

namespace A183767.P14625617019352383007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * A001448 (n + 1)

end

end A183767.P14625617019352383007

/-! ## A183767.P1837000273073619405

`2*A100033(n)*2^(n+1)`
-/

namespace A183767.P1837000273073619405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A100033 n * (2 ^ (n + 1) : ℤ)

end

end A183767.P1837000273073619405

/-! ## A183767.P8454381853855467128

`2^(n+1)*A000984(2*(n+1))`
-/

namespace A183767.P8454381853855467128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) * A000984 (2 * (n + 1))

end

end A183767.P8454381853855467128

/-! ## A183767.P6779847852192386340

`A001700(2*n+1)*2^(n+3)/2`
-/

namespace A183767.P6779847852192386340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001700 (2 * n + 1) * (2 ^ (n + 3) : ℤ) : ℚ) / 2

end

end A183767.P6779847852192386340

/-! ## A183767.P11140256653268002447

`A001700(Δ[n²])*A020707(n)`
-/

namespace A183767.P11140256653268002447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A020707 n

end

end A183767.P11140256653268002447

/-! ## A183767.P11506697118494482693

`A000079(n)*A100320(2*(n+1))`
-/

namespace A183767.P11506697118494482693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A100320 (2 * (n + 1))

end

end A183767.P11506697118494482693

/-! ## A183767.P8362985054537501016

`A001700(Δ[n²])*A011782(n+3)`
-/

namespace A183767.P8362985054537501016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat * A011782 (n + 3)

end

end A183767.P8362985054537501016

/-! ## A183767.P13198263206457812467

`A000079(n+2)*A001700(2*n+1)`
-/

namespace A183767.P13198263206457812467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 2) * A001700 (2 * n + 1)

end

end A183767.P13198263206457812467

/-! ## A183767.P11000372686868236284

`A000984(2*(n+1))*A011782(n+2)`
-/

namespace A183767.P11000372686868236284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (2 * (n + 1)) * A011782 (n + 2)

end

end A183767.P11000372686868236284

/-!
# A183769: 1/32 the number of (n+1) X 7 binary arrays with equal numbers of 2 X 2 subblocks with sum mod two being 0 and 1.

The programs for A183769, there is no canonical definition to state claims against.
-/

/-! ## A183769.P9375808454533606977

`2^(n+3)*A000984(3*(n+1))`
-/

namespace A183769.P9375808454533606977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 3) : ℤ) * A000984 (3 * (n + 1))

end

end A183769.P9375808454533606977

/-! ## A183769.P15576889227994156176

`A020707(n+1)*A066802(n+1)`
-/

namespace A183769.P15576889227994156176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020707 (n + 1) * A066802 (n + 1)

end

end A183769.P15576889227994156176

/-! ## A183769.P10232992819856044139

`A000984(3*(n+1))*A151821(n+3)`
-/

namespace A183769.P10232992819856044139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (3 * (n + 1)) * A151821 (n + 3)

end

end A183769.P10232992819856044139

/-! ## A183769.P15022596523523195356

`A000984(3*(n+1))*A011782(n+4)`
-/

namespace A183769.P15022596523523195356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (3 * (n + 1)) * A011782 (n + 4)

end

end A183769.P15022596523523195356

/-! ## A183769.P9765141522153969328

`A000079(n+4)*A001700(3*n+2)`
-/

namespace A183769.P9765141522153969328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 4) * A001700 (3 * n + 2)

end

end A183769.P9765141522153969328

/-!
# A183771: 1/32 the number of (n+1) X 9 binary arrays with equal numbers of 2 X 2 subblocks with sum mod two being 0 and 1.

The programs for A183771, there is no canonical definition to state claims against.
-/

/-! ## A183771.P5962793461795274237

`A000984(4*(n+1))*2^(n+5)`
-/

namespace A183771.P5962793461795274237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (4 * (n + 1)) * (2 ^ (n + 5) : ℤ)

end

end A183771.P5962793461795274237

/-! ## A183771.P10689656160469096920

`A183772(A374009(n+1))`
-/

namespace A183771.P10689656160469096920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183772 (A374009 (n + 1)).toNat

end

end A183771.P10689656160469096920

/-!
# A183773: Half the number of (n+1) X (n+1) binary arrays with no 2 X 2 subblock having exactly 2 ones.

The programs for A183773, there is no canonical definition to state claims against.
-/

/-! ## A183773.P4259655657628572524

`A259289(n+1)/2`
-/

namespace A183773.P4259655657628572524
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259289 (n + 1) : ℚ) / 2

end

end A183773.P4259655657628572524

/-! ## A183773.P10086471300017543912

`A183782(1+∑[4*n])`
-/

namespace A183773.P10086471300017543912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183782 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A183773.P10086471300017543912

/-! ## A183773.P13615605581122454201

`A259297(A001844(n))/2`
-/

namespace A183773.P13615605581122454201
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259297 (A001844 n).toNat : ℚ) / 2

end

end A183773.P13615605581122454201

/-! ## A183773.P15811591406909812990

`record[A003982(n)*A183782(n+1)]`
-/

namespace A183773.P15811591406909812990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A183782 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183773.P15811591406909812990

/-! ## A183773.P11100006914925371805

`record[A259297(n+1)/2*A003982(n)]`
-/

namespace A183773.P11100006914925371805
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259297 (n + 1) : ℚ) / 2 * (A003982 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183773.P11100006914925371805

/-!
# A183774: Half the number of (n+1) X 2 binary arrays with no 2X2 subblock having exactly 2 ones.

The programs for A183774, the canonical program `A183774.P2978237285844373184` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183774 has offset 0).

The definition of A183774 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A183774.P2978237285844373184

`a(n-1)+4*a(n-2)` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183774

/-- `a(n-1)+4*a(n-2)` -/
def P2978237285844373184.Spec : Prop :=
  ∀ n, (P2978237285844373184.a n : ℤ) = A183774 n

theorem P2978237285844373184.correct : P2978237285844373184.Spec := by
  intro n
  simp only [A183774]

end A183774

/-! ## A183774.P8411075599014842360

`ogf((2+3x)/(1-x-4x^2))`
-/

namespace A183774.P8411075599014842360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3] [1, -1, -4] n

end

end A183774.P8411075599014842360

namespace A183774

/-- `ogf((2+3x)/(1-x-4x^2))` -/
def P8411075599014842360.Spec : Prop :=
  ∀ n, P8411075599014842360.a n = A183774 n

/-- Found by the tactic `generating_function`. -/
theorem P8411075599014842360.correct : P8411075599014842360.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183774, Nat.add_sub_cancel, A183774.P8411075599014842360.a, A183774.P2978237285844373184.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183774

/-! ## A183774.P17761086795525849093

`a(n-1)+a(n-2)/(1/2)²` with `a(0)=2, a(1)=5`
-/

namespace A183774.P17761086795525849093
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 5] fun n a =>
  a (n - 1) + a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A183774.P17761086795525849093

namespace A183774

/-- `a(n-1)+a(n-2)/(1/2)²` -/
def P17761086795525849093.Spec : Prop :=
  ∀ n, P17761086795525849093.a n = (A183774 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17761086795525849093.correct : P17761086795525849093.Spec := by
  sequence_tactic Tactics.offset_window_closers [A183774] [A183774.P17761086795525849093.a, A183774.P2978237285844373184.a] []

end A183774

/-! ## A183774.P6368871076051219093

`4-(4*(1-a(n-2))-a(n-1))` with `a(0)=2, a(1)=5`
-/

namespace A183774.P6368871076051219093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  4 - (4 * (1 - a (n - 2)) - a (n - 1))

end

end A183774.P6368871076051219093

namespace A183774

/-- `4-(4*(1-a(n-2))-a(n-1))` -/
def P6368871076051219093.Spec : Prop :=
  ∀ n, P6368871076051219093.a n = A183774 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6368871076051219093.correct : P6368871076051219093.Spec := by
  sequence_tactic Tactics.keepers_merged [A183774] [A183774.P6368871076051219093.a, A183774.P2978237285844373184.a] []

end A183774

/-! ## A183774.P2754071007514816228

`A026597(n)+A026581(n)`
-/

namespace A183774.P2754071007514816228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n + A026581 n

end

end A183774.P2754071007514816228

namespace A183774

/-- `A026597(n)+A026581(n)` -/
def P2754071007514816228.Spec : Prop :=
  ∀ n, P2754071007514816228.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2754071007514816228.correct : P2754071007514816228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P2754071007514816228.a, A183774.P2978237285844373184.a] [A026581, A026581.P1232774146462448162.a, A026597, A026597.P17476102495159940638.a]

end A183774

/-! ## A183774.P11746421550341513751

`A052923(n)+A006131(n+1)`
-/

namespace A183774.P11746421550341513751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052923 n + A006131 (n + 1)

end

end A183774.P11746421550341513751

namespace A183774

/-- `A052923(n)+A006131(n+1)` -/
def P11746421550341513751.Spec : Prop :=
  ∀ n, P11746421550341513751.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11746421550341513751.correct : P11746421550341513751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P11746421550341513751.a, A183774.P2978237285844373184.a] [A006131, A006131.P12045941891764013901.a, A052923, A052923.P17748193723170042354.a]

end A183774

/-! ## A183774.P9126934308574171364

`A072265(n)+A052923(n+1)`
-/

namespace A183774.P9126934308574171364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072265 n + A052923 (n + 1)

end

end A183774.P9126934308574171364

namespace A183774

/-- `A072265(n)+A052923(n+1)` -/
def P9126934308574171364.Spec : Prop :=
  ∀ n, P9126934308574171364.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9126934308574171364.correct : P9126934308574171364.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P9126934308574171364.a, A183774.P2978237285844373184.a] [A052923, A052923.P17748193723170042354.a, A072265, A072265.P9021610257129004148.a]

end A183774

/-! ## A183774.P15988080573804209611

`A159612(n+1)+A006131(n)`
-/

namespace A183774.P15988080573804209611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159612 (n + 1) + A006131 n

end

end A183774.P15988080573804209611

namespace A183774

/-- `A159612(n+1)+A006131(n)` -/
def P15988080573804209611.Spec : Prop :=
  ∀ n, P15988080573804209611.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15988080573804209611.correct : P15988080573804209611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P15988080573804209611.a, A183774.P2978237285844373184.a] [A006131, A006131.P12045941891764013901.a, A159612, A159612.P7866160520777280370.a]

end A183774

/-! ## A183774.P1710818784182888879

`A159612(n+1)+A102446(n)/2`
-/

namespace A183774.P1710818784182888879
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A159612 (n + 1) : ℚ) + (A102446 n : ℚ) / 2

end

end A183774.P1710818784182888879

namespace A183774

/-- `A159612(n+1)+A102446(n)/2` -/
def P1710818784182888879.Spec : Prop :=
  ∀ n, P1710818784182888879.a n = (A183774 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1710818784182888879.correct : P1710818784182888879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P1710818784182888879.a, A183774.P2978237285844373184.a] [A102446, A102446.P4663528213397980581.a, A159612, A159612.P7866160520777280370.a]

end A183774

/-! ## A183774.P11931858996507913414

`A006131(n+1)+A072265(n)-A006131(n)`
-/

namespace A183774.P11931858996507913414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006131 (n + 1) + (A072265 n - A006131 n)

end

end A183774.P11931858996507913414

namespace A183774

/-- `A006131(n+1)+A072265(n)-A006131(n)` -/
def P11931858996507913414.Spec : Prop :=
  ∀ n, P11931858996507913414.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11931858996507913414.correct : P11931858996507913414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P11931858996507913414.a, A183774.P2978237285844373184.a] [A006131, A006131.P12045941891764013901.a, A072265, A072265.P9021610257129004148.a]

end A183774

/-! ## A183774.P2939388777962482207

`A277236(n+1)/2`
-/

namespace A183774.P2939388777962482207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277236 (n + 1) : ℚ) / 2

end

end A183774.P2939388777962482207

namespace A183774

/-- `A277236(n+1)/2` -/
def P2939388777962482207.Spec : Prop :=
  ∀ n, P2939388777962482207.a n = (A183774 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2939388777962482207.correct : P2939388777962482207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P2939388777962482207.a, A183774.P2978237285844373184.a] [A277236, A277236.P16289241980516051603.a]

end A183774

/-! ## A183774.P16049597801517058189

`A006131(n)+Δ[A026597(n)]`
-/

namespace A183774.P16049597801517058189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006131 n + (f1 (n + 1) - f1 n)

end

end A183774.P16049597801517058189

namespace A183774

/-- `A006131(n)+Δ[A026597(n)]` -/
def P16049597801517058189.Spec : Prop :=
  ∀ n, P16049597801517058189.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16049597801517058189.correct : P16049597801517058189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P16049597801517058189.f1, A183774.P16049597801517058189.a, A183774.P2978237285844373184.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a]

end A183774

/-! ## A183774.P267274085409154478

`A026597(n)+A026597(n+1)/2`
-/

namespace A183774.P267274085409154478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026597 n : ℚ) + (A026597 (n + 1) : ℚ) / 2

end

end A183774.P267274085409154478

namespace A183774

/-- `A026597(n)+A026597(n+1)/2` -/
def P267274085409154478.Spec : Prop :=
  ∀ n, P267274085409154478.a n = (A183774 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P267274085409154478.correct : P267274085409154478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P267274085409154478.a, A183774.P2978237285844373184.a] [A026597, A026597.P17476102495159940638.a]

end A183774

/-! ## A183774.P4349447358043151508

`A026597(n+1)+A006131(n)-A026597(n)`
-/

namespace A183774.P4349447358043151508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026597 (n + 1) + (A006131 n - A026597 n)

end

end A183774.P4349447358043151508

namespace A183774

/-- `A026597(n+1)+A006131(n)-A026597(n)` -/
def P4349447358043151508.Spec : Prop :=
  ∀ n, P4349447358043151508.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4349447358043151508.correct : P4349447358043151508.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P4349447358043151508.a, A183774.P2978237285844373184.a] [A006131, A006131.P12045941891764013901.a, A026597, A026597.P17476102495159940638.a]

end A183774

/-! ## A183774.P14253370598837735966

`A026583(n+1)-(A026597(n)+A026583(n))`
-/

namespace A183774.P14253370598837735966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026583 (n + 1) - (A026597 n + A026583 n)

end

end A183774.P14253370598837735966

namespace A183774

/-- `A026583(n+1)-(A026597(n)+A026583(n))` -/
def P14253370598837735966.Spec : Prop :=
  ∀ n, P14253370598837735966.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14253370598837735966.correct : P14253370598837735966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P14253370598837735966.a, A183774.P2978237285844373184.a] [A026583, A026583.P12607411497828744481.a, A026597, A026597.P17476102495159940638.a]

end A183774

/-! ## A183774.P15933308756867125418

`A277237(n+1)/3`
-/

namespace A183774.P15933308756867125418
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277237 (n + 1) : ℚ) / 3

end

end A183774.P15933308756867125418

namespace A183774

/-- `A277237(n+1)/3` -/
def P15933308756867125418.Spec : Prop :=
  ∀ n, P15933308756867125418.a n = (A183774 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15933308756867125418.correct : P15933308756867125418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P15933308756867125418.a, A183774.P2978237285844373184.a] [A277237, A277237.P11498998563528001892.a]

end A183774

/-! ## A183774.P15595836849763522422

`A205219(n+1)/4`
-/

namespace A183774.P15595836849763522422
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205219 (n + 1) : ℚ) / 4

end

end A183774.P15595836849763522422

namespace A183774

/-- `A205219(n+1)/4` -/
def P15595836849763522422.Spec : Prop :=
  ∀ n, P15595836849763522422.a n = (A183774 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15595836849763522422.correct : P15595836849763522422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P15595836849763522422.a, A183774.P2978237285844373184.a] [A205219, A205219.P10441012288052257025.a]

end A183774

/-! ## A183774.P1890189623751583172

`A277237(n+1)-A277236(n+1)`
-/

namespace A183774.P1890189623751583172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277237 (n + 1) - A277236 (n + 1)

end

end A183774.P1890189623751583172

namespace A183774

/-- `A277237(n+1)-A277236(n+1)` -/
def P1890189623751583172.Spec : Prop :=
  ∀ n, P1890189623751583172.a n = A183774 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1890189623751583172.correct : P1890189623751583172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P1890189623751583172.a, A183774.P2978237285844373184.a] [A277236, A277236.P16289241980516051603.a, A277237, A277237.P11498998563528001892.a]

end A183774

/-! ## A183774.P3887361879924471029

`A185761(n+1)/8`
-/

namespace A183774.P3887361879924471029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185761 (n + 1) : ℚ) / 8

end

end A183774.P3887361879924471029

namespace A183774

/-- `A185761(n+1)/8` -/
def P3887361879924471029.Spec : Prop :=
  ∀ n, P3887361879924471029.a n = (A183774 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3887361879924471029.correct : P3887361879924471029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A183774] [A183774.P3887361879924471029.a, A183774.P2978237285844373184.a] [A185761, A185761.P10854738246735365749.a]

end A183774

/-! ## A183774.P1776006729832728225

`∑{#}[n, (-1)^(n-#)*C(n, #)*A007484(#)]`
-/

namespace A183774.P1776006729832728225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A007484 k : ℚ)

end

end A183774.P1776006729832728225

namespace A183774

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A007484(#)]` -/
def P1776006729832728225.Spec : Prop :=
  ∀ n, P1776006729832728225.a n = (A183774 n : ℚ)

end A183774

/-!
# A183775: Half the number of (n+1) X 3 binary arrays with no 2 X 2 subblock having exactly 2 ones.

The programs for A183775, the canonical program `A183775.P9403960458988182594` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183775 has offset 0).

The definition of A183775 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 184 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183775.P2354421589540135165

`ogf((4+x-8x^2)/(1-3x-4x^2+8x^3))`
-/

namespace A183775.P2354421589540135165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 1, -8] [1, -3, -4, 8] n

end

end A183775.P2354421589540135165

namespace A183775

/-- `ogf((4+x-8x^2)/(1-3x-4x^2+8x^3))` -/
def P2354421589540135165.Spec : Prop :=
  ∀ n, P2354421589540135165.a n = A183775 n

/-- Found by the tactic `generating_function`. -/
theorem P2354421589540135165.correct : P2354421589540135165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183775, Nat.add_sub_cancel, A183775.P2354421589540135165.a, A183775.P9403960458988182594.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A183775

/-! ## A183775.P9403960458988182594

`3*a(n-1)+4*a(n-2)-8*a(n-3)` with `a(0)=4, a(1)=13, a(2)=47`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183775

/-- `3*a(n-1)+4*a(n-2)-8*a(n-3)` -/
def P9403960458988182594.Spec : Prop :=
  ∀ n, P9403960458988182594.a n = A183775 n

theorem P9403960458988182594.correct : P9403960458988182594.Spec := by
  intro n
  simp only [A183775]

end A183775

/-!
# A183776: Half the number of (n+1) X 4 binary arrays with no 2 X 2 subblock having exactly 2 ones.

The programs for A183776, the canonical program `A183776.P16573389219553080445` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183776 has offset 0).

The definition of A183776 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183776.P16573389219553080445

`ogf((8+17x-49x^2-82x^3+66x^4+88x^5)/(1-2x-18x^2+13x^3+70x^4-24x^5-64x^6))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183776

/-- `ogf((8+17x-49x^2-82x^3+66x^4+88x^5)/(1-2x-18x^2+13x^3+70x^4-24x^5-64x^6))` -/
def P16573389219553080445.Spec : Prop :=
  ∀ n, P16573389219553080445.a n = A183776 n

theorem P16573389219553080445.correct : P16573389219553080445.Spec := by
  intro n
  simp only [A183776]

end A183776

/-!
# A183782: T(n,k) = half the number of (n+1) X (k+1) binary arrays with no 2 X 2 subblock having exactly 2 ones.

The programs for A183782, there is no canonical definition to state claims against.
-/

/-! ## A183782.P10855575992091598565

`A259297(1+n)/2`
-/

namespace A183782.P10855575992091598565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259297 (1 + n) : ℚ) / 2

end

end A183782.P10855575992091598565

/-! ## A183782.P5033078817227160149

`A014682(A259297(n+1))`
-/

namespace A183782.P5033078817227160149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A259297 (n + 1)).toNat

end

end A183782.P5033078817227160149

/-! ## A183782.P11991393081684287232

`A273943(A259297(comp[31*n]))`
-/

namespace A183782.P11991393081684287232
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  31 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A259297 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A183782.P11991393081684287232

/-! ## A183782.P18288356744228778792

`A103391(A259297(n+1)-2)`
-/

namespace A183782.P18288356744228778792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A259297 (n + 1) - 2).toNat

end

end A183782.P18288356744228778792

/-! ## A183782.P4605492411893733826

`A001281(A259297(n+1))`
-/

namespace A183782.P4605492411893733826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A259297 (n + 1)).toNat

end

end A183782.P4605492411893733826

/-!
# A183783: Half the number of (n+1) X (n+1) 0..2 arrays with no 2 X 2 subblock having sum 4.

The programs for A183783, there is no canonical definition to state claims against.
-/

/-! ## A183783.P3839988906874345324

`A183792((n+1)²+n²)`
-/

namespace A183783.P3839988906874345324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 ((n + 1) ^ 2 + n ^ 2)

end

end A183783.P3839988906874345324

/-!
# A183784: Half the number of (n+1) X 2 0..2 arrays with no 2 X 2 subblock having sum 4.

The programs for A183784, the canonical program `A183784.P7247877718059126525` is in `Seq.B000.C031`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A183784 has offset 1).

The definition of A183784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 117 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A183784.P7247877718059126525

`ogf((31+123x+108x^2)/(1-3x-24x^2-24x^3))`

The canonical program, it is in `Seq.B000.C031`.
-/

namespace A183784

/-- `ogf((31+123x+108x^2)/(1-3x-24x^2-24x^3))` -/
def P7247877718059126525.Spec : Prop :=
  ∀ n, P7247877718059126525.a n = A183784 (n + 1)

theorem P7247877718059126525.correct : P7247877718059126525.Spec := by
  intro n
  simp only [A183784, Nat.add_sub_cancel]

end A183784

/-! ## A183784.P10842476387434461915

`A186133(n+2)/18`
-/

namespace A183784.P10842476387434461915
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A186133 (n + 2) : ℚ) / 18

end

end A183784.P10842476387434461915

namespace A183784

/-- `A186133(n+2)/18` -/
def P10842476387434461915.Spec : Prop :=
  ∀ n, P10842476387434461915.a n = (A183784 (n + 1) : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10842476387434461915.correct : P10842476387434461915.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A183784, Nat.add_sub_cancel, A183784.P10842476387434461915.a, A183784.P7247877718059126525.a, A186133, A186133.P17913723453934504524.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [31, 123, 108] [1, -3, -24, -24] [1] [1, -3, -24, -24] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [81, 315, 270] [1, -3, -24, -24] [1] [1, -3, -24, -24] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A183784

/-! ## A183784.P12930007388039485783

`A183792(∑[n]+1)`
-/

namespace A183784.P12930007388039485783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A183784.P12930007388039485783

namespace A183784

/-- `A183792(∑[n]+1)` -/
def P12930007388039485783.Spec : Prop :=
  ∀ n, P12930007388039485783.a n = A183784 (n + 1)

end A183784

/-! ## A183784.P14245178584206381107

`record[A010054(n)*A183792(n+1)]`
-/

namespace A183784.P14245178584206381107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183792 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183784.P14245178584206381107

namespace A183784

/-- `record[A010054(n)*A183792(n+1)]` -/
def P14245178584206381107.Spec : Prop :=
  ∀ n, P14245178584206381107.a n = A183784 (n + 1)

end A183784

/-! ## A183784.P18152042874708569645

`record[A183792(gcd(n+1, A002262(n)))]`
-/

namespace A183784.P18152042874708569645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (Int.gcd (n + 1 : ℤ) (A002262 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183784.P18152042874708569645

namespace A183784

/-- `record[A183792(gcd(n+1, A002262(n)))]` -/
def P18152042874708569645.Spec : Prop :=
  ∀ n, P18152042874708569645.a n = A183784 (n + 1)

end A183784

/-!
# A183785: Half the number of (n+1) X 3 0..2 arrays with no 2 X 2 subblock having sum 4.

The programs for A183785, there is no canonical definition to state claims against.
-/

/-! ## A183785.P15711637805644328835

`A183792(∑[n+1]+2)`
-/

namespace A183785.P15711637805644328835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183785.P15711637805644328835

/-! ## A183785.P16573282800144859867

`record[A010054(n)*A183792(n+2)]`
-/

namespace A183785.P16573282800144859867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A183792 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183785.P16573282800144859867

/-! ## A183785.P11079427190830926794

`record[gcd(A002262(n), A183792(n+2))]`
-/

namespace A183785.P11079427190830926794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A183792 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183785.P11079427190830926794

/-! ## A183785.P12951406690108311892

`record[A183792(Δ[A003453(n+5)])]`
-/

namespace A183785.P12951406690108311892
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183785.P12951406690108311892

/-!
# A183786: Half the number of (n+1)X4 0..2 arrays with no 2X2 subblock having sum 4.

The programs for A183786, there is no canonical definition to state claims against.
-/

/-! ## A183786.P2263296866857970059

`A183792(∑[n+2]+4)`
-/

namespace A183786.P2263296866857970059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A183786.P2263296866857970059

/-!
# A183787: Half the number of (n+1)X5 0..2 arrays with no 2X2 subblock having sum 4.

The programs for A183787, there is no canonical definition to state claims against.
-/

/-! ## A183787.P4249832085262046237

`A183792(A052905(n)+9)`
-/

namespace A183787.P4249832085262046237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (A052905 n + 9).toNat

end

end A183787.P4249832085262046237

/-!
# A183788: Half the number of (n+1)X6 0..2 arrays with no 2X2 subblock having sum 4.

The programs for A183788, there is no canonical definition to state claims against.
-/

/-! ## A183788.P1683827641946223105

`A183792(A374005(n+1))`
-/

namespace A183788.P1683827641946223105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183792 (A374005 (n + 1)).toNat

end

end A183788.P1683827641946223105

/-!
# A183794: 1/4 the number of (n+1) X 2 0..3 arrays with no 2 X 2 subblock having sum 6.

The programs for A183794, there is no canonical definition to state claims against.
-/

/-! ## A183794.P18020546049684712009

`ogf((53+388x+866x^2+576x^3)/(1-6x-81x^2-206x^3-144x^4))`
-/

namespace A183794.P18020546049684712009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [53, 388, 866, 576] [1, -6, -81, -206, -144] n

end

end A183794.P18020546049684712009

/-! ## A183794.P216271867978418140

`sqrt(A185572(2*n+3))/4`
-/

namespace A183794.P216271867978418140
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A185572 (2 * n + 3) : ℝ) / 4

end

end A183794.P216271867978418140

/-! ## A183794.P315988935389802185

`A185933(A000124(n+1))/64`
-/

namespace A183794.P315988935389802185
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185933 (A000124 (n + 1)).toNat : ℚ) / 64

end

end A183794.P315988935389802185

/-! ## A183794.P16039896272816796249

`A185933(A000217(n+2))/64`
-/

namespace A183794.P16039896272816796249
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185933 (A000217 (n + 2)).toNat : ℚ) / 64

end

end A183794.P16039896272816796249

/-!
# A183795: 1/4 the number of (n+1)X3 0..3 arrays with no 2X2 subblock having sum 6.

The programs for A183795, there is no canonical definition to state claims against.
-/

/-! ## A183795.P6769712222774460466

`A183802(∑[n+1]+2)`
-/

namespace A183795.P6769712222774460466
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183802 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A183795.P6769712222774460466

/-! ## A183795.P15537199124224618084

`record[A183802(A268669(n+1)+1)]`
-/

namespace A183795.P15537199124224618084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183802 (A268669 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A183795.P15537199124224618084

/-!
# A183796: 1/4 the number of (n+1)X4 0..3 arrays with no 2X2 subblock having sum 6.

The programs for A183796, there is no canonical definition to state claims against.
-/

/-! ## A183796.P2509117315518205799

`A183802(record[xor(3, n)]+ceil((n+1)²/6))`
-/

namespace A183796.P2509117315518205799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183802 ((f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℤ) + ⌈((n + 1) ^ 2 : ℚ) / 6⌉).toNat

end

end A183796.P2509117315518205799

