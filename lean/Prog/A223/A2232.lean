import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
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
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C050
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C004
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.Opaque.C000
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
import Seq.Opaque.C018
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A223200: Rolling cube footprints: number of nX6 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or vertical neighbor moves across a corresponding cube edge.

The programs for A223200, there is no canonical definition to state claims against.
-/

/-! ## A223200.P18313997412532716817

`A223202(A374007(n+1))`
-/

namespace A223200.P18313997412532716817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223202 (A374007 (n + 1)).toNat

end

end A223200.P18313997412532716817

/-!
# A223201: Rolling cube footprints: number of nX7 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or vertical neighbor moves across a corresponding cube edge.

The programs for A223201, there is no canonical definition to state claims against.
-/

/-! ## A223201.P4856928562854779803

`A223202(A055999(n+4))`
-/

namespace A223201.P4856928562854779803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223202 (A055999 (n + 4)).toNat

end

end A223201.P4856928562854779803

/-!
# A223202: T(n,k)=Rolling cube face footprints: number of nXk 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal or vertical neighbor moves across a corresponding cube edge.

The programs for A223202, there is no canonical definition to state claims against.
-/

/-! ## A223202.P8105201555252430683

`A011782(A003991(1+n))*A078099(n+1)`
-/

namespace A223202.P8105201555252430683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A003991 (1 + n)).toNat * A078099 (n + 1)

end

end A223202.P8105201555252430683

/-! ## A223202.P9402264662042727907

`A003958(A222281(n+1))`
-/

namespace A223202.P9402264662042727907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003958 (A222281 (n + 1)).toNat

end

end A223202.P9402264662042727907

/-! ## A223202.P10039543327705874653

`A333787(A222144(n+1))`
-/

namespace A223202.P10039543327705874653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333787 (A222144 (n + 1)).toNat

end

end A223202.P10039543327705874653

/-! ## A223202.P17346155779776248642

`A003962(A185567(n+1))`
-/

namespace A223202.P17346155779776248642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003962 (A185567 (n + 1)).toNat

end

end A223202.P17346155779776248642

/-!
# A223203: Rolling icosahedron face footprints: number of n X n 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223203, there is no canonical definition to state claims against.
-/

/-! ## A223203.P6167960597259608511

`A223209(∑[4*n]+1)`
-/

namespace A223203.P6167960597259608511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223203.P6167960597259608511

/-! ## A223203.P8756238978699402624

`record[gcd(A003987(n), A223209(n+1))]`
-/

namespace A223203.P8756238978699402624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A223209 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223203.P8756238978699402624

/-!
# A223204: Rolling icosahedron face footprints: number of n X 3 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223204, the canonical program `A223204.P11673993963763712133` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223204 has offset 1).

The definition of A223204 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 106 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223204.P3387666166137153087

`ogf((9-6x)/(1-9x+2x^2))`
-/

namespace A223204.P3387666166137153087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -6] [1, -9, 2] n

end

end A223204.P3387666166137153087

namespace A223204

/-- `ogf((9-6x)/(1-9x+2x^2))` -/
def P3387666166137153087.Spec : Prop :=
  ∀ n, P3387666166137153087.a n = A223204 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3387666166137153087.correct : P3387666166137153087.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223204, Nat.add_sub_cancel, A223204.P3387666166137153087.a, A223204.P11673993963763712133.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223204

/-! ## A223204.P11673993963763712133

`9*a(n-1)-2*a(n-2)` with `a(0)=9, a(1)=75`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223204

/-- `9*a(n-1)-2*a(n-2)` -/
def P11673993963763712133.Spec : Prop :=
  ∀ n, P11673993963763712133.a n = A223204 (n + 1)

theorem P11673993963763712133.correct : P11673993963763712133.Spec := by
  intro n
  simp only [A223204, Nat.add_sub_cancel]

end A223204

/-! ## A223204.P1391446250843059572

`A223209(∑[n+2]+4)`
-/

namespace A223204.P1391446250843059572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223204.P1391446250843059572

namespace A223204

/-- `A223209(∑[n+2]+4)` -/
def P1391446250843059572.Spec : Prop :=
  ∀ n, P1391446250843059572.a n = A223204 (n + 1)

end A223204

/-!
# A223205: Rolling icosahedron face footprints: number of n X 4 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223205, there is no canonical definition to state claims against.
-/

/-! ## A223205.P2319882491450293927

`ogf((27-138x+96x^2)/(1-19x+54x^2-32x^3))`
-/

namespace A223205.P2319882491450293927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [27, -138, 96] [1, -19, 54, -32] n

end

end A223205.P2319882491450293927

/-! ## A223205.P15586132011368017368

`A223209(A374004(n+1))`
-/

namespace A223205.P15586132011368017368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (A374004 (n + 1)).toNat

end

end A223205.P15586132011368017368

/-! ## A223205.P3092811611439183362

`A223209(A141214(n+1))`
-/

namespace A223205.P3092811611439183362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (A141214 (n + 1)).toNat

end

end A223205.P3092811611439183362

/-!
# A223206: Rolling icosahedron face footprints: number of nX5 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223206, there is no canonical definition to state claims against.
-/

/-! ## A223206.P8384980042358176699

`A223209(A374005(n+1))`
-/

namespace A223206.P8384980042358176699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (A374005 (n + 1)).toNat

end

end A223206.P8384980042358176699

/-!
# A223207: Rolling icosahedron face footprints: number of nX6 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223207, there is no canonical definition to state claims against.
-/

/-! ## A223207.P14033832271662506641

`A223209(A374007(n+1))`
-/

namespace A223207.P14033832271662506641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (A374007 (n + 1)).toNat

end

end A223207.P14033832271662506641

/-!
# A223208: Rolling icosahedron face footprints: number of nX7 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223208, there is no canonical definition to state claims against.
-/

/-! ## A223208.P14757919296392022067

`A223209(A374008(n+1))`
-/

namespace A223208.P14757919296392022067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223209 (A374008 (n + 1)).toNat

end

end A223208.P14757919296392022067

/-!
# A223209: T(n,k)=Rolling icosahedron face footprints: number of nXk 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal or vertical neighbor moves across an icosahedral edge.

The programs for A223209, there is no canonical definition to state claims against.
-/

/-! ## A223209.P3861914553300070647

`A347123(A223263(n+1))`
-/

namespace A223209.P3861914553300070647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347123 (A223263 (n + 1)).toNat

end

end A223209.P3861914553300070647

/-! ## A223209.P3388831992268137508

`A318509(4*A223263(n+1))`
-/

namespace A223209.P3388831992268137508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318509 (4 * A223263 (n + 1)).toNat

end

end A223209.P3388831992268137508

/-! ## A223209.P9656395274532257216

`A166586(A222281(n+1))`
-/

namespace A223209.P9656395274532257216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166586 (A222281 (n + 1)).toNat

end

end A223209.P9656395274532257216

/-! ## A223209.P5497057132709681682

`A371221(A231137(n+1))`
-/

namespace A223209.P5497057132709681682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371221 (A231137 (n + 1)).toNat

end

end A223209.P5497057132709681682

/-!
# A223210: 3X3X3 triangular graph coloring a rectangular array: number of n X n 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223210, there is no canonical definition to state claims against.
-/

/-! ## A223210.P12611449903242708338

`A223218((n+1)²+n²)`
-/

namespace A223210.P12611449903242708338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 ((n + 1) ^ 2 + n ^ 2)

end

end A223210.P12611449903242708338

/-! ## A223210.P9069256954743608798

`record[gcd(A114327(n), A223218(n+1))]`
-/

namespace A223210.P9069256954743608798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A223218 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223210.P9069256954743608798

/-!
# A223211: 3 X 3 X 3 triangular graph coloring a rectangular array: number of n X 1 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223211, the canonical program `A223211.P4717968384554284171` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223211 has offset 1).

The definition of A223211 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 195 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223211.P16405667125739488799

`ogf((6+6x)/(1-2x-4x^2))`
-/

namespace A223211.P16405667125739488799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 6] [1, -2, -4] n

end

end A223211.P16405667125739488799

namespace A223211

/-- `ogf((6+6x)/(1-2x-4x^2))` -/
def P16405667125739488799.Spec : Prop :=
  ∀ n, P16405667125739488799.a n = A223211 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16405667125739488799.correct : P16405667125739488799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223211, Nat.add_sub_cancel, A223211.P16405667125739488799.a, A223211.P4717968384554284171.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223211

/-! ## A223211.P4717968384554284171

`2*a(n-1)+4*a(n-2)` with `a(0)=6, a(1)=18`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223211

/-- `2*a(n-1)+4*a(n-2)` -/
def P4717968384554284171.Spec : Prop :=
  ∀ n, (P4717968384554284171.a n : ℤ) = A223211 (n + 1)

theorem P4717968384554284171.correct : P4717968384554284171.Spec := by
  intro n
  simp only [A223211, Nat.add_sub_cancel]

end A223211

/-! ## A223211.P4300745781818711437

`6*A063782(n)`
-/

namespace A223211.P4300745781818711437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A063782 n

end

end A223211.P4300745781818711437

namespace A223211

/-- `6*A063782(n)` -/
def P4300745781818711437.Spec : Prop :=
  ∀ n, P4300745781818711437.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4300745781818711437.correct : P4300745781818711437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P4300745781818711437.a, A223211.P4717968384554284171.a] [A063782, A063782.P750457964841289750.a]

end A223211

/-! ## A223211.P5290939340470574159

`3*A279245(Δ[n²])`
-/

namespace A223211.P5290939340470574159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A279245 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A223211.P5290939340470574159

namespace A223211

/-- `3*A279245(Δ[n²])` -/
def P5290939340470574159.Spec : Prop :=
  ∀ n, P5290939340470574159.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5290939340470574159.correct : P5290939340470574159.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P5290939340470574159.f1, A223211.P5290939340470574159.a, A223211.P4717968384554284171.a] [A279245, A279245.P14443063640520345698.a]

end A223211

/-! ## A223211.P12920854559417607425

`3/2*A087206(n+1)`
-/

namespace A223211.P12920854559417607425
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) / 2 * (A087206 (n + 1) : ℚ)

end

end A223211.P12920854559417607425

namespace A223211

/-- `3/2*A087206(n+1)` -/
def P12920854559417607425.Spec : Prop :=
  ∀ n, P12920854559417607425.a n = (A223211 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12920854559417607425.correct : P12920854559417607425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P12920854559417607425.a, A223211.P4717968384554284171.a] [A087206, A087206.P3833868936067658996.a]

end A223211

/-! ## A223211.P16069632227760038093

`2^n*A022086(n+3)`
-/

namespace A223211.P16069632227760038093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A022086 (n + 3)

end

end A223211.P16069632227760038093

namespace A223211

/-- `2^n*A022086(n+3)` -/
def P16069632227760038093.Spec : Prop :=
  ∀ n, P16069632227760038093.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16069632227760038093.correct : P16069632227760038093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P16069632227760038093.a, A223211.P4717968384554284171.a] [A022086, A022086.P12032342305681498850.a, A187893, A187893.P11336405958645449488.a]

end A223211

/-! ## A223211.P9119422539604781018

`2^n*A097135(n+3)`
-/

namespace A223211.P9119422539604781018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A097135 (n + 3)

end

end A223211.P9119422539604781018

namespace A223211

/-- `2^n*A097135(n+3)` -/
def P9119422539604781018.Spec : Prop :=
  ∀ n, P9119422539604781018.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9119422539604781018.correct : P9119422539604781018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P9119422539604781018.a, A223211.P4717968384554284171.a] [A097135, A097135.P5878186799918296249.a]

end A223211

/-! ## A223211.P13561070928431351198

`2^(n-1)*A022089(n+3)`
-/

namespace A223211.P13561070928431351198
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A022089 (n + 3) : ℚ)

end

end A223211.P13561070928431351198

namespace A223211

/-- `2^(n-1)*A022089(n+3)` -/
def P13561070928431351198.Spec : Prop :=
  ∀ n, P13561070928431351198.a n = (A223211 (n + 1) : ℚ)

end A223211

/-! ## A223211.P17317973852125135697

`2^(n-2)*A022346(n+3)`
-/

namespace A223211.P17317973852125135697
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A022346 (n + 3) : ℚ)

end

end A223211.P17317973852125135697

namespace A223211

/-- `2^(n-2)*A022346(n+3)` -/
def P17317973852125135697.Spec : Prop :=
  ∀ n, P17317973852125135697.a n = (A223211 (n + 1) : ℚ)

end A223211

/-! ## A223211.P850813261626021547

`3*2^n*A000045(n+3)`
-/

namespace A223211.P850813261626021547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ((2 ^ n : ℤ) * A000045 (n + 3))

end

end A223211.P850813261626021547

namespace A223211

/-- `3*2^n*A000045(n+3)` -/
def P850813261626021547.Spec : Prop :=
  ∀ n, P850813261626021547.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P850813261626021547.correct : P850813261626021547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P850813261626021547.a, A223211.P4717968384554284171.a] [A000045, A000045.P11838749114346432762.a]

end A223211

/-! ## A223211.P2259889309870871047

`A007283(n)*A020695(n)`
-/

namespace A223211.P2259889309870871047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007283 n * A020695 n

end

end A223211.P2259889309870871047

namespace A223211

/-- `A007283(n)*A020695(n)` -/
def P2259889309870871047.Spec : Prop :=
  ∀ n, P2259889309870871047.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2259889309870871047.correct : P2259889309870871047.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P2259889309870871047.a, A223211.P4717968384554284171.a] [A007283, A007283.P7218590649391847614.a, A020695, A020695.P5292720263086745780.a]

end A223211

/-! ## A223211.P4361118335108308768

`Δ[A020701(n)]*A007283(n)`
-/

namespace A223211.P4361118335108308768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A007283 n

end

end A223211.P4361118335108308768

namespace A223211

/-- `Δ[A020701(n)]*A007283(n)` -/
def P4361118335108308768.Spec : Prop :=
  ∀ n, P4361118335108308768.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4361118335108308768.correct : P4361118335108308768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P4361118335108308768.f1, A223211.P4361118335108308768.a, A223211.P4717968384554284171.a] [A007283, A007283.P7218590649391847614.a, A020701, A020701.P3023773977330208485.a]

end A223211

/-! ## A223211.P4919085486276419024

`Δ[A020706(n)]*A007283(n)`
-/

namespace A223211.P4919085486276419024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020706 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A007283 n

end

end A223211.P4919085486276419024

namespace A223211

/-- `Δ[A020706(n)]*A007283(n)` -/
def P4919085486276419024.Spec : Prop :=
  ∀ n, P4919085486276419024.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4919085486276419024.correct : P4919085486276419024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P4919085486276419024.f1, A223211.P4919085486276419024.a, A223211.P4717968384554284171.a] [A007283, A007283.P7218590649391847614.a, A020706, A020706.P17542088062975438782.a, A000045, A000045.P11838749114346432762.a]

end A223211

/-! ## A223211.P7362870084237031240

`Δ[A048584(n)]*A007283(n)`
-/

namespace A223211.P7362870084237031240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048584 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A007283 n

end

end A223211.P7362870084237031240

namespace A223211

/-- `Δ[A048584(n)]*A007283(n)` -/
def P7362870084237031240.Spec : Prop :=
  ∀ n, P7362870084237031240.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7362870084237031240.correct : P7362870084237031240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P7362870084237031240.f1, A223211.P7362870084237031240.a, A223211.P4717968384554284171.a] [A007283, A007283.P7218590649391847614.a, A048584, A048584.P9091899586838581431.a]

end A223211

/-! ## A223211.P16901412542403896289

`Δ[A181565(n)]*A020695(n)`
-/

namespace A223211.P16901412542403896289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181565 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A020695 n

end

end A223211.P16901412542403896289

namespace A223211

/-- `Δ[A181565(n)]*A020695(n)` -/
def P16901412542403896289.Spec : Prop :=
  ∀ n, P16901412542403896289.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16901412542403896289.correct : P16901412542403896289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P16901412542403896289.f1, A223211.P16901412542403896289.a, A223211.P4717968384554284171.a] [A020695, A020695.P5292720263086745780.a, A181565, A181565.P8755880695475505405.a]

end A223211

/-! ## A223211.P5908923865219073778

`A081057(n+2)+A014334(n)`
-/

namespace A223211.P5908923865219073778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081057 (n + 2) + A014334 n

end

end A223211.P5908923865219073778

namespace A223211

/-- `A081057(n+2)+A014334(n)` -/
def P5908923865219073778.Spec : Prop :=
  ∀ n, P5908923865219073778.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5908923865219073778.correct : P5908923865219073778.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P5908923865219073778.a, A223211.P4717968384554284171.a] [A014334, A014334.P13857905234463766476.a, A081057, A081057.P5179079917279485014.a]

end A223211

/-! ## A223211.P9291499187418683135

`A103435(n)+A084057(n+2)`
-/

namespace A223211.P9291499187418683135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103435 n + A084057 (n + 2)

end

end A223211.P9291499187418683135

namespace A223211

/-- `A103435(n)+A084057(n+2)` -/
def P9291499187418683135.Spec : Prop :=
  ∀ n, P9291499187418683135.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9291499187418683135.correct : P9291499187418683135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P9291499187418683135.a, A223211.P4717968384554284171.a] [A084057, A084057.P15831015062418186845.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A223211

/-! ## A223211.P11647405685207222290

`A103435(n+2)+A087131(n)`
-/

namespace A223211.P11647405685207222290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103435 (n + 2) + A087131 n

end

end A223211.P11647405685207222290

namespace A223211

/-- `A103435(n+2)+A087131(n)` -/
def P11647405685207222290.Spec : Prop :=
  ∀ n, P11647405685207222290.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11647405685207222290.correct : P11647405685207222290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P11647405685207222290.a, A223211.P4717968384554284171.a] [A087131, A087131.P12842770828918022610.a, A103435, A103435.P5733607655013083088.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A223211

/-! ## A223211.P15313146729156983321

`(A153893(n)+1)*A020695(n)`
-/

namespace A223211.P15313146729156983321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A153893 n + 1) * A020695 n

end

end A223211.P15313146729156983321

namespace A223211

/-- `(A153893(n)+1)*A020695(n)` -/
def P15313146729156983321.Spec : Prop :=
  ∀ n, P15313146729156983321.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15313146729156983321.correct : P15313146729156983321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P15313146729156983321.a, A223211.P4717968384554284171.a] [A020695, A020695.P5292720263086745780.a, A153893, A153893.P14487975062432883580.a]

end A223211

/-! ## A223211.P14025151669557676167

`(A048577(n)-1)*A007283(n)`
-/

namespace A223211.P14025151669557676167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048577 n - 1) * A007283 n

end

end A223211.P14025151669557676167

namespace A223211

/-- `(A048577(n)-1)*A007283(n)` -/
def P14025151669557676167.Spec : Prop :=
  ∀ n, P14025151669557676167.a n = A223211 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14025151669557676167.correct : P14025151669557676167.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223211] [A223211.P14025151669557676167.a, A223211.P4717968384554284171.a] [A007283, A007283.P7218590649391847614.a, A048577, A048577.P13834030148595370685.a]

end A223211

/-!
# A223212: 3X3X3 triangular graph coloring a rectangular array: number of nX2 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223212, the canonical program `A223212.P7789862753238068417` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223212 has offset 1).

The definition of A223212 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 115 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223212.P8818576188933654209

`ogf((18+18x)/(1-6x-9x^2))`
-/

namespace A223212.P8818576188933654209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [18, 18] [1, -6, -9] n

end

end A223212.P8818576188933654209

namespace A223212

/-- `ogf((18+18x)/(1-6x-9x^2))` -/
def P8818576188933654209.Spec : Prop :=
  ∀ n, P8818576188933654209.a n = A223212 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P8818576188933654209.correct : P8818576188933654209.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223212, Nat.add_sub_cancel, A223212.P8818576188933654209.a, A223212.P7789862753238068417.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223212

/-! ## A223212.P7789862753238068417

`6*a(n-1)+9*a(n-2)` with `a(0)=18, a(1)=126`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223212

/-- `6*a(n-1)+9*a(n-2)` -/
def P7789862753238068417.Spec : Prop :=
  ∀ n, (P7789862753238068417.a n : ℤ) = A223212 (n + 1)

theorem P7789862753238068417.correct : P7789862753238068417.Spec := by
  intro n
  simp only [A223212, Nat.add_sub_cancel]

end A223212

/-! ## A223212.P798311724204146502

`18*(A189801(n+1)+A189801(n))`
-/

namespace A223212.P798311724204146502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  18 * (A189801 (n + 1) + A189801 n)

end

end A223212.P798311724204146502

namespace A223212

/-- `18*(A189801(n+1)+A189801(n))` -/
def P798311724204146502.Spec : Prop :=
  ∀ n, P798311724204146502.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P798311724204146502.correct : P798311724204146502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P798311724204146502.a, A223212.P7789862753238068417.a] [A189801, A189801.P13906518258485343906.a]

end A223212

/-! ## A223212.P16132921061904603735

`3^(n+1)*A002203(n+2)`
-/

namespace A223212.P16132921061904603735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) * A002203 (n + 2)

end

end A223212.P16132921061904603735

namespace A223212

/-- `3^(n+1)*A002203(n+2)` -/
def P16132921061904603735.Spec : Prop :=
  ∀ n, P16132921061904603735.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16132921061904603735.correct : P16132921061904603735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P16132921061904603735.a, A223212.P7789862753238068417.a] [A002203, A002203.P17775519618444720850.a]

end A223212

/-! ## A223212.P10372366935181969100

`3^(n+1)*A099425(n+2)`
-/

namespace A223212.P10372366935181969100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ (n + 1) : ℤ) * A099425 (n + 2)

end

end A223212.P10372366935181969100

namespace A223212

/-- `3^(n+1)*A099425(n+2)` -/
def P10372366935181969100.Spec : Prop :=
  ∀ n, P10372366935181969100.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10372366935181969100.correct : P10372366935181969100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P10372366935181969100.a, A223212.P7789862753238068417.a] [A099425, A099425.P6176128933877223829.a]

end A223212

/-! ## A223212.P6483523292234497141

`Δ[3*a(n-1)]*A078057(n+1)` with `a(0)=3`
-/

namespace A223212.P6483523292234497141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  3 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A078057 (n + 1)

end

end A223212.P6483523292234497141

namespace A223212

/-- `Δ[3*a(n-1)]*A078057(n+1)` -/
def P6483523292234497141.Spec : Prop :=
  ∀ n, P6483523292234497141.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6483523292234497141.correct : P6483523292234497141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P6483523292234497141.f1, A223212.P6483523292234497141.a, A223212.P7789862753238068417.a] [A078057, A078057.P11711622473166393026.a]

end A223212

/-! ## A223212.P10620983250144563101

`A001333(n+2)*A008776(n+1)`
-/

namespace A223212.P10620983250144563101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 2) * A008776 (n + 1)

end

end A223212.P10620983250144563101

namespace A223212

/-- `A001333(n+2)*A008776(n+1)` -/
def P10620983250144563101.Spec : Prop :=
  ∀ n, P10620983250144563101.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10620983250144563101.correct : P10620983250144563101.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P10620983250144563101.a, A223212.P7789862753238068417.a] [A001333, A001333.P7655660048620087713.a, A008776, A008776.P11088121667404015999.a]

end A223212

/-! ## A223212.P24718979824491963

`A025192(n+2)*A078057(n+1)`
-/

namespace A223212.P24718979824491963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 (n + 2) * A078057 (n + 1)

end

end A223212.P24718979824491963

namespace A223212

/-- `A025192(n+2)*A078057(n+1)` -/
def P24718979824491963.Spec : Prop :=
  ∀ n, P24718979824491963.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P24718979824491963.correct : P24718979824491963.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P24718979824491963.a, A223212.P7789862753238068417.a] [A025192, A025192.P8781029619259186440.a, A078057, A078057.P11711622473166393026.a]

end A223212

/-! ## A223212.P2234240320142001820

`A001333(n+2)*A025192(n+2)`
-/

namespace A223212.P2234240320142001820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (n + 2) * A025192 (n + 2)

end

end A223212.P2234240320142001820

namespace A223212

/-- `A001333(n+2)*A025192(n+2)` -/
def P2234240320142001820.Spec : Prop :=
  ∀ n, P2234240320142001820.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2234240320142001820.correct : P2234240320142001820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P2234240320142001820.a, A223212.P7789862753238068417.a] [A001333, A001333.P7655660048620087713.a, A025192, A025192.P8781029619259186440.a]

end A223212

/-! ## A223212.P25936605712573307

`2*A000244(n+1)*A078057(n+1)`
-/

namespace A223212.P25936605712573307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000244 (n + 1) * A078057 (n + 1))

end

end A223212.P25936605712573307

namespace A223212

/-- `2*A000244(n+1)*A078057(n+1)` -/
def P25936605712573307.Spec : Prop :=
  ∀ n, P25936605712573307.a n = A223212 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P25936605712573307.correct : P25936605712573307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223212] [A223212.P25936605712573307.a, A223212.P7789862753238068417.a] [A000244, A000244.P17162167222172810417.a, A078057, A078057.P11711622473166393026.a]

end A223212

/-!
# A223213: 3X3X3 triangular graph coloring a rectangular array: number of nX3 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223213, there is no canonical definition to state claims against.
-/

/-! ## A223213.P3410981125175526077

`A223218(∑[n+2]+4)`
-/

namespace A223213.P3410981125175526077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223213.P3410981125175526077

/-!
# A223214: 3X3X3 triangular graph coloring a rectangular array: number of nX4 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223214, there is no canonical definition to state claims against.
-/

/-! ## A223214.P6688742217021238347

`A223218(A374004(n+1))`
-/

namespace A223214.P6688742217021238347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 (A374004 (n + 1)).toNat

end

end A223214.P6688742217021238347

/-! ## A223214.P3849294060681476462

`A223218(A141214(n+1))`
-/

namespace A223214.P3849294060681476462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 (A141214 (n + 1)).toNat

end

end A223214.P3849294060681476462

/-!
# A223215: 3X3X3 triangular graph coloring a rectangular array: number of nX5 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223215, there is no canonical definition to state claims against.
-/

/-! ## A223215.P16222315795889164386

`A223218(A374005(n+1))`
-/

namespace A223215.P16222315795889164386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 (A374005 (n + 1)).toNat

end

end A223215.P16222315795889164386

/-!
# A223216: 3X3X3 triangular graph coloring a rectangular array: number of nX6 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223216, there is no canonical definition to state claims against.
-/

/-! ## A223216.P6958506983697071947

`A223218(A374007(n+1))`
-/

namespace A223216.P6958506983697071947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 (A374007 (n + 1)).toNat

end

end A223216.P6958506983697071947

/-!
# A223217: 3X3X3 triangular graph coloring a rectangular array: number of nX7 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223217, there is no canonical definition to state claims against.
-/

/-! ## A223217.P8578558439599193519

`A223218(A374008(n+1))`
-/

namespace A223217.P8578558439599193519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223218 (A374008 (n + 1)).toNat

end

end A223217.P8578558439599193519

/-!
# A223218: T(n,k)=3X3X3 triangular graph coloring a rectangular array: number of nXk 0..5 arrays where 0..5 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223218, there is no canonical definition to state claims against.
-/

/-! ## A223218.P358921682011061815

`A234523(A227594(n+1)+A006257(n))`
-/

namespace A223218.P358921682011061815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234523 (A227594 (n + 1) + A006257 n).toNat

end

end A223218.P358921682011061815

/-!
# A223219: Number of n X n 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223219, there is no canonical definition to state claims against.
-/

/-! ## A223219.P4070086660600953879

`A223227(∑[4*n]+1)`
-/

namespace A223219.P4070086660600953879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223219.P4070086660600953879

/-! ## A223219.P1898700736646267268

`record[A223227(Δ[A235355(n)])]`
-/

namespace A223219.P1898700736646267268
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223219.P1898700736646267268

/-! ## A223219.P5500939863274999738

`record[A003982(n)*A223227(n+1)]`
-/

namespace A223219.P5500939863274999738
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A223227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223219.P5500939863274999738

/-!
# A223220: Number of nX1 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223220, there is no canonical definition to state claims against.
-/

/-! ## A223220.P14550309782856487579

`sqrt(A223221(n+1))`
-/

namespace A223220.P14550309782856487579
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A223221 (n + 1) : ℝ)

end

end A223220.P14550309782856487579

/-! ## A223220.P8910036976464731158

`A223227(∑[n]+1)`
-/

namespace A223220.P8910036976464731158
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223220.P8910036976464731158

/-!
# A223221: Number of nX2 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223221, there is no canonical definition to state claims against.
-/

/-! ## A223221.P1467319422171946856

`A223220(1+n)²`
-/

namespace A223221.P1467319422171946856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223220 (1 + n) ^ 2

end

end A223221.P1467319422171946856

/-! ## A223221.P4101320527431160376

`A223220(n+1)^2`
-/

namespace A223221.P4101320527431160376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223220 (n + 1) ^ 2

end

end A223221.P4101320527431160376

/-! ## A223221.P14544117068311018602

`A223220(A000027(n+1))*A223220(n+1)`
-/

namespace A223221.P14544117068311018602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223220 (A000027 (n + 1)).toNat * A223220 (n + 1)

end

end A223221.P14544117068311018602

/-! ## A223221.P3360346293348825164

`A223220(A008611(3*n))*A223220(n+1)`
-/

namespace A223221.P3360346293348825164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223220 (A008611 (3 * n)).toNat * A223220 (n + 1)

end

end A223221.P3360346293348825164

/-! ## A223221.P10393583458375933338

`A223220(n+1)%A223188(n+1)*A223220(n+1)`
-/

namespace A223221.P10393583458375933338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A223220 (n + 1)) (A223188 (n + 1)) * A223220 (n + 1)

end

end A223221.P10393583458375933338

/-!
# A223222: Number of nX3 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223222, there is no canonical definition to state claims against.
-/

/-! ## A223222.P3633214122994565126

`A223227(∑[n+2]+4)`
-/

namespace A223222.P3633214122994565126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223222.P3633214122994565126

/-!
# A223223: Number of nX4 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223223, there is no canonical definition to state claims against.
-/

/-! ## A223223.P10020533237447325227

`A223227(∑[n+3]+7)`
-/

namespace A223223.P10020533237447325227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A223223.P10020533237447325227

/-!
# A223224: Number of nX5 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223224, there is no canonical definition to state claims against.
-/

/-! ## A223224.P10047818123210109941

`A223227(A167499(n+3))`
-/

namespace A223224.P10047818123210109941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (A167499 (n + 3)).toNat

end

end A223224.P10047818123210109941

/-! ## A223224.P8991382928242294288

`A223227(A374005(n+1))`
-/

namespace A223224.P8991382928242294288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (A374005 (n + 1)).toNat

end

end A223224.P8991382928242294288

/-!
# A223225: Number of nX6 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223225, there is no canonical definition to state claims against.
-/

/-! ## A223225.P16405819786690946939

`A223227(A166136(n+4))`
-/

namespace A223225.P16405819786690946939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (A166136 (n + 4)).toNat

end

end A223225.P16405819786690946939

/-! ## A223225.P12325192194052536120

`A223227(A374007(n+1))`
-/

namespace A223225.P12325192194052536120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (A374007 (n + 1)).toNat

end

end A223225.P12325192194052536120

/-!
# A223226: Number of nX7 0..1 arrays with all rows and columns having a nonnegative second derivative in a quadratic least squares fit, with one and two element arrays taken as having a zero second derivative.

The programs for A223226, there is no canonical definition to state claims against.
-/

/-! ## A223226.P2773827043602341172

`A223227(A167487(n+5))`
-/

namespace A223226.P2773827043602341172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (A167487 (n + 5)).toNat

end

end A223226.P2773827043602341172

/-! ## A223226.P12313697086929861318

`A223227(A374008(n+1))`
-/

namespace A223226.P12313697086929861318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223227 (A374008 (n + 1)).toNat

end

end A223226.P12313697086929861318

/-!
# A223228: Rolling icosahedron footprints: number of n X 3 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223228, there is no canonical definition to state claims against.
-/

/-! ## A223228.P2495692480002832235

`ogf((25-90x)/(1-35x+90x^2))`
-/

namespace A223228.P2495692480002832235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [25, -90] [1, -35, 90] n

end

end A223228.P2495692480002832235

/-! ## A223228.P5294154669883833195

`35*a(n-1)-90*a(n-2)` with `a(0)=25, a(1)=785`
-/

namespace A223228.P5294154669883833195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [25, 785] fun n a =>
  35 * a (n - 1) - 90 * a (n - 2)

end

end A223228.P5294154669883833195

/-! ## A223228.P14783686628324071254

`A223233(∑[n+3]+1)`
-/

namespace A223228.P14783686628324071254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223228.P14783686628324071254

/-!
# A223229: Rolling icosahedron footprints: number of n X 4 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223229, there is no canonical definition to state claims against.
-/

/-! ## A223229.P2004305699025495887

`A223233(A141214(n+1))`
-/

namespace A223229.P2004305699025495887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (A141214 (n + 1)).toNat

end

end A223229.P2004305699025495887

/-!
# A223230: Rolling icosahedron footprints: number of n X 5 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223230, there is no canonical definition to state claims against.
-/

/-! ## A223230.P615117295472981808

`A223233(Δ[A264443(n)])`
-/

namespace A223230.P615117295472981808
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (f1 (n + 1) - f1 n).toNat

end

end A223230.P615117295472981808

/-!
# A223231: Rolling icosahedron footprints: number of nX6 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223231, there is no canonical definition to state claims against.
-/

/-! ## A223231.P12636240691902394866

`A223233(eq[5, A193592(n)])`
-/

namespace A223231.P12636240691902394866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A223231.P12636240691902394866

/-!
# A223232: Rolling icosahedron footprints: number of n X 7 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223232, there is no canonical definition to state claims against.
-/

/-! ## A223232.P9868840639769183110

`A223233(A055999(n+4))`
-/

namespace A223232.P9868840639769183110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (A055999 (n + 4)).toNat

end

end A223232.P9868840639769183110

/-!
# A223234: Rolling icosahedron footprints: number of 2 X n 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223234, the canonical program `A223234.P16416916966436449932` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223234 has offset 1).

The definition of A223234 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223234.P7586782482383015734

`ogf((12-19x-30x^2)/(1-7x-30x^2))`
-/

namespace A223234.P7586782482383015734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -19, -30] [1, -7, -30] n

end

end A223234.P7586782482383015734

namespace A223234

/-- `ogf((12-19x-30x^2)/(1-7x-30x^2))` -/
def P7586782482383015734.Spec : Prop :=
  ∀ n, P7586782482383015734.a n = A223234 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7586782482383015734.correct : P7586782482383015734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223234, Nat.add_sub_cancel, A223234.P7586782482383015734.a, A223234.P16416916966436449932.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A223234

/-! ## A223234.P16416916966436449932

`7*a(n-1)+30*a(n-2)` with `a(0)=12, a(1)=65, a(2)=785`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223234

/-- `7*a(n-1)+30*a(n-2)` -/
def P16416916966436449932.Spec : Prop :=
  ∀ n, (P16416916966436449932.a n : ℤ) = A223234 (n + 1)

theorem P16416916966436449932.correct : P16416916966436449932.Spec := by
  intro n
  simp only [A223234, Nat.add_sub_cancel]

end A223234

/-! ## A223234.P10795160829668782186

`A223233(∑[n+1]+2)`
-/

namespace A223234.P10795160829668782186
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223234.P10795160829668782186

namespace A223234

/-- `A223233(∑[n+1]+2)` -/
def P10795160829668782186.Spec : Prop :=
  ∀ n, P10795160829668782186.a n = A223234 (n + 1)

end A223234

/-!
# A223235: Rolling icosahedron footprints: number of 3 X n 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223235, there is no canonical definition to state claims against.
-/

/-! ## A223235.P10150424732936768794

`A223233(∑[n+2]+4)`
-/

namespace A223235.P10150424732936768794
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223235.P10150424732936768794

/-!
# A223236: Rolling icosahedron footprints: number of 4Xn 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223236, there is no canonical definition to state claims against.
-/

/-! ## A223236.P5389799585105677770

`A223233(A141214(n)+7)`
-/

namespace A223236.P5389799585105677770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (A141214 n + 7).toNat

end

end A223236.P5389799585105677770

/-!
# A223237: Rolling icosahedron footprints: number of 5Xn 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223237, there is no canonical definition to state claims against.
-/

/-! ## A223237.P7647323490095438961

`A223233(A167499(3+n))`
-/

namespace A223237.P7647323490095438961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (A167499 (3 + n)).toNat

end

end A223237.P7647323490095438961

/-!
# A223238: Rolling icosahedron footprints: number of 6Xn 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves along an icosahedral edge.

The programs for A223238, there is no canonical definition to state claims against.
-/

/-! ## A223238.P17767014031352161536

`A223233(A166136(n+4))`
-/

namespace A223238.P17767014031352161536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223233 (A166136 (n + 4)).toNat

end

end A223238.P17767014031352161536

/-!
# A223239: 3-loop graph coloring a rectangular array: number of n X n 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223239, there is no canonical definition to state claims against.
-/

/-! ## A223239.P272080562803319760

`A223247((n+1)²+n²)`
-/

namespace A223239.P272080562803319760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 ((n + 1) ^ 2 + n ^ 2)

end

end A223239.P272080562803319760

/-!
# A223240: 3-loop graph coloring a rectangular array: number of n X 1 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223240, the canonical program `A223240.P12997266302120738544` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223240 has offset 1).

The definition of A223240 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 205 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223240.P1788671459302582825

`ogf((7+11x)/(1-x-6x^2))`
-/

namespace A223240.P1788671459302582825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, 11] [1, -1, -6] n

end

end A223240.P1788671459302582825

namespace A223240

/-- `ogf((7+11x)/(1-x-6x^2))` -/
def P1788671459302582825.Spec : Prop :=
  ∀ n, P1788671459302582825.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P14962152695289272436

`a(n-1)+6*a(n-2)` with `a(0)=7, a(1)=18`
-/

namespace A223240.P14962152695289272436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [7, 18] fun n a =>
  a (n - 1) + 6 * a (n - 2)

end

end A223240.P14962152695289272436

namespace A223240

/-- `a(n-1)+6*a(n-2)` -/
def P14962152695289272436.Spec : Prop :=
  ∀ n, (P14962152695289272436.a n : ℤ) = A223240 (n + 1)

end A223240

/-! ## A223240.P12997266302120738544

`(64*3^(n+1)-9*(-2)^(n+1))/30`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223240

/-- `(64*3^(n+1)-9*(-2)^(n+1))/30` -/
def P12997266302120738544.Spec : Prop :=
  ∀ n, P12997266302120738544.a n = (A223240 (n + 1) : ℚ)

end A223240

/-! ## A223240.P17285576701716489490

`Δ[A015441(n)+3^(n+1)]`
-/

namespace A223240.P17285576701716489490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 n + (3 ^ (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A223240.P17285576701716489490

namespace A223240

/-- `Δ[A015441(n)+3^(n+1)]` -/
def P17285576701716489490.Spec : Prop :=
  ∀ n, P17285576701716489490.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P1184173243034303389

`A102901(n)+2*3^(n+1)`
-/

namespace A223240.P1184173243034303389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 n + (2 * 3 ^ (n + 1) : ℤ)

end

end A223240.P1184173243034303389

namespace A223240

/-- `A102901(n)+2*3^(n+1)` -/
def P1184173243034303389.Spec : Prop :=
  ∀ n, P1184173243034303389.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P17822620611482860024

`3*(a(n-1)-A123344(n))` with `a(0)=7`
-/

namespace A223240.P17822620611482860024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  3 * (a (n - 1) - A123344 n)

end

end A223240.P17822620611482860024

namespace A223240

/-- `3*(a(n-1)-A123344(n))` -/
def P17822620611482860024.Spec : Prop :=
  ∀ n, P17822620611482860024.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P7190653979829890920

`A133467(n+2)-A133467(n)`
-/

namespace A223240.P7190653979829890920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133467 (n + 2) - A133467 n

end

end A223240.P7190653979829890920

namespace A223240

/-- `A133467(n+2)-A133467(n)` -/
def P7190653979829890920.Spec : Prop :=
  ∀ n, P7190653979829890920.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P6828170831053161811

`Δ[A133467(n+1)+A133467(n)]`
-/

namespace A223240.P6828170831053161811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133467 (n + 1) + A133467 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A223240.P6828170831053161811

namespace A223240

/-- `Δ[A133467(n+1)+A133467(n)]` -/
def P6828170831053161811.Spec : Prop :=
  ∀ n, P6828170831053161811.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P12012558041456438541

`A140796(n+1)+A133467(n)+A133467(n)`
-/

namespace A223240.P12012558041456438541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140796 (n + 1) + A133467 n + A133467 n

end

end A223240.P12012558041456438541

namespace A223240

/-- `A140796(n+1)+A133467(n)+A133467(n)` -/
def P12012558041456438541.Spec : Prop :=
  ∀ n, P12012558041456438541.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P10428201407304964313

`A000244(n+1)+A102901(n)+A000244(n+1)`
-/

namespace A223240.P10428201407304964313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (n + 1) + (A102901 n + A000244 (n + 1))

end

end A223240.P10428201407304964313

namespace A223240

/-- `A000244(n+1)+A102901(n)+A000244(n+1)` -/
def P10428201407304964313.Spec : Prop :=
  ∀ n, P10428201407304964313.a n = A223240 (n + 1)

end A223240

/-! ## A223240.P10596987163092637238

`A140725(n+1)+A140796(n+1)+A102901(n)`
-/

namespace A223240.P10596987163092637238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140725 (n + 1) + (A140796 (n + 1) + A102901 n)

end

end A223240.P10596987163092637238

namespace A223240

/-- `A140725(n+1)+A140796(n+1)+A102901(n)` -/
def P10596987163092637238.Spec : Prop :=
  ∀ n, P10596987163092637238.a n = A223240 (n + 1)

end A223240

/-!
# A223241: 3-loop graph coloring a rectangular array: number of n X 2 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223241, the canonical program `A223241.P8040308150240833249` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223241 has offset 1).

The definition of A223241 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 123 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223241.P6561452133169396984

`ogf((18-24x)/(1-7x+4x^2))`
-/

namespace A223241.P6561452133169396984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [18, -24] [1, -7, 4] n

end

end A223241.P6561452133169396984

namespace A223241

/-- `ogf((18-24x)/(1-7x+4x^2))` -/
def P6561452133169396984.Spec : Prop :=
  ∀ n, P6561452133169396984.a n = A223241 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6561452133169396984.correct : P6561452133169396984.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223241, Nat.add_sub_cancel, A223241.P6561452133169396984.a, A223241.P8040308150240833249.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223241

/-! ## A223241.P8040308150240833249

`7*a(n-1)-4*a(n-2)` with `a(0)=18, a(1)=102`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223241

/-- `7*a(n-1)-4*a(n-2)` -/
def P8040308150240833249.Spec : Prop :=
  ∀ n, P8040308150240833249.a n = A223241 (n + 1)

theorem P8040308150240833249.correct : P8040308150240833249.Spec := by
  intro n
  simp only [A223241, Nat.add_sub_cancel]

end A223241

/-! ## A223241.P7264242950515932126

`A223247(∑[n+1]+2)`
-/

namespace A223241.P7264242950515932126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223241.P7264242950515932126

namespace A223241

/-- `A223247(∑[n+1]+2)` -/
def P7264242950515932126.Spec : Prop :=
  ∀ n, P7264242950515932126.a n = A223241 (n + 1)

end A223241

/-! ## A223241.P8180560349580554127

`record[gcd(A002262(n), A223247(n+2))]`
-/

namespace A223241.P8180560349580554127
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A223247 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223241.P8180560349580554127

namespace A223241

/-- `record[gcd(A002262(n), A223247(n+2))]` -/
def P8180560349580554127.Spec : Prop :=
  ∀ n, (P8180560349580554127.a n : ℤ) = A223241 (n + 1)

end A223241

/-!
# A223242: 3-loop graph coloring a rectangular array: number of n X 3 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223242, there is no canonical definition to state claims against.
-/

/-! ## A223242.P4715947874967736741

`A223247(∑[n+2]+4)`
-/

namespace A223242.P4715947874967736741
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223242.P4715947874967736741

/-!
# A223243: 3-loop graph coloring a rectangular array: number of n X 4 0..6 arrays where 0..6 label nodes of a graph with edges (0,1), (1,2), (2,0), (0,3), (3,4), (4,0), (0,5), (5,6), and (6,0), and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223243, there is no canonical definition to state claims against.
-/

/-! ## A223243.P9585596214404320713

`A223247(A055999(n)+10)`
-/

namespace A223243.P9585596214404320713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A055999 n + 10).toNat

end

end A223243.P9585596214404320713

/-! ## A223243.P7358250900728868554

`A223247(A141214(n+1))`
-/

namespace A223243.P7358250900728868554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A141214 (n + 1)).toNat

end

end A223243.P7358250900728868554

/-!
# A223244: 3-loop graph coloring a rectangular array: number of nX5 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223244, there is no canonical definition to state claims against.
-/

/-! ## A223244.P4266407053321114450

`A223247(A167499(n+3))`
-/

namespace A223244.P4266407053321114450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A167499 (n + 3)).toNat

end

end A223244.P4266407053321114450

/-! ## A223244.P17601809547540296471

`A223247(A374005(n+1))`
-/

namespace A223244.P17601809547540296471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A374005 (n + 1)).toNat

end

end A223244.P17601809547540296471

/-!
# A223245: 3-loop graph coloring a rectangular array: number of nX6 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223245, there is no canonical definition to state claims against.
-/

/-! ## A223245.P4295300457059151156

`A223247(A000124(n+6)-(n+1))`
-/

namespace A223245.P4295300457059151156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A000124 (n + 6) - (n + 1 : ℤ)).toNat

end

end A223245.P4295300457059151156

/-! ## A223245.P16682377321703641696

`A223247(A374007(n+1))`
-/

namespace A223245.P16682377321703641696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A374007 (n + 1)).toNat

end

end A223245.P16682377321703641696

/-!
# A223246: 3-loop graph coloring a rectangular array: number of nX7 0..6 arrays where 0..6 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223246, there is no canonical definition to state claims against.
-/

/-! ## A223246.P7347403415586558899

`A223247(A167614(n+5)+4)`
-/

namespace A223246.P7347403415586558899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A167614 (n + 5) + 4).toNat

end

end A223246.P7347403415586558899

/-! ## A223246.P13211630463962581560

`A223247(A374008(n+1))`
-/

namespace A223246.P13211630463962581560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223247 (A374008 (n + 1)).toNat

end

end A223246.P13211630463962581560

/-!
# A223248: Two-loop graph coloring a rectangular array: number of n X n 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223248, there is no canonical definition to state claims against.
-/

/-! ## A223248.P1875006310225825789

`A223255(∑[4*n]+1)`
-/

namespace A223248.P1875006310225825789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223248.P1875006310225825789

/-! ## A223248.P9612455078072714486

`record[A003982(n)*A223255(n+1)]`
-/

namespace A223248.P9612455078072714486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A223255 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223248.P9612455078072714486

/-! ## A223248.P17635183281176691387

`record[gcd(A114327(n), A223255(n+1))]`
-/

namespace A223248.P17635183281176691387
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A223255 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223248.P17635183281176691387

/-! ## A223248.P3753387702715742520

`record[A077606(n+1)*A223255(n+1)]`
-/

namespace A223248.P3753387702715742520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077606 (n + 1) * A223255 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223248.P3753387702715742520

/-!
# A223249: Two-loop graph coloring a rectangular array: number of n X 2 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223249, the canonical program `A223249.P4183320366044125358` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223249 has offset 1).

The definition of A223249 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223249.P18117963405549566170

`ogf((12-8x)/(1-5x+2x^2))`
-/

namespace A223249.P18117963405549566170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -8] [1, -5, 2] n

end

end A223249.P18117963405549566170

namespace A223249

/-- `ogf((12-8x)/(1-5x+2x^2))` -/
def P18117963405549566170.Spec : Prop :=
  ∀ n, P18117963405549566170.a n = A223249 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P18117963405549566170.correct : P18117963405549566170.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223249, Nat.add_sub_cancel, A223249.P18117963405549566170.a, A223249.P4183320366044125358.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223249

/-! ## A223249.P4183320366044125358

`5*a(n-1)-2*a(n-2)` with `a(0)=12, a(1)=52`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223249

/-- `5*a(n-1)-2*a(n-2)` -/
def P4183320366044125358.Spec : Prop :=
  ∀ n, P4183320366044125358.a n = A223249 (n + 1)

theorem P4183320366044125358.correct : P4183320366044125358.Spec := by
  intro n
  simp only [A223249, Nat.add_sub_cancel]

end A223249

/-! ## A223249.P12642751694207365613

`4*A052984(1+n)`
-/

namespace A223249.P12642751694207365613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A052984 (1 + n)

end

end A223249.P12642751694207365613

namespace A223249

/-- `4*A052984(1+n)` -/
def P12642751694207365613.Spec : Prop :=
  ∀ n, P12642751694207365613.a n = A223249 (n + 1)

end A223249

/-! ## A223249.P8134724812317267548

`lcm(4, A152594(n+2))`
-/

namespace A223249.P8134724812317267548
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 4 (A152594 (n + 2))

end

end A223249.P8134724812317267548

namespace A223249

/-- `lcm(4, A152594(n+2))` -/
def P8134724812317267548.Spec : Prop :=
  ∀ n, (P8134724812317267548.a n : ℤ) = A223249 (n + 1)

end A223249

/-! ## A223249.P7644465528181855938

`2*(A159289(n)+A107839(n))`
-/

namespace A223249.P7644465528181855938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A159289 n + A107839 n)

end

end A223249.P7644465528181855938

namespace A223249

/-- `2*(A159289(n)+A107839(n))` -/
def P7644465528181855938.Spec : Prop :=
  ∀ n, P7644465528181855938.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7644465528181855938.correct : P7644465528181855938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P7644465528181855938.a, A223249.P4183320366044125358.a] [A107839, A107839.P12919634097150429934.a, A159289, A159289.P11026833885197505638.a]

end A223249

/-! ## A223249.P1637317630327346956

`4*(A052913(n)+A020698(n))`
-/

namespace A223249.P1637317630327346956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A052913 n + A020698 n)

end

end A223249.P1637317630327346956

namespace A223249

/-- `4*(A052913(n)+A020698(n))` -/
def P1637317630327346956.Spec : Prop :=
  ∀ n, P1637317630327346956.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1637317630327346956.correct : P1637317630327346956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P1637317630327346956.a, A223249.P4183320366044125358.a] [A020698, A020698.P10314354358028169608.a, A052913, A052913.P11197689299417475169.a]

end A223249

/-! ## A223249.P7535472758184326385

`A106709(n)+6*A020698(n)`
-/

namespace A223249.P7535472758184326385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106709 n + 6 * A020698 n

end

end A223249.P7535472758184326385

namespace A223249

/-- `A106709(n)+6*A020698(n)` -/
def P7535472758184326385.Spec : Prop :=
  ∀ n, P7535472758184326385.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7535472758184326385.correct : P7535472758184326385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P7535472758184326385.a, A223249.P4183320366044125358.a] [A020698, A020698.P10314354358028169608.a, A106709, A106709.P17410200362490289654.a]

end A223249

/-! ## A223249.P3596145913640985414

`2*(A147722(n+1)+A052913(n+1))`
-/

namespace A223249.P3596145913640985414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A147722 (n + 1) + A052913 (n + 1))

end

end A223249.P3596145913640985414

namespace A223249

/-- `2*(A147722(n+1)+A052913(n+1))` -/
def P3596145913640985414.Spec : Prop :=
  ∀ n, P3596145913640985414.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3596145913640985414.correct : P3596145913640985414.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P3596145913640985414.a, A223249.P4183320366044125358.a] [A052913, A052913.P11197689299417475169.a, A147722, A147722.P12009439855329277847.a]

end A223249

/-! ## A223249.P17794088936619475824

`2*(A107839(n+1)+A005824(2*n+1))`
-/

namespace A223249.P17794088936619475824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A107839 (n + 1) + A005824 (2 * n + 1))

end

end A223249.P17794088936619475824

namespace A223249

/-- `2*(A107839(n+1)+A005824(2*n+1))` -/
def P17794088936619475824.Spec : Prop :=
  ∀ n, P17794088936619475824.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17794088936619475824.correct : P17794088936619475824.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P17794088936619475824.a, A223249.P4183320366044125358.a] [A005824, A005824.P4946524699460849175.a, A107839, A107839.P12919634097150429934.a]

end A223249

/-! ## A223249.P14929215059144894799

`A020698(n+1)+A147722(n)+A020698(n)`
-/

namespace A223249.P14929215059144894799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020698 (n + 1) + (A147722 n + A020698 n)

end

end A223249.P14929215059144894799

namespace A223249

/-- `A020698(n+1)+A147722(n)+A020698(n)` -/
def P14929215059144894799.Spec : Prop :=
  ∀ n, P14929215059144894799.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14929215059144894799.correct : P14929215059144894799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P14929215059144894799.a, A223249.P4183320366044125358.a] [A020698, A020698.P10314354358028169608.a, A147722, A147722.P12009439855329277847.a]

end A223249

/-! ## A223249.P10961002646035909736

`A159289(n)+A159289(n)-A106709(n+1)`
-/

namespace A223249.P10961002646035909736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159289 n + (A159289 n - A106709 (n + 1))

end

end A223249.P10961002646035909736

namespace A223249

/-- `A159289(n)+A159289(n)-A106709(n+1)` -/
def P10961002646035909736.Spec : Prop :=
  ∀ n, P10961002646035909736.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10961002646035909736.correct : P10961002646035909736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P10961002646035909736.a, A223249.P4183320366044125358.a] [A106709, A106709.P17410200362490289654.a, A159289, A159289.P11026833885197505638.a]

end A223249

/-! ## A223249.P10775471463656731877

`Δ[4*∑[A052984(n)]]`
-/

namespace A223249.P10775471463656731877
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052984 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A223249.P10775471463656731877

namespace A223249

/-- `Δ[4*∑[A052984(n)]]` -/
def P10775471463656731877.Spec : Prop :=
  ∀ n, P10775471463656731877.a n = A223249 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10775471463656731877.correct : P10775471463656731877.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223249] [A223249.P10775471463656731877.f2, A223249.P10775471463656731877.f1, A223249.P10775471463656731877.a, A223249.P4183320366044125358.a] [A052984, A052984.P4855201715455089674.a]

end A223249

/-!
# A223250: Two-loop graph coloring a rectangular array: number of n X 3 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223250, the canonical program `A223250.P15368709251161338628` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223250 has offset 1).

The definition of A223250 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223250.P15368709251161338628

`ogf((32+172x-700x^2-184x^3+312x^4)/(1-2x-75x^2+126x^3+70x^4-48x^5))`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223250

/-- `ogf((32+172x-700x^2-184x^3+312x^4)/(1-2x-75x^2+126x^3+70x^4-48x^5))` -/
def P15368709251161338628.Spec : Prop :=
  ∀ n, P15368709251161338628.a n = A223250 (n + 1)

theorem P15368709251161338628.correct : P15368709251161338628.Spec := by
  intro n
  simp only [A223250, Nat.add_sub_cancel]

end A223250

/-! ## A223250.P13218035517806650628

`A223255(∑[n+2]+4)`
-/

namespace A223250.P13218035517806650628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223250.P13218035517806650628

namespace A223250

/-- `A223255(∑[n+2]+4)` -/
def P13218035517806650628.Spec : Prop :=
  ∀ n, P13218035517806650628.a n = A223250 (n + 1)

end A223250

/-!
# A223251: Two-loop graph coloring a rectangular array: number of n X 4 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223251, there is no canonical definition to state claims against.
-/

/-! ## A223251.P11176842371501701661

`A223255(A374004(n+1))`
-/

namespace A223251.P11176842371501701661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (A374004 (n + 1)).toNat

end

end A223251.P11176842371501701661

/-! ## A223251.P6157081109412585137

`A223255(A141214(n+1))`
-/

namespace A223251.P6157081109412585137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (A141214 (n + 1)).toNat

end

end A223251.P6157081109412585137

/-!
# A223252: Two-loop graph coloring a rectangular array: number of nX5 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223252, there is no canonical definition to state claims against.
-/

/-! ## A223252.P28308170950720351

`A223255(A374005(n+1))`
-/

namespace A223252.P28308170950720351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (A374005 (n + 1)).toNat

end

end A223252.P28308170950720351

/-!
# A223253: Two-loop graph coloring a rectangular array: number of nX6 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223253, there is no canonical definition to state claims against.
-/

/-! ## A223253.P11304138258913702017

`A223255(A374007(n+1))`
-/

namespace A223253.P11304138258913702017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (A374007 (n + 1)).toNat

end

end A223253.P11304138258913702017

/-!
# A223254: Two-loop graph coloring a rectangular array: number of nX7 0..4 arrays where 0..4 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223254, there is no canonical definition to state claims against.
-/

/-! ## A223254.P15198011456374838151

`A223255(A374008(n+1))`
-/

namespace A223254.P15198011456374838151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223255 (A374008 (n + 1)).toNat

end

end A223254.P15198011456374838151

/-!
# A223256: Triangle read by rows: T(0,0)=1; for n>=1 T(n,k) is the numerator of the coefficient of x^k in the characteristic polynomial of the matrix realizing the transformation to Jacobi coordinates for a system of n particles on a line.

The programs for A223256, there is no canonical definition to state claims against.
-/

/-! ## A223256.P16270557916567131791

`A026741(A298854(n)^A351356(n+1))`
-/

namespace A223256.P16270557916567131791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (SequenceMachineLib.roundAway ((A298854 n : ℚ) ^ (A351356 (n + 1) : ℤ))).toNat

end

end A223256.P16270557916567131791

/-! ## A223256.P588145934311690100

`A104192(A180959(n)^A287383(n))`
-/

namespace A223256.P588145934311690100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104192 (SequenceMachineLib.roundAway ((A180959 n : ℚ) ^ (A287383 n : ℤ))).toNat

end

end A223256.P588145934311690100

/-! ## A223256.P17203085461001763430

`A042996(A022166(n)%A052023(n+1))`
-/

namespace A223256.P17203085461001763430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042996 (Int.tmod (A022166 n) (A052023 (n + 1))).toNat

end

end A223256.P17203085461001763430

/-! ## A223256.P17244925731163134601

`or(1, A008292(n+1)-A283826(A068045(n))-1)`
-/

namespace A223256.P17244925731163134601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A008292 (n + 1) - A283826 (A068045 n).toNat - 1)

end

end A223256.P17244925731163134601

/-!
# A223257: Triangle read by rows: T(0,0)=1; for n>=1 T(n,k) is the denominator of the coefficient of x^k in the characteristic polynomial of the matrix realizing the transformation to Jacobi coordinates for a system of n particles on a line.

The programs for A223257, there is no canonical definition to state claims against.
-/

/-! ## A223257.P8390708992527965157

`A277173(A183342(n+1))%A114823(A122978(n+1))`
-/

namespace A223257.P8390708992527965157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A277173 (A183342 (n + 1)).toNat) (A114823 (A122978 (n + 1)).toNat)

end

end A223257.P8390708992527965157

/-! ## A223257.P5274459918492400372

`A047726(A176795(n)+6)`
-/

namespace A223257.P5274459918492400372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047726 (A176795 n + 6).toNat

end

end A223257.P5274459918492400372

/-! ## A223257.P5211587401926690165

`A155864(lt[A007690(n), A007091(n+2)])`
-/

namespace A223257.P5211587401926690165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007690 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007091 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155864 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A223257.P5211587401926690165

/-! ## A223257.P2842374534948448614

`A047726(A060628(n))`
-/

namespace A223257.P2842374534948448614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047726 (A060628 n).toNat

end

end A223257.P2842374534948448614

/-!
# A223258: Rolling icosahedron footprints: number of n X 3 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or vertical neighbor moves along an icosahedral edge.

The programs for A223258, there is no canonical definition to state claims against.
-/

/-! ## A223258.P10241998462298621334

`ogf((25-105x)/(1-38x+129x^2))`
-/

namespace A223258.P10241998462298621334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [25, -105] [1, -38, 129] n

end

end A223258.P10241998462298621334

/-! ## A223258.P9854128063974629354

`38*a(n-1)-129*a(n-2)` with `a(0)=25, a(1)=845`
-/

namespace A223258.P9854128063974629354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [25, 845] fun n a =>
  38 * a (n - 1) - 129 * a (n - 2)

end

end A223258.P9854128063974629354

/-! ## A223258.P1401147091884087683

`A223263(∑[n+2]+4)`
-/

namespace A223258.P1401147091884087683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223263 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223258.P1401147091884087683

/-!
# A223259: Rolling icosahedron footprints: number of nX4 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or vertical neighbor moves along an icosahedral edge.

The programs for A223259, there is no canonical definition to state claims against.
-/

/-! ## A223259.P720489581424275383

`A223263(A374004(n+1))`
-/

namespace A223259.P720489581424275383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223263 (A374004 (n + 1)).toNat

end

end A223259.P720489581424275383

/-! ## A223259.P11757216376579116233

`A223263(A141214(n+1))`
-/

namespace A223259.P11757216376579116233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223263 (A141214 (n + 1)).toNat

end

end A223259.P11757216376579116233

/-!
# A223260: Rolling icosahedron footprints: number of nX5 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or vertical neighbor moves along an icosahedral edge.

The programs for A223260, there is no canonical definition to state claims against.
-/

/-! ## A223260.P8226393969427337276

`A223263(A374005(n+1))`
-/

namespace A223260.P8226393969427337276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223263 (A374005 (n + 1)).toNat

end

end A223260.P8226393969427337276

/-!
# A223261: Rolling icosahedron footprints: number of nX6 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or vertical neighbor moves along an icosahedral edge.

The programs for A223261, there is no canonical definition to state claims against.
-/

/-! ## A223261.P2709379285483044791

`A223263(A374007(n+1))`
-/

namespace A223261.P2709379285483044791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223263 (A374007 (n + 1)).toNat

end

end A223261.P2709379285483044791

/-!
# A223262: Rolling icosahedron footprints: number of nX7 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or vertical neighbor moves along an icosahedral edge.

The programs for A223262, there is no canonical definition to state claims against.
-/

/-! ## A223262.P7360342272702124855

`A223263(A141214(n+4)-3)`
-/

namespace A223262.P7360342272702124855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223263 (A141214 (n + 4) - 3).toNat

end

end A223262.P7360342272702124855

/-!
# A223263: T(n,k)=Rolling icosahedron footprints: number of nXk 0..11 arrays starting with 0 where 0..11 label vertices of an icosahedron and every array movement to a horizontal or vertical neighbor moves along an icosahedral edge.

The programs for A223263, there is no canonical definition to state claims against.
-/

/-! ## A223263.P3176824837756167633

`A370297(A373692(n+1))`
-/

namespace A223263.P3176824837756167633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370297 (A373692 (n + 1)).toNat

end

end A223263.P3176824837756167633

/-! ## A223263.P1705064043660850361

`∏{e}[A300938(n+1), #²+4]`
-/

namespace A223263.P1705064043660850361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300938 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p ^ 2 + 4)

end

end A223263.P1705064043660850361

/-! ## A223263.P8015653954108078977

`A370297(A118171(n))`
-/

namespace A223263.P8015653954108078977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370297 (A118171 n).toNat

end

end A223263.P8015653954108078977

/-!
# A223264: Rolling cube footprints: number of n X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223264, there is no canonical definition to state claims against.
-/

/-! ## A223264.P3500883597051432407

`A223269(∑[4*n]+1)`
-/

namespace A223264.P3500883597051432407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223264.P3500883597051432407

/-!
# A223265: Rolling cube footprints: number of n X 4 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223265, there is no canonical definition to state claims against.
-/

/-! ## A223265.P8477589576284197344

`A223269(A141214(n+1))`
-/

namespace A223265.P8477589576284197344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (A141214 (n + 1)).toNat

end

end A223265.P8477589576284197344

/-!
# A223266: Rolling cube footprints: number of n X 5 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223266, there is no canonical definition to state claims against.
-/

/-! ## A223266.P10737251996049265014

`A223269(Δ[A023545(n+1)])`
-/

namespace A223266.P10737251996049265014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (f1 (n + 1) - f1 n).toNat

end

end A223266.P10737251996049265014

/-!
# A223267: Rolling cube footprints: number of nX6 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223267, there is no canonical definition to state claims against.
-/

/-! ## A223267.P4538770628735978172

`A223269(A052905(3+n))`
-/

namespace A223267.P4538770628735978172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (A052905 (3 + n)).toNat

end

end A223267.P4538770628735978172

/-!
# A223269: T(n,k)=Rolling cube face footprints: number of nXk 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223269, there is no canonical definition to state claims against.
-/

/-! ## A223269.P10782839431147839903

`A255588(A232920(n+1)*A298970(n+1))`
-/

namespace A223269.P10782839431147839903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255588 (A232920 (n + 1) * A298970 (n + 1)).toNat

end

end A223269.P10782839431147839903

/-! ## A223269.P4651676534329221462

`A052126(A232920(n+1)*A298970(n+1))`
-/

namespace A223269.P4651676534329221462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052126 (A232920 (n + 1) * A298970 (n + 1)).toNat

end

end A223269.P4651676534329221462

/-! ## A223269.P14968821574363276614

`A055034(A232920(n+1)*A298970(n+1))`
-/

namespace A223269.P14968821574363276614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055034 (A232920 (n + 1) * A298970 (n + 1)).toNat

end

end A223269.P14968821574363276614

/-!
# A223270: Rolling cube footprints: number of 2 X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223270, there is no canonical definition to state claims against.
-/

/-! ## A223270.P10555684444086420428

`ogf(6/(1-8x-32x^2))`
-/

namespace A223270.P10555684444086420428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6] [1, -8, -32] n

end

end A223270.P10555684444086420428

/-! ## A223270.P10299379309008350907

`8*a(n-1)+32*a(n-2)` with `a(0)=6, a(1)=48`
-/

namespace A223270.P10299379309008350907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [6, 48] fun n a =>
  8 * a (n - 1) + 32 * a (n - 2)

end

end A223270.P10299379309008350907

/-! ## A223270.P14398203825033162527

`4^n*A239171(n+1)`
-/

namespace A223270.P14398203825033162527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A239171 (n + 1)

end

end A223270.P14398203825033162527

/-! ## A223270.P16191270334483400531

`∑[A080040(n)]*A164346(n)`
-/

namespace A223270.P16191270334483400531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080040 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A164346 n

end

end A223270.P16191270334483400531

/-! ## A223270.P12879664663611126411

`2*A000079(n)²*A083337(n+1)`
-/

namespace A223270.P12879664663611126411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000079 n ^ 2 * A083337 (n + 1)

end

end A223270.P12879664663611126411

/-! ## A223270.P8360973664380483629

`Δ[A000079(n)²]*Δ[A052948(n+1)]`
-/

namespace A223270.P8360973664380483629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (f2 (n + 1) - f2 n)

end

end A223270.P8360973664380483629

/-! ## A223270.P819617464288258584

`A002605(n+1)*A007283(2*n+1)`
-/

namespace A223270.P819617464288258584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 (n + 1) * A007283 (2 * n + 1)

end

end A223270.P819617464288258584

/-!
# A223271: Rolling cube footprints: number of 3 X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223271, there is no canonical definition to state claims against.
-/

/-! ## A223271.P3058311774022579624

`A223269(∑[n+2]+4)`
-/

namespace A223271.P3058311774022579624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223271.P3058311774022579624

/-! ## A223271.P1675853919371252962

`record[A223269(A167614(C(comp[∑[n]]-n, 2)-n))]`
-/

namespace A223271.P1675853919371252962
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (A167614 (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 - n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223271.P1675853919371252962

/-!
# A223272: Rolling cube footprints: number of 4Xn 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223272, there is no canonical definition to state claims against.
-/

/-! ## A223272.P11996463994915467603

`A223269(C(n+5, 2)-n)`
-/

namespace A223272.P11996463994915467603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (Nat.choose (n + 5) 2 - n)

end

end A223272.P11996463994915467603

/-!
# A223273: Rolling cube footprints: number of 5Xn 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223273, there is no canonical definition to state claims against.
-/

/-! ## A223273.P14073184798008117809

`A223269(A167499(n+3))`
-/

namespace A223273.P14073184798008117809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (A167499 (n + 3)).toNat

end

end A223273.P14073184798008117809

/-!
# A223274: Rolling cube footprints: number of 6Xn 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223274, there is no canonical definition to state claims against.
-/

/-! ## A223274.P4685986131504338408

`A223269(A166136(n+4))`
-/

namespace A223274.P4685986131504338408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (A166136 (n + 4)).toNat

end

end A223274.P4685986131504338408

/-!
# A223275: Rolling cube footprints: number of 7 X n 0..5 arrays starting with 0 where 0..5 label faces of a cube and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across a corresponding cube edge.

The programs for A223275, there is no canonical definition to state claims against.
-/

/-! ## A223275.P8203696121409364813

`A223269(A000124(n+6)+6)`
-/

namespace A223275.P8203696121409364813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223269 (A000124 (n + 6) + 6).toNat

end

end A223275.P8203696121409364813

/-!
# A223276: Rolling icosahedron face footprints: number of n X n 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223276, there is no canonical definition to state claims against.
-/

/-! ## A223276.P7874910343933259110

`A223282(∑[4*n]+1)`
-/

namespace A223276.P7874910343933259110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223276.P7874910343933259110

/-! ## A223276.P14111660070808461504

`record[gcd(A214292(n), A223282(n+1))]`
-/

namespace A223276.P14111660070808461504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A214292 n) (A223282 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223276.P14111660070808461504

/-!
# A223277: Rolling icosahedron face footprints: number of n X 3 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223277, the canonical program `A223277.P11847857013027741488` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223277 has offset 1).

The definition of A223277 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223277.P3354830703633868831

`ogf((9-12x)/(1-11x+12x^2))`
-/

namespace A223277.P3354830703633868831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -12] [1, -11, 12] n

end

end A223277.P3354830703633868831

namespace A223277

/-- `ogf((9-12x)/(1-11x+12x^2))` -/
def P3354830703633868831.Spec : Prop :=
  ∀ n, P3354830703633868831.a n = A223277 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3354830703633868831.correct : P3354830703633868831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223277, Nat.add_sub_cancel, A223277.P3354830703633868831.a, A223277.P11847857013027741488.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223277

/-! ## A223277.P11847857013027741488

`11*a(n-1)-12*a(n-2)` with `a(0)=9, a(1)=87`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223277

/-- `11*a(n-1)-12*a(n-2)` -/
def P11847857013027741488.Spec : Prop :=
  ∀ n, P11847857013027741488.a n = A223277 (n + 1)

theorem P11847857013027741488.correct : P11847857013027741488.Spec := by
  intro n
  simp only [A223277, Nat.add_sub_cancel]

end A223277

/-! ## A223277.P11491537817010197338

`A223299(n+2)/A002063(n+1)*A000302(n)`
-/

namespace A223277.P11491537817010197338
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A223299 (n + 2) : ℚ) / (A002063 (n + 1) : ℚ) * (A000302 n : ℚ)

end

end A223277.P11491537817010197338

namespace A223277

/-- `A223299(n+2)/A002063(n+1)*A000302(n)` -/
def P11491537817010197338.Spec : Prop :=
  ∀ n, P11491537817010197338.a n = (A223277 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11491537817010197338.correct : P11491537817010197338.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A223277] [A223277.P11491537817010197338.a, A223277.P11847857013027741488.a] [A000302, A000302.P5166485833484575275.a, A002063, A002063.P1972411913122348718.a, A223299, A223299.P2803462563803056230.a]

end A223277

/-! ## A223277.P17884348907621067770

`A223282(∑[n+3]+1)`
-/

namespace A223277.P17884348907621067770
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223277.P17884348907621067770

namespace A223277

/-- `A223282(∑[n+3]+1)` -/
def P17884348907621067770.Spec : Prop :=
  ∀ n, P17884348907621067770.a n = A223277 (n + 1)

end A223277

/-!
# A223278: Rolling icosahedron face footprints: number of n X 4 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223278, there is no canonical definition to state claims against.
-/

/-! ## A223278.P12208619589293757209

`ogf((27-108x)/(1-17x+36x^2))`
-/

namespace A223278.P12208619589293757209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [27, -108] [1, -17, 36] n

end

end A223278.P12208619589293757209

/-! ## A223278.P11530332677915027998

`17*a(n-1)-36*a(n-2)` with `a(0)=27, a(1)=351`
-/

namespace A223278.P11530332677915027998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [27, 351] fun n a =>
  17 * a (n - 1) - 36 * a (n - 2)

end

end A223278.P11530332677915027998

/-! ## A223278.P8727260924933304747

`A223282(A141214(n+1))`
-/

namespace A223278.P8727260924933304747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A141214 (n + 1)).toNat

end

end A223278.P8727260924933304747

/-!
# A223279: Rolling icosahedron face footprints: number of n X 5 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223279, there is no canonical definition to state claims against.
-/

/-! ## A223279.P1944377074965610497

`A223282(Δ[A264443(n)])`
-/

namespace A223279.P1944377074965610497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (f1 (n + 1) - f1 n).toNat

end

end A223279.P1944377074965610497

/-!
# A223280: Rolling icosahedron face footprints: number of nX6 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223280, there is no canonical definition to state claims against.
-/

/-! ## A223280.P1383495943310195613

`A223282(A052905(n+3))`
-/

namespace A223280.P1383495943310195613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A052905 (n + 3)).toNat

end

end A223280.P1383495943310195613

/-!
# A223281: Rolling icosahedron face footprints: number of nX7 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223281, there is no canonical definition to state claims against.
-/

/-! ## A223281.P2387965606897089525

`A223282(A055999(n+4))`
-/

namespace A223281.P2387965606897089525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A055999 (n + 4)).toNat

end

end A223281.P2387965606897089525

/-!
# A223282: T(n,k)=Rolling icosahedron face footprints: number of nXk 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223282, there is no canonical definition to state claims against.
-/

/-! ## A223282.P1533718647197629238

`A223480(n+1)-A270256(A100793(n))`
-/

namespace A223282.P1533718647197629238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223480 (n + 1) - A270256 (A100793 n).toNat

end

end A223282.P1533718647197629238

/-! ## A223282.P2763451025412292119

`A223480(n+1)-A331428(A293326(n))`
-/

namespace A223282.P2763451025412292119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223480 (n + 1) - A331428 (A293326 n).toNat

end

end A223282.P2763451025412292119

/-!
# A223283: Rolling icosahedron face footprints: number of 2 X n 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223283, the canonical program `A223283.P16520387215469201581` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223283 has offset 1).

The definition of A223283 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 156 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223283.P9963174416368023409

`ogf((20-45x-78x^2)/(1-3x-6x^2))`
-/

namespace A223283.P9963174416368023409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [20, -45, -78] [1, -3, -6] n

end

end A223283.P9963174416368023409

namespace A223283

/-- `ogf((20-45x-78x^2)/(1-3x-6x^2))` -/
def P9963174416368023409.Spec : Prop :=
  ∀ n, P9963174416368023409.a n = A223283 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P9963174416368023409.correct : P9963174416368023409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223283, Nat.add_sub_cancel, A223283.P9963174416368023409.a, A223283.P16520387215469201581.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A223283

/-! ## A223283.P16520387215469201581

`3*a(n-1)+6*a(n-2)` with `a(0)=20, a(1)=15, a(2)=87`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223283

/-- `3*a(n-1)+6*a(n-2)` -/
def P16520387215469201581.Spec : Prop :=
  ∀ n, (P16520387215469201581.a n : ℤ) = A223283 (n + 1)

theorem P16520387215469201581.correct : P16520387215469201581.Spec := by
  intro n
  simp only [A223283, Nat.add_sub_cancel]

end A223283

/-! ## A223283.P2703052209387347209

`A223282(∑[n+1]+2)`
-/

namespace A223283.P2703052209387347209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223283.P2703052209387347209

namespace A223283

/-- `A223282(∑[n+1]+2)` -/
def P2703052209387347209.Spec : Prop :=
  ∀ n, P2703052209387347209.a n = A223283 (n + 1)

end A223283

/-!
# A223284: Rolling icosahedron face footprints: number of 3 X n 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223284, there is no canonical definition to state claims against.
-/

/-! ## A223284.P166358852227163934

`A223282(∑[n+2]+4)`
-/

namespace A223284.P166358852227163934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223284.P166358852227163934

/-!
# A223285: Rolling icosahedron face footprints: number of 4 X n 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223285, there is no canonical definition to state claims against.
-/

/-! ## A223285.P2212864238826416476

`A223282(A141214(n)+7)`
-/

namespace A223285.P2212864238826416476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A141214 n + 7).toNat

end

end A223285.P2212864238826416476

/-!
# A223286: Rolling icosahedron face footprints: number of 5Xn 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223286, there is no canonical definition to state claims against.
-/

/-! ## A223286.P15272796240216498685

`A223282(A167499(n+3))`
-/

namespace A223286.P15272796240216498685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A167499 (n + 3)).toNat

end

end A223286.P15272796240216498685

/-!
# A223287: Rolling icosahedron face footprints: number of 6 X n 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223287, there is no canonical definition to state claims against.
-/

/-! ## A223287.P10581313809649874910

`A223282(A166136(n+4))`
-/

namespace A223287.P10581313809649874910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A166136 (n + 4)).toNat

end

end A223287.P10581313809649874910

/-!
# A223288: Rolling icosahedron face footprints: number of 7Xn 0..19 arrays starting with 0 where 0..19 label faces of an icosahedron and every array movement to a horizontal, diagonal or antidiagonal neighbor moves across an icosahedral edge.

The programs for A223288, there is no canonical definition to state claims against.
-/

/-! ## A223288.P9051266295192621491

`A223282(A056119(n)+28)`
-/

namespace A223288.P9051266295192621491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223282 (A056119 n + 28).toNat

end

end A223288.P9051266295192621491

/-!
# A223289: 4-loop graph coloring a rectangular array: number of n X n 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223289, there is no canonical definition to state claims against.
-/

/-! ## A223289.P6548093638788679937

`A223297(∑[4*n]+1)`
-/

namespace A223289.P6548093638788679937
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223289.P6548093638788679937

/-!
# A223290: 4-loop graph coloring a rectangular array: number of n X 1 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223290, the canonical program `A223290.P10235978463499011789` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223290 has offset 1).

The definition of A223290 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 188 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223290.P5751385129886653115

`ogf((9+15x)/(1-x-8x^2))`
-/

namespace A223290.P5751385129886653115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, 15] [1, -1, -8] n

end

end A223290.P5751385129886653115

namespace A223290

/-- `ogf((9+15x)/(1-x-8x^2))` -/
def P5751385129886653115.Spec : Prop :=
  ∀ n, P5751385129886653115.a n = A223290 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5751385129886653115.correct : P5751385129886653115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223290, Nat.add_sub_cancel, A223290.P5751385129886653115.a, A223290.P10235978463499011789.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223290

/-! ## A223290.P10235978463499011789

`a(n-1)+8*a(n-2)` with `a(0)=9, a(1)=24`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223290

/-- `a(n-1)+8*a(n-2)` -/
def P10235978463499011789.Spec : Prop :=
  ∀ n, (P10235978463499011789.a n : ℤ) = A223290 (n + 1)

theorem P10235978463499011789.correct : P10235978463499011789.Spec := by
  intro n
  simp only [A223290, Nat.add_sub_cancel]

end A223290

/-! ## A223290.P9018825677911548066

`A133479(n+2)-A133479(n)`
-/

namespace A223290.P9018825677911548066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133479 (n + 2) - A133479 n

end

end A223290.P9018825677911548066

namespace A223290

/-- `A133479(n+2)-A133479(n)` -/
def P9018825677911548066.Spec : Prop :=
  ∀ n, P9018825677911548066.a n = A223290 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9018825677911548066.correct : P9018825677911548066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223290] [A223290.P9018825677911548066.a, A223290.P10235978463499011789.a] [A133479, A133479.P864712127990518728.a]

end A223290

/-! ## A223290.P1586730304500569129

`Δ[A133479(n+1)+A133479(n)]`
-/

namespace A223290.P1586730304500569129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133479 (n + 1) + A133479 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A223290.P1586730304500569129

namespace A223290

/-- `Δ[A133479(n+1)+A133479(n)]` -/
def P1586730304500569129.Spec : Prop :=
  ∀ n, P1586730304500569129.a n = A223290 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1586730304500569129.correct : P1586730304500569129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A223290] [A223290.P1586730304500569129.f1, A223290.P1586730304500569129.a, A223290.P10235978463499011789.a] [A133479, A133479.P864712127990518728.a]

end A223290

/-! ## A223290.P7366099816783735984

`A223297(∑[n]+1)`
-/

namespace A223290.P7366099816783735984
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A223290.P7366099816783735984

namespace A223290

/-- `A223297(∑[n]+1)` -/
def P7366099816783735984.Spec : Prop :=
  ∀ n, P7366099816783735984.a n = A223290 (n + 1)

end A223290

/-!
# A223291: 4-loop graph coloring a rectangular array: number of n X 2 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223291, the canonical program `A223291.P7155115258008896642` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223291 has offset 1).

The definition of A223291 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 108 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223291.P7416718743207551044

`ogf((24-48x)/(1-9x+6x^2))`
-/

namespace A223291.P7416718743207551044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [24, -48] [1, -9, 6] n

end

end A223291.P7416718743207551044

namespace A223291

/-- `ogf((24-48x)/(1-9x+6x^2))` -/
def P7416718743207551044.Spec : Prop :=
  ∀ n, P7416718743207551044.a n = A223291 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7416718743207551044.correct : P7416718743207551044.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223291, Nat.add_sub_cancel, A223291.P7416718743207551044.a, A223291.P7155115258008896642.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223291

/-! ## A223291.P7155115258008896642

`9*a(n-1)-6*a(n-2)` with `a(0)=24, a(1)=168`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223291

/-- `9*a(n-1)-6*a(n-2)` -/
def P7155115258008896642.Spec : Prop :=
  ∀ n, P7155115258008896642.a n = A223291 (n + 1)

theorem P7155115258008896642.correct : P7155115258008896642.Spec := by
  intro n
  simp only [A223291, Nat.add_sub_cancel]

end A223291

/-! ## A223291.P6930887248864924818

`A223297(∑[n+1]+2)`
-/

namespace A223291.P6930887248864924818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223291.P6930887248864924818

namespace A223291

/-- `A223297(∑[n+1]+2)` -/
def P6930887248864924818.Spec : Prop :=
  ∀ n, P6930887248864924818.a n = A223291 (n + 1)

end A223291

/-! ## A223291.P12991512225736524744

`record[root(A223297(n+2), A074909(n))]`
-/

namespace A223291.P12991512225736524744
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A223297 (n + 2) : ℝ) ^ (1 / (A074909 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223291.P12991512225736524744

namespace A223291

/-- `record[root(A223297(n+2), A074909(n))]` -/
def P12991512225736524744.Spec : Prop :=
  ∀ n, P12991512225736524744.a n = (A223291 (n + 1) : ℝ)

end A223291

/-! ## A223291.P831116741061257165

`record[gcd(A166065(n+1), A223297(n+3))]`
-/

namespace A223291.P831116741061257165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A166065 (n + 1)) (A223297 (n + 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223291.P831116741061257165

namespace A223291

/-- `record[gcd(A166065(n+1), A223297(n+3))]` -/
def P831116741061257165.Spec : Prop :=
  ∀ n, (P831116741061257165.a n : ℤ) = A223291 (n + 1)

end A223291

/-!
# A223292: 4-loop graph coloring a rectangular array: number of n X 3 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223292, there is no canonical definition to state claims against.
-/

/-! ## A223292.P7655844570334207731

`A223297(∑[n+2]+4)`
-/

namespace A223292.P7655844570334207731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A223292.P7655844570334207731

/-! ## A223292.P11812848961076388245

`record[A223297(A167614(∑{e}[n+1, #]+1))]`
-/

namespace A223292.P11812848961076388245
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A167614 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223292.P11812848961076388245

/-!
# A223293: 4-loop graph coloring a rectangular array: number of nX4 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223293, there is no canonical definition to state claims against.
-/

/-! ## A223293.P2659174266549054175

`A223297(A052905(n)+9)`
-/

namespace A223293.P2659174266549054175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A052905 n + 9).toNat

end

end A223293.P2659174266549054175

/-! ## A223293.P4862189471738536459

`A223297(A141214(n+1))`
-/

namespace A223293.P4862189471738536459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A141214 (n + 1)).toNat

end

end A223293.P4862189471738536459

/-!
# A223294: 4-loop graph coloring a rectangular array: number of nX5 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223294, there is no canonical definition to state claims against.
-/

/-! ## A223294.P7066390803521768322

`A223297(A374005(n+1))`
-/

namespace A223294.P7066390803521768322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A374005 (n + 1)).toNat

end

end A223294.P7066390803521768322

/-!
# A223295: 4-loop graph coloring a rectangular array: number of nX6 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223295, there is no canonical definition to state claims against.
-/

/-! ## A223295.P10585059916228208628

`A223297(A056115(n)+21)`
-/

namespace A223295.P10585059916228208628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A056115 n + 21).toNat

end

end A223295.P10585059916228208628

/-! ## A223295.P5977880200402906723

`A223297(A374007(n+1))`
-/

namespace A223295.P5977880200402906723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A374007 (n + 1)).toNat

end

end A223295.P5977880200402906723

/-!
# A223296: 4-loop graph coloring a rectangular array: number of n X 7 0..8 arrays where 0..8 label nodes of a graph with edges 0,1 1,2 2,0 0,3 3,4 4,0 0,5 5,6 6,0 0,7 7,8 8,0 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223296, there is no canonical definition to state claims against.
-/

/-! ## A223296.P16591970029834314238

`A223297(eq[7, A025581(n)]-2*n)`
-/

namespace A223296.P16591970029834314238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n - 2 * n)

end

end A223296.P16591970029834314238

/-! ## A223296.P9644913032975336900

`A223297(A052905(n+4)-1)`
-/

namespace A223296.P9644913032975336900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223297 (A052905 (n + 4) - 1).toNat

end

end A223296.P9644913032975336900

/-!
# A223298: 4X4X4 triangular graph coloring a rectangular array: number of n X n 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223298, there is no canonical definition to state claims against.
-/

/-! ## A223298.P12359864656840516015

`A223305((n+1)²+n²)`
-/

namespace A223298.P12359864656840516015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 ((n + 1) ^ 2 + n ^ 2)

end

end A223298.P12359864656840516015

/-!
# A223299: 4 X 4 X 4 triangular graph coloring a rectangular array: number of n X 2 0..9 arrays where 0..9 label nodes of a graph with edges 0,1 0,2 1,2 1,3 1,4 2,4 3,4 2,5 4,5 3,6 3,7 4,7 6,7 4,8 5,8 7,8 5,9 8,9 and every array movement to a horizontal or vertical neighbor moves along an edge of this graph.

The programs for A223299, the canonical program `A223299.P2803462563803056230` is in `Seq.B000.C036`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A223299 has offset 1).

The definition of A223299 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A223299.P17592756894213887596

`ogf((36-72x)/(1-11x+12x^2))`
-/

namespace A223299.P17592756894213887596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [36, -72] [1, -11, 12] n

end

end A223299.P17592756894213887596

namespace A223299

/-- `ogf((36-72x)/(1-11x+12x^2))` -/
def P17592756894213887596.Spec : Prop :=
  ∀ n, P17592756894213887596.a n = A223299 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P17592756894213887596.correct : P17592756894213887596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A223299, Nat.add_sub_cancel, A223299.P17592756894213887596.a, A223299.P2803462563803056230.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A223299

/-! ## A223299.P2803462563803056230

`11*a(n-1)-12*a(n-2)` with `a(0)=36, a(1)=324`

The canonical program, it is in `Seq.B000.C036`.
-/

namespace A223299

/-- `11*a(n-1)-12*a(n-2)` -/
def P2803462563803056230.Spec : Prop :=
  ∀ n, P2803462563803056230.a n = A223299 (n + 1)

theorem P2803462563803056230.correct : P2803462563803056230.Spec := by
  intro n
  simp only [A223299, Nat.add_sub_cancel]

end A223299

/-! ## A223299.P12320076412395129854

`A223305(∑[n+1]+2)`
-/

namespace A223299.P12320076412395129854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A223299.P12320076412395129854

namespace A223299

/-- `A223305(∑[n+1]+2)` -/
def P12320076412395129854.Spec : Prop :=
  ∀ n, P12320076412395129854.a n = A223299 (n + 1)

end A223299

/-! ## A223299.P6365546743361707677

`record[A223305(A152948(A002260(n+1)))]`
-/

namespace A223299.P6365546743361707677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A152948 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223299.P6365546743361707677

namespace A223299

/-- `record[A223305(A152948(A002260(n+1)))]` -/
def P6365546743361707677.Spec : Prop :=
  ∀ n, P6365546743361707677.a n = A223299 (n + 1)

end A223299

/-! ## A223299.P6794536305983655100

`record[A223305(A152948(A003963(n+1)))]`
-/

namespace A223299.P6794536305983655100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223305 (A152948 (A003963 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A223299.P6794536305983655100

namespace A223299

/-- `record[A223305(A152948(A003963(n+1)))]` -/
def P6794536305983655100.Spec : Prop :=
  ∀ n, P6794536305983655100.a n = A223299 (n + 1)

end A223299

