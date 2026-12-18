import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C003
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C010
import Seq.B000.C012
import Seq.B000.C019
import Seq.B000.C029
import Seq.B000.C035
import Seq.B001.C000
import Seq.B001.C001
import Seq.B002.C002
import Seq.B003.C001
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C008
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C016
import Seq.Opaque.C021
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A021100: Decimal expansion of 1/96.

The programs for A021100, the canonical program `A021100.P15508648509027999851` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021100 has offset 0).

The definition of A021100 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021100.anchor (n : ℕ) : A021100 n = ((10 ^ (n + 1) / 96 % 10 : ℕ) : ℤ)` in `Proof.A021.A021100`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021100.P7455477980488141884

`ogf((x-x^2+4x^3-3x^4+5x^5)/(1-x))`
-/

namespace A021100.P7455477980488141884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1, 4, -3, 5] [1, -1] n

end

end A021100.P7455477980488141884

namespace A021100

/-- `ogf((x-x^2+4x^3-3x^4+5x^5)/(1-x))` -/
def P7455477980488141884.Spec : Prop :=
  ∀ n, P7455477980488141884.a n = A021100 n

/-- Found by the tactic `generating_function`. -/
theorem P7455477980488141884.correct : P7455477980488141884.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021100, Nat.add_sub_cancel, A021100.P7455477980488141884.a, A021100.P15508648509027999851.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021100

/-! ## A021100.P15508648509027999851

`a(n-1)` with `a(0)=0, a(1)=1, a(2)=0, a(3)=4, a(4)=1, a(5)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021100

/-- `a(n-1)` -/
def P15508648509027999851.Spec : Prop :=
  ∀ n, (P15508648509027999851.a n : ℤ) = A021100 n

theorem P15508648509027999851.correct : P15508648509027999851.Spec := by
  intro n
  simp only [A021100]

end A021100

/-!
# A021103: Number of two-connected (or biconnected) planar graphs with n nodes.

The programs for A021103, there is no canonical definition to state claims against.
-/

/-! ## A021103.P7893276191923550803

`A239143(A224747(n)+n)`
-/

namespace A021103.P7893276191923550803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239143 (A224747 n + (n : ℤ)).toNat

end

end A021103.P7893276191923550803

/-! ## A021103.P10822069013764759598

`A066339(A353255(n)+A001006(n))`
-/

namespace A021103.P10822069013764759598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066339 (A353255 n + A001006 n).toNat

end

end A021103.P10822069013764759598

/-! ## A021103.P6171841069325995245

`A025428(A001764(n)-A053120(n))`
-/

namespace A021103.P6171841069325995245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025428 (A001764 n - A053120 n).toNat

end

end A021103.P6171841069325995245

/-! ## A021103.P4693417874875294424

`A105517(A274012(n+1)+A061602(n))`
-/

namespace A021103.P4693417874875294424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105517 (A274012 (n + 1) + A061602 n).toNat

end

end A021103.P4693417874875294424

/-!
# A021104: Expansion of g.f. 1/((1 - x)*(1 - 2*x)*(1 - 4*x)*(1 - 12*x)).

The programs for A021104, the canonical program `A021104.P2080204169722371946` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021104 has offset 0).

The definition of A021104 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+98x^2-176x^3+96x^4))` (program `A021104.P2080204169722371946`, by `A021104.P2080204169722371946.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021104.P2080204169722371946

`ogf(1/(1-19x+98x^2-176x^3+96x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021104

/-- `ogf(1/(1-19x+98x^2-176x^3+96x^4))` -/
def P2080204169722371946.Spec : Prop :=
  ∀ n, P2080204169722371946.a n = A021104 n

theorem P2080204169722371946.correct : P2080204169722371946.Spec := by
  intro n
  simp only [A021104]

end A021104

/-! ## A021104.P5850333676954210834

`∑[2^n*∑[2^n*∑[3^n]]]`
-/

namespace A021104.P5850333676954210834
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021104.P5850333676954210834

namespace A021104

/-- `∑[2^n*∑[2^n*∑[3^n]]]` -/
def P5850333676954210834.Spec : Prop :=
  ∀ n, (P5850333676954210834.a n : ℤ) = A021104 n

/-- Found by the tactic `generating_function`. -/
theorem P5850333676954210834.correct : P5850333676954210834.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021104, Nat.add_sub_cancel, A021104.P5850333676954210834.f3, A021104.P5850333676954210834.f2, A021104.P5850333676954210834.f1, A021104.P5850333676954210834.a, A021104.P2080204169722371946.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021104

/-! ## A021104.P11079675663607799619

`A016227(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021104.P11079675663607799619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016227 n + 2 * a (n - 1)

end

end A021104.P11079675663607799619

namespace A021104

/-- `A016227(n)+2*a(n-1)` -/
def P11079675663607799619.Spec : Prop :=
  ∀ n, P11079675663607799619.a n = A021104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11079675663607799619.correct : P11079675663607799619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021104] [A021104.P11079675663607799619.a, A021104.P2080204169722371946.a] [A016227, A016227.P677849717498520082.a]

end A021104

/-! ## A021104.P2775222930313266172

`A016207(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A021104.P2775222930313266172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016207 n + 4 * a (n - 1)

end

end A021104.P2775222930313266172

namespace A021104

/-- `A016207(n)+4*a(n-1)` -/
def P2775222930313266172.Spec : Prop :=
  ∀ n, P2775222930313266172.a n = A021104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2775222930313266172.correct : P2775222930313266172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021104] [A021104.P2775222930313266172.a, A021104.P2080204169722371946.a] [A016207, A016207.P7933709714898111587.a]

end A021104

/-! ## A021104.P4091502150515113215

`A171477(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A021104.P4091502150515113215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A171477 n + 12 * a (n - 1)

end

end A021104.P4091502150515113215

namespace A021104

/-- `A171477(n)+12*a(n-1)` -/
def P4091502150515113215.Spec : Prop :=
  ∀ n, P4091502150515113215.a n = A021104 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4091502150515113215.correct : P4091502150515113215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021104] [A021104.P4091502150515113215.a, A021104.P2080204169722371946.a] [A171477, A171477.P14400577644854713326.a]

end A021104

/-! ## A021104.P1908592216844722373

`A006095(n+2)+12*a(n-1)` with `a(0)=1`
-/

namespace A021104.P1908592216844722373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006095 (n + 2) + 12 * a (n - 1)

end

end A021104.P1908592216844722373

namespace A021104

/-- `A006095(n+2)+12*a(n-1)` -/
def P1908592216844722373.Spec : Prop :=
  ∀ n, P1908592216844722373.a n = A021104 n

end A021104

/-!
# A021105: Decimal expansion of 1/101.

The programs for A021105, the canonical program `A021105.P7927055981486351382` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021105 has offset 0).

The definition of A021105 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021105.anchor (n : ℕ) : A021105 n = ((10 ^ (n + 1) / 101 % 10 : ℕ) : ℤ)` in `Proof.A021.A021105`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021105.P7927055981486351382

`a(n-1)-a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021105

/-- `a(n-1)-a(n-2)+a(n-3)` -/
def P7927055981486351382.Spec : Prop :=
  ∀ n, P7927055981486351382.a n = A021105 n

theorem P7927055981486351382.correct : P7927055981486351382.Spec := by
  intro n
  simp only [A021105]

end A021105

/-!
# A021108: Decimal expansion of 1/104.

The programs for A021108, the canonical program `A021108.P10794516118075837223` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021108 has offset 0).

The definition of A021108 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021108.anchor (n : ℕ) : A021108 n = ((10 ^ (n + 1) / 104 % 10 : ℕ) : ℤ)` in `Proof.A021.A021108`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021108.P10794516118075837223

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=9, a(3)=6, a(4)=1, a(5)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021108

/-- `9-a(n-3)` -/
def P10794516118075837223.Spec : Prop :=
  ∀ n, P10794516118075837223.a n = A021108 n

theorem P10794516118075837223.correct : P10794516118075837223.Spec := by
  intro n
  simp only [A021108]

end A021108

/-!
# A021109: Decimal expansion of 1/105.

The programs for A021109, there is no canonical definition to state claims against.
-/

/-! ## A021109.P8566444606040516121

`A021172(A154854(C(2, n)!)+n)`
-/

namespace A021109.P8566444606040516121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021172 (A154854 (Nat.factorial (Nat.choose 2 n)) + (n : ℤ)).toNat

end

end A021109.P8566444606040516121

/-!
# A021112: Decimal expansion of 1/108.

The programs for A021112, the canonical program `A021112.P582862242207834524` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021112 has offset 0).

The definition of A021112 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021112.anchor (n : ℕ) : A021112 n = ((10 ^ (n + 1) / 108 % 10 : ℕ) : ℤ)` in `Proof.A021.A021112`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021112.P582862242207834524

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=9, a(3)=2, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021112

/-- `a(n-3)` -/
def P582862242207834524.Spec : Prop :=
  ∀ n, (P582862242207834524.a n : ℤ) = A021112 n

theorem P582862242207834524.correct : P582862242207834524.Spec := by
  intro n
  simp only [A021112]

end A021112

/-!
# A021114: Expansion of 1/((1-x)*(1-2x)*(1-5x)*(1-6x)).

The programs for A021114, the canonical program `A021114.P3316533125534690387` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021114 has offset 0).

The definition of A021114 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+65x^2-112x^3+60x^4))` (program `A021114.P3316533125534690387`, by `A021114.P3316533125534690387.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021114.P3316533125534690387

`ogf(1/(1-14x+65x^2-112x^3+60x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021114

/-- `ogf(1/(1-14x+65x^2-112x^3+60x^4))` -/
def P3316533125534690387.Spec : Prop :=
  ∀ n, P3316533125534690387.a n = A021114 n

theorem P3316533125534690387.correct : P3316533125534690387.Spec := by
  intro n
  simp only [A021114]

end A021114

/-! ## A021114.P5974715316266371263

`(3*6^(n+3)-5^(n+4)+5*2^(n+3)-3)/60`
-/

namespace A021114.P5974715316266371263
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 6 ^ (n + 3) : ℤ) - (5 ^ (n + 4) : ℤ) + (5 * 2 ^ (n + 3) : ℤ) - 3 : ℚ) / 60

end

end A021114.P5974715316266371263

namespace A021114

/-- `(3*6^(n+3)-5^(n+4)+5*2^(n+3)-3)/60` -/
def P5974715316266371263.Spec : Prop :=
  ∀ n, P5974715316266371263.a n = (A021114 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5974715316266371263.correct : P5974715316266371263.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021114, Nat.add_sub_cancel, A021114.P5974715316266371263.a, A021114.P3316533125534690387.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021114

/-! ## A021114.P16796545305230289003

`∑[A016295(n)]`
-/

namespace A021114.P16796545305230289003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016295 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021114.P16796545305230289003

namespace A021114

/-- `∑[A016295(n)]` -/
def P16796545305230289003.Spec : Prop :=
  ∀ n, P16796545305230289003.a n = A021114 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16796545305230289003.correct : P16796545305230289003.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021114, Nat.add_sub_cancel, A021114.P16796545305230289003.f1, A021114.P16796545305230289003.a, A021114.P3316533125534690387.a, A016295, A016295.P3620322207642147741.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 65, -112, 60] [1] [1, -14, 65, -112, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 52, -60] [1] [1, -13, 52, -60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021114

/-! ## A021114.P277963369305512957

`A016198(n)+6*a(n-1)` with `a(0)=1`
-/

namespace A021114.P277963369305512957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016198 n + 6 * a (n - 1)

end

end A021114.P277963369305512957

namespace A021114

/-- `A016198(n)+6*a(n-1)` -/
def P277963369305512957.Spec : Prop :=
  ∀ n, P277963369305512957.a n = A021114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P277963369305512957.correct : P277963369305512957.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021114] [A021114.P277963369305512957.a, A021114.P3316533125534690387.a] [A016198, A016198.P4926417984542034305.a]

end A021114

/-! ## A021114.P5552284515713355299

`a(n-1)+A016228(n)+a(n-1)` with `a(0)=1`
-/

namespace A021114.P5552284515713355299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016228 n + a (n - 1))

end

end A021114.P5552284515713355299

namespace A021114

/-- `a(n-1)+A016228(n)+a(n-1)` -/
def P5552284515713355299.Spec : Prop :=
  ∀ n, P5552284515713355299.a n = A021114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5552284515713355299.correct : P5552284515713355299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021114] [A021114.P5552284515713355299.a, A021114.P3316533125534690387.a] [A016228, A016228.P16867048909392698774.a]

end A021114

/-! ## A021114.P6038412095796177298

`2*A021076(n)-A021074(n)`
-/

namespace A021114.P6038412095796177298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021076 n - A021074 n

end

end A021114.P6038412095796177298

namespace A021114

/-- `2*A021076(n)-A021074(n)` -/
def P6038412095796177298.Spec : Prop :=
  ∀ n, P6038412095796177298.a n = A021114 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6038412095796177298.correct : P6038412095796177298.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021114, Nat.add_sub_cancel, A021114.P6038412095796177298.a, A021114.P3316533125534690387.a, A021074, A021074.P7040385720536305455.a, A021076, A021076.P3940765071836404375.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 65, -112, 60] [1, -12, 49, -78, 40] [1, -26, 282, -1656, 5721, -11838, 14276, -9160, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 56, -92, 48] [1, -13, 57, -95, 50] [1, -26, 282, -1656, 5721, -11838, 14276, -9160, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 49, -78, 40] [1, -14, 65, -112, 60] [1, -26, 282, -1656, 5721, -11838, 14276, -9160, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021114

/-! ## A021114.P8225699920697713001

`A016200(n+1)-A016198(n+1)`
-/

namespace A021114.P8225699920697713001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016200 (n + 1) - A016198 (n + 1)

end

end A021114.P8225699920697713001

namespace A021114

/-- `A016200(n+1)-A016198(n+1)` -/
def P8225699920697713001.Spec : Prop :=
  ∀ n, P8225699920697713001.a n = A021114 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8225699920697713001.correct : P8225699920697713001.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021114, Nat.add_sub_cancel, A021114.P8225699920697713001.a, A021114.P3316533125534690387.a, A016198, A016198.P4926417984542034305.a, A016200, A016200.P6171531235258922616.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 65, -112, 60] [1] [1, -14, 65, -112, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 20, -12] [1, -5] [1, -14, 65, -112, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -8, 17, -10] [1, -6] [1, -14, 65, -112, 60] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021114

/-! ## A021114.P13708660893778556453

`2*A021124(n)-A021174(n)`
-/

namespace A021114.P13708660893778556453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021124 n - A021174 n

end

end A021114.P13708660893778556453

namespace A021114

/-- `2*A021124(n)-A021174(n)` -/
def P13708660893778556453.Spec : Prop :=
  ∀ n, P13708660893778556453.a n = A021114 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13708660893778556453.correct : P13708660893778556453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021114, Nat.add_sub_cancel, A021114.P13708660893778556453.a, A021114.P3316533125534690387.a, A021124, A021124.P13976478902979080514.a, A021174, A021174.P6931284834891717298.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 65, -112, 60] [1, -15, 73, -129, 70] [1, -29, 348, -2238, 8361, -18441, 23378, -15580, 4200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -13, 57, -95, 50] [1, -29, 348, -2238, 8361, -18441, 23378, -15580, 4200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -14, 65, -112, 60] [1, -29, 348, -2238, 8361, -18441, 23378, -15580, 4200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021114

/-! ## A021114.P1594726490251746802

`A021174(n)+A021224(n)-A022111(n)`
-/

namespace A021114.P1594726490251746802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021174 n + (A021224 n - A022111 n)

end

end A021114.P1594726490251746802

namespace A021114

/-- `A021174(n)+A021224(n)-A022111(n)` -/
def P1594726490251746802.Spec : Prop :=
  ∀ n, P1594726490251746802.a n = A021114 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1594726490251746802.correct : P1594726490251746802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021114, Nat.add_sub_cancel, A021114.P1594726490251746802.a, A021114.P3316533125534690387.a, A021174, A021174.P6931284834891717298.a, A021224, A021224.P759418163543006549.a, A022111, A022111.P12627249272922212342.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -14, 65, -112, 60] [1, -34, 474, -3492, 14649, -35394, 48044, -33656, 9408] [1, -48, 1015, -12450, 98215, -522588, 1915289, -4857090, 8446520, -9823920, 7263632, -3073056, 564480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -20, 137, -358, 240] [1, -28, 318, -1896, 6465, -12972, 15056, -9296, 2352] [1, -48, 1015, -12450, 98215, -522588, 1915289, -4857090, 8446520, -9823920, 7263632, -3073056, 564480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -18, 103, -198, 112] [1, -30, 372, -2466, 9459, -21312, 27464, -18528, 5040] [1, -48, 1015, -12450, 98215, -522588, 1915289, -4857090, 8446520, -9823920, 7263632, -3073056, 564480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1] [1, -16, 83, -152, 84] [1, -32, 420, -2922, 11655, -27054, 35636, -24424, 6720] [1, -48, 1015, -12450, 98215, -522588, 1915289, -4857090, 8446520, -9823920, 7263632, -3073056, 564480] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega, show m + 12 - 12 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021114

/-! ## A021114.P7605949136823016034

`∑[A019747(n)/A000079(n)]`
-/

namespace A021114.P7605949136823016034
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019747 n : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021114.P7605949136823016034

namespace A021114

/-- `∑[A019747(n)/A000079(n)]` -/
def P7605949136823016034.Spec : Prop :=
  ∀ n, P7605949136823016034.a n = (A021114 n : ℚ)

end A021114

/-!
# A021115: Decimal expansion of 1/111.

The programs for A021115, the canonical program `A021115.P15263700971865995502` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021115 has offset 0).

The definition of A021115 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021115.anchor (n : ℕ) : A021115 n = ((10 ^ (n + 1) / 111 % 10 : ℕ) : ℤ)` in `Proof.A021.A021115`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021115.P15263700971865995502

`ogf(9x^2/(1-x^3))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021115

/-- `ogf(9x^2/(1-x^3))` -/
def P15263700971865995502.Spec : Prop :=
  ∀ n, P15263700971865995502.a n = A021115 n

theorem P15263700971865995502.correct : P15263700971865995502.Spec := by
  intro n
  simp only [A021115]

end A021115

/-!
# A021116: Decimal expansion of 1/112.

The programs for A021116, the canonical program `A021116.P13328393724985619072` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021116 has offset 0).

The definition of A021116 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021116.anchor (n : ℕ) : A021116 n = ((10 ^ (n + 1) / 112 % 10 : ℕ) : ℤ)` in `Proof.A021.A021116`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021116.P13328393724985619072

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=8, a(3)=9, a(4)=2, a(5)=8, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021116

/-- `9-a(n-3)` -/
def P13328393724985619072.Spec : Prop :=
  ∀ n, P13328393724985619072.a n = A021116 n

theorem P13328393724985619072.correct : P13328393724985619072.Spec := by
  intro n
  simp only [A021116]

end A021116

/-!
# A021117: Decimal expansion of 1/113.

The programs for A021117, there is no canonical definition to state claims against.
-/

/-! ## A021117.P5131799180181636537

`A068079(n+17)`
-/

namespace A021117.P5131799180181636537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068079 (n + 17 + 1)

end

end A021117.P5131799180181636537

/-!
# A021119: Decimal expansion of 1/115.

The programs for A021119, the canonical program `A021119.P6737584527098804853` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021119 has offset 0).

The definition of A021119 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021119.anchor (n : ℕ) : A021119 n = ((10 ^ (n + 1) / 115 % 10 : ℕ) : ℤ)` in `Proof.A021.A021119`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021119.P6737584527098804853

`ogf((8x^2-2x^3+3x^4-4x^5+x^6-x^7-3x^8-x^9+6x^10-4x^11+6x^12)/(1-x+x^11-x^12))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021119

/-- `ogf((8x^2-2x^3+3x^4-4x^5+x^6-x^7-3x^8-x^9+6x^10-4x^11+6x^12)/(1-x+x^11-x^12))` -/
def P6737584527098804853.Spec : Prop :=
  ∀ n, P6737584527098804853.a n = A021119 n

theorem P6737584527098804853.correct : P6737584527098804853.Spec := by
  intro n
  simp only [A021119]

end A021119

/-!
# A021121: Decimal expansion of 1/117.

The programs for A021121, the canonical program `A021121.P4719174221967181459` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021121 has offset 0).

The definition of A021121 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021121.anchor (n : ℕ) : A021121 n = ((10 ^ (n + 1) / 117 % 10 : ℕ) : ℤ)` in `Proof.A021.A021121`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021121.P9276438016200927185

`ogf((8x^2-3x^3+7x^4)/(1-x+x^2-x^3+x^4-x^5))`
-/

namespace A021121.P9276438016200927185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8, -3, 7] [1, -1, 1, -1, 1, -1] n

end

end A021121.P9276438016200927185

namespace A021121

/-- `ogf((8x^2-3x^3+7x^4)/(1-x+x^2-x^3+x^4-x^5))` -/
def P9276438016200927185.Spec : Prop :=
  ∀ n, P9276438016200927185.a n = A021121 n

/-- Found by the tactic `generating_function`. -/
theorem P9276438016200927185.correct : P9276438016200927185.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021121, Nat.add_sub_cancel, A021121.P9276438016200927185.a, A021121.P4719174221967181459.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021121

/-! ## A021121.P4719174221967181459

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=8, a(3)=5, a(4)=4, a(5)=7`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021121

/-- `a(n-6)` -/
def P4719174221967181459.Spec : Prop :=
  ∀ n, (P4719174221967181459.a n : ℤ) = A021121 n

theorem P4719174221967181459.correct : P4719174221967181459.Spec := by
  intro n
  simp only [A021121]

end A021121

/-!
# A021123: Decimal expansion of 1/119.

The programs for A021123, there is no canonical definition to state claims against.
-/

/-! ## A021123.P5410738726812626559

`A021480(n+4)`
-/

namespace A021123.P5410738726812626559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021480 (n + 4)

end

end A021123.P5410738726812626559

/-!
# A021124: Expansion of 1/((1-x)*(1-2*x)*(1-5*x)*(1-7*x)).

The programs for A021124, the canonical program `A021124.P13976478902979080514` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021124 has offset 0).

The definition of A021124 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+73x^2-129x^3+70x^4))` (program `A021124.P13976478902979080514`, by `A021124.P13976478902979080514.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021124.P13976478902979080514

`ogf(1/(1-15x+73x^2-129x^3+70x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021124

/-- `ogf(1/(1-15x+73x^2-129x^3+70x^4))` -/
def P13976478902979080514.Spec : Prop :=
  ∀ n, P13976478902979080514.a n = A021124 n

theorem P13976478902979080514.correct : P13976478902979080514.Spec := by
  intro n
  simp only [A021124]

end A021124

/-! ## A021124.P506079275577940139

`(2*7^(n+3)-5^(n+4)+2^(n+6)-5)/120`
-/

namespace A021124.P506079275577940139
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 7 ^ (n + 3) : ℤ) - (5 ^ (n + 4) : ℤ) + (2 ^ (n + 6) : ℤ) - 5 : ℚ) / 120

end

end A021124.P506079275577940139

namespace A021124

/-- `(2*7^(n+3)-5^(n+4)+2^(n+6)-5)/120` -/
def P506079275577940139.Spec : Prop :=
  ∀ n, P506079275577940139.a n = (A021124 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P506079275577940139.correct : P506079275577940139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021124, Nat.add_sub_cancel, A021124.P506079275577940139.a, A021124.P13976478902979080514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021124

/-! ## A021124.P14461693975811860556

`∑[A016296(n)]`
-/

namespace A021124.P14461693975811860556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016296 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021124.P14461693975811860556

namespace A021124

/-- `∑[A016296(n)]` -/
def P14461693975811860556.Spec : Prop :=
  ∀ n, P14461693975811860556.a n = A021124 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14461693975811860556.correct : P14461693975811860556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021124, Nat.add_sub_cancel, A021124.P14461693975811860556.f1, A021124.P14461693975811860556.a, A021124.P13976478902979080514.a, A016296, A016296.P14472339762622013823.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 73, -129, 70] [1] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 59, -70] [1] [1, -14, 59, -70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021124

/-! ## A021124.P12348838681926660297

`A016230(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021124.P12348838681926660297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016230 n + 2 * a (n - 1)

end

end A021124.P12348838681926660297

namespace A021124

/-- `A016230(n)+2*a(n-1)` -/
def P12348838681926660297.Spec : Prop :=
  ∀ n, P12348838681926660297.a n = A021124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12348838681926660297.correct : P12348838681926660297.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021124] [A021124.P12348838681926660297.a, A021124.P13976478902979080514.a] [A016230, A016230.P10172196558896794715.a]

end A021124

/-! ## A021124.P1498549311044756215

`A016198(n)+7*a(n-1)` with `a(0)=1`
-/

namespace A021124.P1498549311044756215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016198 n + 7 * a (n - 1)

end

end A021124.P1498549311044756215

namespace A021124

/-- `A016198(n)+7*a(n-1)` -/
def P1498549311044756215.Spec : Prop :=
  ∀ n, P1498549311044756215.a n = A021124 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1498549311044756215.correct : P1498549311044756215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021124] [A021124.P1498549311044756215.a, A021124.P13976478902979080514.a] [A016198, A016198.P4926417984542034305.a]

end A021124

/-! ## A021124.P5433417497618125933

`2*A016296(n)-A016230(n)`
-/

namespace A021124.P5433417497618125933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016296 n - A016230 n

end

end A021124.P5433417497618125933

namespace A021124

/-- `2*A016296(n)-A016230(n)` -/
def P5433417497618125933.Spec : Prop :=
  ∀ n, P5433417497618125933.a n = A021124 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5433417497618125933.correct : P5433417497618125933.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021124, Nat.add_sub_cancel, A021124.P5433417497618125933.a, A021124.P13976478902979080514.a, A016230, A016230.P10172196558896794715.a, A016296, A016296.P14472339762622013823.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 73, -129, 70] [1] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 59, -70] [1, -1] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 47, -35] [1, -2] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021124

/-! ## A021124.P3651668957597676577

`2*A021034(n)-A021024(n)`
-/

namespace A021124.P3651668957597676577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021034 n - A021024 n

end

end A021124.P3651668957597676577

namespace A021124

/-- `2*A021034(n)-A021024(n)` -/
def P3651668957597676577.Spec : Prop :=
  ∀ n, P3651668957597676577.a n = A021124 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3651668957597676577.correct : P3651668957597676577.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021124, Nat.add_sub_cancel, A021124.P3651668957597676577.a, A021124.P13976478902979080514.a, A021024, A021024.P4854971225598141455.a, A021034, A021034.P13080570341910062862.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -11, 41, -61, 30] [1, -26, 279, -1608, 5427, -10962, 12929, -8140, 2100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -13, 53, -83, 42] [1, -13, 57, -95, 50] [1, -26, 279, -1608, 5427, -10962, 12929, -8140, 2100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -11, 41, -61, 30] [1, -15, 73, -129, 70] [1, -26, 279, -1608, 5427, -10962, 12929, -8140, 2100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021124

/-! ## A021124.P1874156031867248695

`A016296(n+1)-A016230(n+1)`
-/

namespace A021124.P1874156031867248695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016296 (n + 1) - A016230 (n + 1)

end

end A021124.P1874156031867248695

namespace A021124

/-- `A016296(n+1)-A016230(n+1)` -/
def P1874156031867248695.Spec : Prop :=
  ∀ n, P1874156031867248695.a n = A021124 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1874156031867248695.correct : P1874156031867248695.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021124, Nat.add_sub_cancel, A021124.P1874156031867248695.a, A021124.P13976478902979080514.a, A016230, A016230.P10172196558896794715.a, A016296, A016296.P14472339762622013823.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 73, -129, 70] [1] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 59, -70] [1, -1] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -13, 47, -35] [1, -2] [1, -15, 73, -129, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021124

/-! ## A021124.P17209960048505857940

`2*A021134(n)-A021229(n)`
-/

namespace A021124.P17209960048505857940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021134 n - A021229 n

end

end A021124.P17209960048505857940

namespace A021124

/-- `2*A021134(n)-A021229(n)` -/
def P17209960048505857940.Spec : Prop :=
  ∀ n, P17209960048505857940.a n = A021124 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17209960048505857940.correct : P17209960048505857940.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021124, Nat.add_sub_cancel, A021124.P17209960048505857940.a, A021124.P13976478902979080514.a, A021134, A021134.P8585705278944954605.a, A021229, A021229.P11328576648863332156.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -17, 89, -163, 90] [1, -32, 417, -2868, 11295, -25920, 33827, -23020, 6300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 113, -221, 126] [1, -13, 57, -95, 50] [1, -32, 417, -2868, 11295, -25920, 33827, -23020, 6300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 89, -163, 90] [1, -15, 73, -129, 70] [1, -32, 417, -2868, 11295, -25920, 33827, -23020, 6300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021124

/-!
# A021127: Decimal expansion of 1/123.

The programs for A021127, the canonical program `A021127.P11865276718559429158` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021127 has offset 0).

The definition of A021127 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021127.anchor (n : ℕ) : A021127 n = ((10 ^ (n + 1) / 123 % 10 : ℕ) : ℤ)` in `Proof.A021.A021127`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021127.P11865276718559429158

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=8, a(3)=1, a(4)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021127

/-- `a(n-5)` -/
def P11865276718559429158.Spec : Prop :=
  ∀ n, (P11865276718559429158.a n : ℤ) = A021127 n

theorem P11865276718559429158.correct : P11865276718559429158.Spec := by
  intro n
  simp only [A021127]

end A021127

/-!
# A021128: Decimal expansion of 1/124.

The programs for A021128, there is no canonical definition to state claims against.
-/

/-! ## A021128.P15366607721142483257

`A021996(n+3)`
-/

namespace A021128.P15366607721142483257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021996 (n + 3)

end

end A021128.P15366607721142483257

/-!
# A021129: Expansion of 1/((1-x)*(1-2*x)*(1-5*x)*(1-8*x)).

The programs for A021129, the canonical program `A021129.P11801104752661509616` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021129 has offset 0).

The definition of A021129 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+81x^2-146x^3+80x^4))` (program `A021129.P11801104752661509616`, by `A021129.P11801104752661509616.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021129.P11801104752661509616

`ogf(1/(1-16x+81x^2-146x^3+80x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021129

/-- `ogf(1/(1-16x+81x^2-146x^3+80x^4))` -/
def P11801104752661509616.Spec : Prop :=
  ∀ n, P11801104752661509616.a n = A021129 n

theorem P11801104752661509616.correct : P11801104752661509616.Spec := by
  intro n
  simp only [A021129]

end A021129

/-! ## A021129.P7121800306219978886

`(2*8^(n+3)-7*5^(n+3)+14*2^(n+3)-9)/252`
-/

namespace A021129.P7121800306219978886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 8 ^ (n + 3) : ℤ) - (7 * 5 ^ (n + 3) : ℤ) + (14 * 2 ^ (n + 3) : ℤ) - 9 : ℚ) / 252

end

end A021129.P7121800306219978886

namespace A021129

/-- `(2*8^(n+3)-7*5^(n+3)+14*2^(n+3)-9)/252` -/
def P7121800306219978886.Spec : Prop :=
  ∀ n, P7121800306219978886.a n = (A021129 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7121800306219978886.correct : P7121800306219978886.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021129, Nat.add_sub_cancel, A021129.P7121800306219978886.a, A021129.P11801104752661509616.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021129

/-! ## A021129.P9757427713543089923

`∑[A016297(n)]`
-/

namespace A021129.P9757427713543089923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016297 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021129.P9757427713543089923

namespace A021129

/-- `∑[A016297(n)]` -/
def P9757427713543089923.Spec : Prop :=
  ∀ n, P9757427713543089923.a n = A021129 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9757427713543089923.correct : P9757427713543089923.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021129, Nat.add_sub_cancel, A021129.P9757427713543089923.f1, A021129.P9757427713543089923.a, A021129.P11801104752661509616.a, A016297, A016297.P4364611020213193519.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 81, -146, 80] [1] [1, -16, 81, -146, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 66, -80] [1] [1, -15, 66, -80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021129

/-! ## A021129.P12131488312716940782

`A016233(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021129.P12131488312716940782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016233 n + 2 * a (n - 1)

end

end A021129.P12131488312716940782

namespace A021129

/-- `A016233(n)+2*a(n-1)` -/
def P12131488312716940782.Spec : Prop :=
  ∀ n, P12131488312716940782.a n = A021129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12131488312716940782.correct : P12131488312716940782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021129] [A021129.P12131488312716940782.a, A021129.P11801104752661509616.a] [A016233, A016233.P6788730600720823943.a]

end A021129

/-! ## A021129.P2260167390092711149

`A016203(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021129.P2260167390092711149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016203 n + 5 * a (n - 1)

end

end A021129.P2260167390092711149

namespace A021129

/-- `A016203(n)+5*a(n-1)` -/
def P2260167390092711149.Spec : Prop :=
  ∀ n, P2260167390092711149.a n = A021129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2260167390092711149.correct : P2260167390092711149.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021129] [A021129.P2260167390092711149.a, A021129.P11801104752661509616.a] [A016203, A016203.P7126407393667645327.a]

end A021129

/-! ## A021129.P3046235048221397208

`A016198(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A021129.P3046235048221397208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016198 n + 8 * a (n - 1)

end

end A021129.P3046235048221397208

namespace A021129

/-- `A016198(n)+8*a(n-1)` -/
def P3046235048221397208.Spec : Prop :=
  ∀ n, P3046235048221397208.a n = A021129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3046235048221397208.correct : P3046235048221397208.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021129] [A021129.P3046235048221397208.a, A021129.P11801104752661509616.a] [A016198, A016198.P4926417984542034305.a]

end A021129

/-! ## A021129.P2853440714911236415

`2*A021154(n)-A021274(n)`
-/

namespace A021129.P2853440714911236415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021154 n - A021274 n

end

end A021129.P2853440714911236415

namespace A021129

/-- `2*A021154(n)-A021274(n)` -/
def P2853440714911236415.Spec : Prop :=
  ∀ n, P2853440714911236415.a n = A021129 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2853440714911236415.correct : P2853440714911236415.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021129, Nat.add_sub_cancel, A021129.P2853440714911236415.a, A021129.P11801104752661509616.a, A021154, A021154.P15016140758553112027.a, A021274, A021274.P5183250278270804037.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 81, -146, 80] [1, -19, 105, -197, 110] [1, -35, 490, -3562, 14621, -34567, 46072, -31820, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 147, -302, 176] [1, -13, 57, -95, 50] [1, -35, 490, -3562, 14621, -34567, 46072, -31820, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -16, 81, -146, 80] [1, -35, 490, -3562, 14621, -34567, 46072, -31820, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021129

/-! ## A021129.P13704968702185864321

`∑[2*A016301(n)-A016318(n)]`
-/

namespace A021129.P13704968702185864321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016301 n - A016318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021129.P13704968702185864321

namespace A021129

/-- `∑[2*A016301(n)-A016318(n)]` -/
def P13704968702185864321.Spec : Prop :=
  ∀ n, P13704968702185864321.a n = A021129 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13704968702185864321.correct : P13704968702185864321.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021129, Nat.add_sub_cancel, A021129.P13704968702185864321.f1, A021129.P13704968702185864321.a, A021129.P11801104752661509616.a, A016301, A016301.P8959792118844571756.a, A016318, A016318.P5603485510193658821.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -16, 81, -146, 80] [1, -18, 87, -110] [1, -34, 456, -3106, 11515, -23052, 23020, -8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 126, -176] [1, -12, 45, -50] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 87, -110] [1, -15, 66, -80] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021129

/-! ## A021129.P16362342848518904607

`2*A021154(n)-∑[A016318(n)]`
-/

namespace A021129.P16362342848518904607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016318 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021154 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021129.P16362342848518904607

namespace A021129

/-- `2*A021154(n)-∑[A016318(n)]` -/
def P16362342848518904607.Spec : Prop :=
  ∀ n, P16362342848518904607.a n = A021129 n

end A021129

/-! ## A021129.P3474581807946455921

`∑[2*A016301(n)]-A021274(n)`
-/

namespace A021129.P3474581807946455921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016301 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A021274 n

end

end A021129.P3474581807946455921

namespace A021129

/-- `∑[2*A016301(n)]-A021274(n)` -/
def P3474581807946455921.Spec : Prop :=
  ∀ n, P3474581807946455921.a n = A021129 n

end A021129

/-!
# A021130: Decimal expansion of 1/126.

The programs for A021130, the canonical program `A021130.P6240863585808759865` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021130 has offset 0).

The definition of A021130 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021130.anchor (n : ℕ) : A021130 n = ((10 ^ (n + 1) / 126 % 10 : ℕ) : ℤ)` in `Proof.A021.A021130`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021130.P6240863585808759865

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=7, a(3)=9, a(4)=3, a(5)=6, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021130

/-- `a(n-6)` -/
def P6240863585808759865.Spec : Prop :=
  ∀ n, (P6240863585808759865.a n : ℤ) = A021130 n

theorem P6240863585808759865.correct : P6240863585808759865.Spec := by
  intro n
  simp only [A021130]

end A021130

/-!
# A021132: Decimal expansion of 1/128.

The programs for A021132, the canonical program `A021132.P12200072428819835598` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021132 has offset 0).

The definition of A021132 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021132.anchor (n : ℕ) : A021132 n = ((10 ^ (n + 1) / 128 % 10 : ℕ) : ℤ)` in `Proof.A021.A021132`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021132.P12200072428819835598

`a(n-1)` with `a(0)=0, a(1)=0, a(2)=7, a(3)=8, a(4)=1, a(5)=2, a(6)=5, a(7)=0`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021132

/-- `a(n-1)` -/
def P12200072428819835598.Spec : Prop :=
  ∀ n, (P12200072428819835598.a n : ℤ) = A021132 n

theorem P12200072428819835598.correct : P12200072428819835598.Spec := by
  intro n
  simp only [A021132]

end A021132

/-!
# A021134: Expansion of 1/((1-x)*(1-2*x)*(1-5*x)*(1-9*x)).

The programs for A021134, the canonical program `A021134.P8585705278944954605` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021134 has offset 0).

The definition of A021134 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+89x^2-163x^3+90x^4))` (program `A021134.P8585705278944954605`, by `A021134.P8585705278944954605.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021134.P8585705278944954605

`ogf(1/(1-17x+89x^2-163x^3+90x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021134

/-- `ogf(1/(1-17x+89x^2-163x^3+90x^4))` -/
def P8585705278944954605.Spec : Prop :=
  ∀ n, P8585705278944954605.a n = A021134 n

theorem P8585705278944954605.correct : P8585705278944954605.Spec := by
  intro n
  simp only [A021134]

end A021134

/-! ## A021134.P7229365067704280566

`(3*9^(n+3)-14*5^(n+3)+32*2^(n+3)-21)/672`
-/

namespace A021134.P7229365067704280566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * 9 ^ (n + 3) : ℤ) - (14 * 5 ^ (n + 3) : ℤ) + (32 * 2 ^ (n + 3) : ℤ) - 21 : ℚ) / 672

end

end A021134.P7229365067704280566

namespace A021134

/-- `(3*9^(n+3)-14*5^(n+3)+32*2^(n+3)-21)/672` -/
def P7229365067704280566.Spec : Prop :=
  ∀ n, P7229365067704280566.a n = (A021134 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P7229365067704280566.correct : P7229365067704280566.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021134, Nat.add_sub_cancel, A021134.P7229365067704280566.a, A021134.P8585705278944954605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021134

/-! ## A021134.P5766970307350782095

`∑[A016298(n)]`
-/

namespace A021134.P5766970307350782095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016298 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021134.P5766970307350782095

namespace A021134

/-- `∑[A016298(n)]` -/
def P5766970307350782095.Spec : Prop :=
  ∀ n, P5766970307350782095.a n = A021134 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5766970307350782095.correct : P5766970307350782095.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021134, Nat.add_sub_cancel, A021134.P5766970307350782095.f1, A021134.P5766970307350782095.a, A021134.P8585705278944954605.a, A016298, A016298.P4630635340952147726.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 89, -163, 90] [1] [1, -17, 89, -163, 90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 73, -90] [1] [1, -16, 73, -90] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021134

/-! ## A021134.P13838203364489167189

`A016234(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021134.P13838203364489167189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016234 n + 2 * a (n - 1)

end

end A021134.P13838203364489167189

namespace A021134

/-- `A016234(n)+2*a(n-1)` -/
def P13838203364489167189.Spec : Prop :=
  ∀ n, P13838203364489167189.a n = A021134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13838203364489167189.correct : P13838203364489167189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021134] [A021134.P13838203364489167189.a, A021134.P8585705278944954605.a] [A016234, A016234.P12440857085412846442.a]

end A021134

/-! ## A021134.P6635454056971654569

`∑[a(n-1)+A016163(n)+a(n-1)]` with `a(0)=1`
-/

namespace A021134.P6635454056971654569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + (A016163 n + f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021134.P6635454056971654569

namespace A021134

/-- `∑[a(n-1)+A016163(n)+a(n-1)]` -/
def P6635454056971654569.Spec : Prop :=
  ∀ n, P6635454056971654569.a n = A021134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6635454056971654569.correct : P6635454056971654569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021134] [A021134.P6635454056971654569.f1, A021134.P6635454056971654569.a, A021134.P8585705278944954605.a] [A016163, A016163.P10799309889817842014.a]

end A021134

/-! ## A021134.P4317376519920564165

`∑[2*A016204(n)-A016198(n)]`
-/

namespace A021134.P4317376519920564165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016204 n - A016198 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021134.P4317376519920564165

namespace A021134

/-- `∑[2*A016204(n)-A016198(n)]` -/
def P4317376519920564165.Spec : Prop :=
  ∀ n, P4317376519920564165.a n = A021134 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4317376519920564165.correct : P4317376519920564165.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021134, Nat.add_sub_cancel, A021134.P4317376519920564165.f1, A021134.P4317376519920564165.a, A021134.P8585705278944954605.a, A016198, A016198.P4926417984542034305.a, A016204, A016204.P13434533595164248605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 89, -163, 90] [1, -8, 17, -10] [1, -25, 242, -1174, 3077, -4381, 3160, -900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 29, -18] [1, -12, 45, -50] [1, -24, 218, -956, 2121, -2260, 900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -8, 17, -10] [1, -16, 73, -90] [1, -24, 218, -956, 2121, -2260, 900] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021134

/-! ## A021134.P10129345414410201264

`∑[∑[2*A016133(n)-A016127(n)]]`
-/

namespace A021134.P10129345414410201264
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016133 n - A016127 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021134.P10129345414410201264

namespace A021134

/-- `∑[∑[2*A016133(n)-A016127(n)]]` -/
def P10129345414410201264.Spec : Prop :=
  ∀ n, P10129345414410201264.a n = A021134 n

end A021134

/-! ## A021134.P15973943189868920603

`a(n-1)+A029833(2*(n+1))+A016298(n)` with `a(0)=1`
-/

namespace A021134.P15973943189868920603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A029833 (2 * (n + 1)) + A016298 n)

end

end A021134.P15973943189868920603

namespace A021134

/-- `a(n-1)+A029833(2*(n+1))+A016298(n)` -/
def P15973943189868920603.Spec : Prop :=
  ∀ n, P15973943189868920603.a n = A021134 n

end A021134

/-! ## A021134.P17085316959989433687

`∑[2*a(n-1)+A211866(n+1)-A104891(n)]` with `a(0)=1`
-/

namespace A021134.P17085316959989433687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1) + (A211866 (n + 1) - A104891 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021134.P17085316959989433687

namespace A021134

/-- `∑[2*a(n-1)+A211866(n+1)-A104891(n)]` -/
def P17085316959989433687.Spec : Prop :=
  ∀ n, P17085316959989433687.a n = A021134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17085316959989433687.correct : P17085316959989433687.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021134] [A021134.P17085316959989433687.f1, A021134.P17085316959989433687.a, A021134.P8585705278944954605.a] [A104891, A104891.P2863939410417364905.a, A211866, A211866.P6026757489020905335.a]

end A021134

/-! ## A021134.P3814016194090123654

`∑[(A016312(n)+A016296(n))/2]`
-/

namespace A021134.P3814016194090123654
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016312 n + A016296 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021134.P3814016194090123654

namespace A021134

/-- `∑[(A016312(n)+A016296(n))/2]` -/
def P3814016194090123654.Spec : Prop :=
  ∀ n, P3814016194090123654.a n = (A021134 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3814016194090123654.correct : P3814016194090123654.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021134, Nat.add_sub_cancel, A021134.P3814016194090123654.f1, A021134.P3814016194090123654.a, A021134.P8585705278944954605.a, A016296, A016296.P14472339762622013823.a, A016312, A016312.P11406788407636616888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -17, 89, -163, 90] [1, -14, 59, -70] [1, -31, 386, -2482, 8813, -17107, 16720, -6300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -18, 95, -126] [1, -12, 45, -50] [1, -30, 356, -2126, 6687, -10420, 6300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -14, 59, -70] [1, -16, 73, -90] [1, -30, 356, -2126, 6687, -10420, 6300] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021134

/-!
# A021136: Decimal expansion of 1/132.

The programs for A021136, the canonical program `A021136.P3665565447764531220` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021136 has offset 0).

The definition of A021136 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021136.anchor (n : ℕ) : A021136 n = ((10 ^ (n + 1) / 132 % 10 : ℕ) : ℤ)` in `Proof.A021.A021136`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021136.P9885485891129976255

`ogf((7x^2+5x^3)/(1-x^2))`
-/

namespace A021136.P9885485891129976255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 7, 5] [1, 0, -1] n

end

end A021136.P9885485891129976255

namespace A021136

/-- `ogf((7x^2+5x^3)/(1-x^2))` -/
def P9885485891129976255.Spec : Prop :=
  ∀ n, P9885485891129976255.a n = A021136 n

/-- Found by the tactic `generating_function`. -/
theorem P9885485891129976255.correct : P9885485891129976255.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021136, Nat.add_sub_cancel, A021136.P9885485891129976255.a, A021136.P3665565447764531220.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021136

/-! ## A021136.P3665565447764531220

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=7, a(3)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021136

/-- `a(n-2)` -/
def P3665565447764531220.Spec : Prop :=
  ∀ n, (P3665565447764531220.a n : ℤ) = A021136 n

theorem P3665565447764531220.correct : P3665565447764531220.Spec := by
  intro n
  simp only [A021136]

end A021136

/-!
# A021139: Decimal expansion of 1/135.

The programs for A021139, the canonical program `A021139.P5039972236594992909` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021139 has offset 0).

The definition of A021139 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021139.anchor (n : ℕ) : A021139 n = ((10 ^ (n + 1) / 135 % 10 : ℕ) : ℤ)` in `Proof.A021.A021139`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021139.P5039972236594992909

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=7, a(3)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021139

/-- `a(n-3)` -/
def P5039972236594992909.Spec : Prop :=
  ∀ n, (P5039972236594992909.a n : ℤ) = A021139 n

theorem P5039972236594992909.correct : P5039972236594992909.Spec := by
  intro n
  simp only [A021139]

end A021139

/-!
# A021141: Decimal expansion of 1/137.

The programs for A021141, the canonical program `A021141.P14541736035329085119` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021141 has offset 0).

The definition of A021141 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021141.anchor (n : ℕ) : A021141 n = ((10 ^ (n + 1) / 137 % 10 : ℕ) : ℤ)` in `Proof.A021.A021141`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021141.P14541736035329085119

`9-a(n-4)` with `a(0)=0, a(1)=0, a(2)=7, a(3)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021141

/-- `9-a(n-4)` -/
def P14541736035329085119.Spec : Prop :=
  ∀ n, P14541736035329085119.a n = A021141 n

theorem P14541736035329085119.correct : P14541736035329085119.Spec := by
  intro n
  simp only [A021141]

end A021141

/-!
# A021144: Expansion of 1/((1-x)*(1-2*x)*(1-5*x)*(1-10*x)).

The programs for A021144, the canonical program `A021144.P1040866349038426301` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021144 has offset 0).

The definition of A021144 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+97x^2-180x^3+100x^4))` (program `A021144.P1040866349038426301`, by `A021144.P1040866349038426301.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021144.P1040866349038426301

`ogf(1/(1-18x+97x^2-180x^3+100x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021144

/-- `ogf(1/(1-18x+97x^2-180x^3+100x^4))` -/
def P1040866349038426301.Spec : Prop :=
  ∀ n, P1040866349038426301.a n = A021144 n

theorem P1040866349038426301.correct : P1040866349038426301.Spec := by
  intro n
  simp only [A021144]

end A021144

/-! ## A021144.P14419249874044689641

`(10^(n+3)-6*5^(n+3)+15*2^(n+3)-10)/360`
-/

namespace A021144.P14419249874044689641
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (6 * 5 ^ (n + 3) : ℤ) + (15 * 2 ^ (n + 3) : ℤ) - 10 : ℚ) / 360

end

end A021144.P14419249874044689641

namespace A021144

/-- `(10^(n+3)-6*5^(n+3)+15*2^(n+3)-10)/360` -/
def P14419249874044689641.Spec : Prop :=
  ∀ n, P14419249874044689641.a n = (A021144 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14419249874044689641.correct : P14419249874044689641.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021144, Nat.add_sub_cancel, A021144.P14419249874044689641.a, A021144.P1040866349038426301.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021144

/-! ## A021144.P10235328599522697831

`∑[A016299(n)]`
-/

namespace A021144.P10235328599522697831
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016299 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021144.P10235328599522697831

namespace A021144

/-- `∑[A016299(n)]` -/
def P10235328599522697831.Spec : Prop :=
  ∀ n, P10235328599522697831.a n = A021144 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10235328599522697831.correct : P10235328599522697831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021144, Nat.add_sub_cancel, A021144.P10235328599522697831.f1, A021144.P10235328599522697831.a, A021144.P1040866349038426301.a, A016299, A016299.P5753995686852618426.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 97, -180, 100] [1] [1, -18, 97, -180, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 80, -100] [1] [1, -17, 80, -100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021144

/-! ## A021144.P9605736930017366117

`A016237(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021144.P9605736930017366117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016237 n + 2 * a (n - 1)

end

end A021144.P9605736930017366117

namespace A021144

/-- `A016237(n)+2*a(n-1)` -/
def P9605736930017366117.Spec : Prop :=
  ∀ n, P9605736930017366117.a n = A021144 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9605736930017366117.correct : P9605736930017366117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021144] [A021144.P9605736930017366117.a, A021144.P1040866349038426301.a] [A016237, A016237.P9737765176583576882.a]

end A021144

/-! ## A021144.P7794229758766333941

`A016205(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021144.P7794229758766333941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016205 n + 5 * a (n - 1)

end

end A021144.P7794229758766333941

namespace A021144

/-- `A016205(n)+5*a(n-1)` -/
def P7794229758766333941.Spec : Prop :=
  ∀ n, P7794229758766333941.a n = A021144 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7794229758766333941.correct : P7794229758766333941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021144] [A021144.P7794229758766333941.a, A021144.P1040866349038426301.a] [A016205, A016205.P10468132449793103415.a]

end A021144

/-! ## A021144.P17301804349637552924

`∑[A016127(n)]+10*a(n-1)` with `a(0)=1`
-/

namespace A021144.P17301804349637552924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016127 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 * a (n - 1)

end

end A021144.P17301804349637552924

namespace A021144

/-- `∑[A016127(n)]+10*a(n-1)` -/
def P17301804349637552924.Spec : Prop :=
  ∀ n, P17301804349637552924.a n = A021144 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17301804349637552924.correct : P17301804349637552924.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021144] [A021144.P17301804349637552924.f1, A021144.P17301804349637552924.a, A021144.P1040866349038426301.a] [A016127, A016127.P11311616760606984199.a]

end A021144

/-! ## A021144.P14746168437732286331

`2*A016205(n)-A016198(n)`
-/

namespace A021144.P14746168437732286331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016205 n - A016198 n

end

end A021144.P14746168437732286331

namespace A021144

/-- `2*A016205(n)-A016198(n)` -/
def P14746168437732286331.Spec : Prop :=
  ∀ n, P14746168437732286331.a n = A021144 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14746168437732286331.correct : P14746168437732286331.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021144, Nat.add_sub_cancel, A021144.P14746168437732286331.a, A021144.P1040866349038426301.a, A016198, A016198.P4926417984542034305.a, A016205, A016205.P10468132449793103415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 97, -180, 100] [1] [1, -18, 97, -180, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 32, -20] [1, -5] [1, -18, 97, -180, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -8, 17, -10] [1, -10] [1, -18, 97, -180, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021144

/-! ## A021144.P7638489696830006297

`2*A021268(n)-A022565(n)`
-/

namespace A021144.P7638489696830006297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021268 n - A022565 n

end

end A021144.P7638489696830006297

namespace A021144

/-- `2*A021268(n)-A022565(n)` -/
def P7638489696830006297.Spec : Prop :=
  ∀ n, P7638489696830006297.a n = A021144 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7638489696830006297.correct : P7638489696830006297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021144, Nat.add_sub_cancel, A021144.P7638489696830006297.a, A021144.P1040866349038426301.a, A021268, A021268.P2729354166550572141.a, A022565, A022565.P8805243038169743457.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 97, -180, 100] [1, -21, 136, -276, 160] [1, -39, 611, -4941, 22200, -56232, 78800, -56400, 16000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 193, -570, 400] [1, -15, 58, -84, 40] [1, -39, 611, -4941, 22200, -56232, 78800, -56400, 16000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 136, -276, 160] [1, -18, 97, -180, 100] [1, -39, 611, -4941, 22200, -56232, 78800, -56400, 16000] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021144

/-!
# A021147: Decimal expansion of 1/143.

The programs for A021147, the canonical program `A021147.P224464834440034346` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021147 has offset 0).

The definition of A021147 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021147.anchor (n : ℕ) : A021147 n = ((10 ^ (n + 1) / 143 % 10 : ℕ) : ℤ)` in `Proof.A021.A021147`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021147.P12957383087648907452

`ogf((6x^2+3x^3)/(1-x+x^3-x^4))`
-/

namespace A021147.P12957383087648907452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6, 3] [1, -1, 0, 1, -1] n

end

end A021147.P12957383087648907452

namespace A021147

/-- `ogf((6x^2+3x^3)/(1-x+x^3-x^4))` -/
def P12957383087648907452.Spec : Prop :=
  ∀ n, P12957383087648907452.a n = A021147 n

/-- Found by the tactic `generating_function`. -/
theorem P12957383087648907452.correct : P12957383087648907452.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021147, Nat.add_sub_cancel, A021147.P12957383087648907452.a, A021147.P224464834440034346.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A021147

/-! ## A021147.P224464834440034346

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021147

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P224464834440034346.Spec : Prop :=
  ∀ n, P224464834440034346.a n = A021147 n

theorem P224464834440034346.correct : P224464834440034346.Spec := by
  intro n
  simp only [A021147]

end A021147

/-!
# A021148: Decimal expansion of 1/144.

The programs for A021148, the canonical program `A021148.P3141854408169131582` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021148 has offset 0).

The definition of A021148 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021148.anchor (n : ℕ) : A021148 n = ((10 ^ (n + 1) / 144 % 10 : ℕ) : ℤ)` in `Proof.A021.A021148`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021148.P8146209424651447139

`ogf((6x^2+3x^3-5x^4)/(1-x))`
-/

namespace A021148.P8146209424651447139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6, 3, -5] [1, -1] n

end

end A021148.P8146209424651447139

namespace A021148

/-- `ogf((6x^2+3x^3-5x^4)/(1-x))` -/
def P8146209424651447139.Spec : Prop :=
  ∀ n, P8146209424651447139.a n = A021148 n

/-- Found by the tactic `generating_function`. -/
theorem P8146209424651447139.correct : P8146209424651447139.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021148, Nat.add_sub_cancel, A021148.P8146209424651447139.a, A021148.P3141854408169131582.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021148

/-! ## A021148.P3141854408169131582

`a(n-1)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=9, a(4)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021148

/-- `a(n-1)` -/
def P3141854408169131582.Spec : Prop :=
  ∀ n, (P3141854408169131582.a n : ℤ) = A021148 n

theorem P3141854408169131582.correct : P3141854408169131582.Spec := by
  intro n
  simp only [A021148]

end A021148

/-!
# A021149: Decimal expansion of 1/145.

The programs for A021149, there is no canonical definition to state claims against.
-/

/-! ## A021149.P14790688193005142464

`A021120(round(sqrt(n²+1))+4)`
-/

namespace A021149.P14790688193005142464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021120 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ)) + 4).toNat

end

end A021149.P14790688193005142464

/-!
# A021150: Decimal expansion of 1/146.

The programs for A021150, the canonical program `A021150.P603292364300416278` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021150 has offset 0).

The definition of A021150 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021150.anchor (n : ℕ) : A021150 n = ((10 ^ (n + 1) / 146 % 10 : ℕ) : ℤ)` in `Proof.A021.A021150`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021150.P13340096945474882775

`ogf((6x^2+2x^3-4x^4+5x^5)/(1-x+x^4-x^5))`
-/

namespace A021150.P13340096945474882775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6, 2, -4, 5] [1, -1, 0, 0, 1, -1] n

end

end A021150.P13340096945474882775

namespace A021150

/-- `ogf((6x^2+2x^3-4x^4+5x^5)/(1-x+x^4-x^5))` -/
def P13340096945474882775.Spec : Prop :=
  ∀ n, P13340096945474882775.a n = A021150 n

/-- Found by the tactic `generating_function`. -/
theorem P13340096945474882775.correct : P13340096945474882775.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021150, Nat.add_sub_cancel, A021150.P13340096945474882775.a, A021150.P603292364300416278.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021150

/-! ## A021150.P603292364300416278

`a(n-1)-a(n-4)+a(n-5)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=8, a(4)=4, a(5)=9`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021150

/-- `a(n-1)-a(n-4)+a(n-5)` -/
def P603292364300416278.Spec : Prop :=
  ∀ n, P603292364300416278.a n = A021150 n

theorem P603292364300416278.correct : P603292364300416278.Spec := by
  intro n
  simp only [A021150]

end A021150

/-!
# A021152: Decimal expansion of 1/148.

The programs for A021152, the canonical program `A021152.P17301726918520401182` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021152 has offset 0).

The definition of A021152 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021152.anchor (n : ℕ) : A021152 n = ((10 ^ (n + 1) / 148 % 10 : ℕ) : ℤ)` in `Proof.A021.A021152`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021152.P5264882408554167385

`ogf((6x^2+7x^3+5x^4)/(1-x^3))`
-/

namespace A021152.P5264882408554167385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6, 7, 5] [1, 0, 0, -1] n

end

end A021152.P5264882408554167385

namespace A021152

/-- `ogf((6x^2+7x^3+5x^4)/(1-x^3))` -/
def P5264882408554167385.Spec : Prop :=
  ∀ n, P5264882408554167385.a n = A021152 n

/-- Found by the tactic `generating_function`. -/
theorem P5264882408554167385.correct : P5264882408554167385.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021152, Nat.add_sub_cancel, A021152.P5264882408554167385.a, A021152.P17301726918520401182.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021152

/-! ## A021152.P17301726918520401182

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=7, a(4)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021152

/-- `a(n-3)` -/
def P17301726918520401182.Spec : Prop :=
  ∀ n, (P17301726918520401182.a n : ℤ) = A021152 n

theorem P17301726918520401182.correct : P17301726918520401182.Spec := by
  intro n
  simp only [A021152]

end A021152

/-!
# A021154: Expansion of g.f. 1/((1 - x)*(1 - 2*x)*(1 - 5*x)*(1 - 11*x)).

The programs for A021154, the canonical program `A021154.P15016140758553112027` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021154 has offset 0).

The definition of A021154 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+105x^2-197x^3+110x^4))` (program `A021154.P15016140758553112027`, by `A021154.P15016140758553112027.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021154.P15016140758553112027

`ogf(1/(1-19x+105x^2-197x^3+110x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021154

/-- `ogf(1/(1-19x+105x^2-197x^3+110x^4))` -/
def P15016140758553112027.Spec : Prop :=
  ∀ n, P15016140758553112027.a n = A021154 n

theorem P15016140758553112027.correct : P15016140758553112027.Spec := by
  intro n
  simp only [A021154]

end A021154

/-! ## A021154.P16728153470807277180

`∑[A016301(n)]`
-/

namespace A021154.P16728153470807277180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016301 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021154.P16728153470807277180

namespace A021154

/-- `∑[A016301(n)]` -/
def P16728153470807277180.Spec : Prop :=
  ∀ n, P16728153470807277180.a n = A021154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16728153470807277180.correct : P16728153470807277180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021154, Nat.add_sub_cancel, A021154.P16728153470807277180.f1, A021154.P16728153470807277180.a, A021154.P15016140758553112027.a, A016301, A016301.P8959792118844571756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 105, -197, 110] [1] [1, -19, 105, -197, 110] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 87, -110] [1] [1, -18, 87, -110] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021154

/-! ## A021154.P8903353434727833691

`A016238(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021154.P8903353434727833691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016238 n + 2 * a (n - 1)

end

end A021154.P8903353434727833691

namespace A021154

/-- `A016238(n)+2*a(n-1)` -/
def P8903353434727833691.Spec : Prop :=
  ∀ n, P8903353434727833691.a n = A021154 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8903353434727833691.correct : P8903353434727833691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021154] [A021154.P8903353434727833691.a, A021154.P15016140758553112027.a] [A016238, A016238.P9793363074613163596.a]

end A021154

/-! ## A021154.P10971026523856653602

`(A021274(n)+A021129(n))/2`
-/

namespace A021154.P10971026523856653602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021274 n + A021129 n : ℚ) / 2

end

end A021154.P10971026523856653602

namespace A021154

/-- `(A021274(n)+A021129(n))/2` -/
def P10971026523856653602.Spec : Prop :=
  ∀ n, P10971026523856653602.a n = (A021154 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10971026523856653602.correct : P10971026523856653602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021154, Nat.add_sub_cancel, A021154.P10971026523856653602.a, A021154.P15016140758553112027.a, A021129, A021129.P11801104752661509616.a, A021274, A021274.P5183250278270804037.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -16, 81, -146, 80] [1, -35, 490, -3562, 14621, -34567, 46072, -31820, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 147, -302, 176] [1, -13, 57, -95, 50] [1, -35, 490, -3562, 14621, -34567, 46072, -31820, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 81, -146, 80] [1, -19, 105, -197, 110] [1, -35, 490, -3562, 14621, -34567, 46072, -31820, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021154

/-! ## A021154.P17332088968207188292

`2*A021274(n)-A022628(n)`
-/

namespace A021154.P17332088968207188292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021274 n - A022628 n

end

end A021154.P17332088968207188292

namespace A021154

/-- `2*A021274(n)-A022628(n)` -/
def P17332088968207188292.Spec : Prop :=
  ∀ n, P17332088968207188292.a n = A021154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17332088968207188292.correct : P17332088968207188292.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021154, Nat.add_sub_cancel, A021154.P17332088968207188292.a, A021154.P15016140758553112027.a, A021274, A021274.P5183250278270804037.a, A022628, A022628.P9167516542228717267.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -22, 147, -302, 176] [1, -41, 670, -5602, 25793, -66433, 94144, -67892, 19360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 207, -623, 440] [1, -16, 63, -92, 44] [1, -41, 670, -5602, 25793, -66433, 94144, -67892, 19360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 147, -302, 176] [1, -19, 105, -197, 110] [1, -41, 670, -5602, 25793, -66433, 94144, -67892, 19360] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021154

/-! ## A021154.P2640720809292830584

`∑[(A016318(n)+A016297(n))/2]`
-/

namespace A021154.P2640720809292830584
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016318 n + A016297 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021154.P2640720809292830584

namespace A021154

/-- `∑[(A016318(n)+A016297(n))/2]` -/
def P2640720809292830584.Spec : Prop :=
  ∀ n, P2640720809292830584.a n = (A021154 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2640720809292830584.correct : P2640720809292830584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021154, Nat.add_sub_cancel, A021154.P2640720809292830584.f1, A021154.P2640720809292830584.a, A021154.P15016140758553112027.a, A016297, A016297.P4364611020213193519.a, A016318, A016318.P5603485510193658821.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -19, 105, -197, 110] [1, -15, 66, -80] [1, -34, 456, -3106, 11515, -23052, 23020, -8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -21, 126, -176] [1, -12, 45, -50] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -15, 66, -80] [1, -18, 87, -110] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021154

/-! ## A021154.P8073417362088198444

`A021124(n)+A025995(n)-A021244(n)`
-/

namespace A021154.P8073417362088198444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021124 n + (A025995 n - A021244 n)

end

end A021154.P8073417362088198444

namespace A021154

/-- `A021124(n)+A025995(n)-A021244(n)` -/
def P8073417362088198444.Spec : Prop :=
  ∀ n, P8073417362088198444.a n = A021154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8073417362088198444.correct : P8073417362088198444.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021154, Nat.add_sub_cancel, A021154.P8073417362088198444.a, A021154.P15016140758553112027.a, A021124, A021124.P13976478902979080514.a, A021244, A021244.P14968163150115551335.a, A025995, A025995.P15709415879383879307.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -15, 73, -129, 70] [1, -34, 463, -3288, 13251, -30906, 40793, -27980, 7700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -25, 213, -719, 770] [1, -9, 25, -27, 10] [1, -34, 463, -3288, 13251, -30906, 40793, -27980, 7700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 133, -267, 154] [1, -13, 57, -95, 50] [1, -34, 463, -3288, 13251, -30906, 40793, -27980, 7700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -19, 105, -197, 110] [1, -34, 463, -3288, 13251, -30906, 40793, -27980, 7700] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021154

/-! ## A021154.P5087436678701279222

`2*A021294(n)-A026028(n)`
-/

namespace A021154.P5087436678701279222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021294 n - A026028 n

end

end A021154.P5087436678701279222

namespace A021154

/-- `2*A021294(n)-A026028(n)` -/
def P5087436678701279222.Spec : Prop :=
  ∀ n, P5087436678701279222.a n = A021154 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5087436678701279222.correct : P5087436678701279222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021154, Nat.add_sub_cancel, A021154.P5087436678701279222.a, A021154.P15016140758553112027.a, A021294, A021294.P11565409429936747982.a, A026028, A026028.P15776646436596634503.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -19, 105, -197, 110] [1, -23, 161, -337, 198] [1, -42, 703, -6008, 28147, -73394, 104889, -76076, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -27, 249, -893, 990] [1, -15, 49, -57, 22] [1, -42, 703, -6008, 28147, -73394, 104889, -76076, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 161, -337, 198] [1, -19, 105, -197, 110] [1, -42, 703, -6008, 28147, -73394, 104889, -76076, 21780] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021154

/-!
# A021158: Decimal expansion of 1/154.

The programs for A021158, the canonical program `A021158.P14009844925172660601` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021158 has offset 0).

The definition of A021158 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021158.anchor (n : ℕ) : A021158 n = ((10 ^ (n + 1) / 154 % 10 : ℕ) : ℤ)` in `Proof.A021.A021158`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021158.P14009844925172660601

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021158

/-- `9-a(n-3)` -/
def P14009844925172660601.Spec : Prop :=
  ∀ n, P14009844925172660601.a n = A021158 n

theorem P14009844925172660601.correct : P14009844925172660601.Spec := by
  intro n
  simp only [A021158]

end A021158

/-!
# A021160: Decimal expansion of 1/156.

The programs for A021160, the canonical program `A021160.P10357539094273175482` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021160 has offset 0).

The definition of A021160 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021160.anchor (n : ℕ) : A021160 n = ((10 ^ (n + 1) / 156 % 10 : ℕ) : ℤ)` in `Proof.A021.A021160`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021160.P6432556783720427074

`ogf((6x^2-8x^3+5x^4)/(1-2x+2x^2-x^3))`
-/

namespace A021160.P6432556783720427074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 6, -8, 5] [1, -2, 2, -1] n

end

end A021160.P6432556783720427074

namespace A021160

/-- `ogf((6x^2-8x^3+5x^4)/(1-2x+2x^2-x^3))` -/
def P6432556783720427074.Spec : Prop :=
  ∀ n, P6432556783720427074.a n = A021160 n

/-- Found by the tactic `generating_function`. -/
theorem P6432556783720427074.correct : P6432556783720427074.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021160, Nat.add_sub_cancel, A021160.P6432556783720427074.a, A021160.P10357539094273175482.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021160

/-! ## A021160.P10357539094273175482

`2*a(n-1)-2*a(n-2)+a(n-3)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=4, a(4)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021160

/-- `2*a(n-1)-2*a(n-2)+a(n-3)` -/
def P10357539094273175482.Spec : Prop :=
  ∀ n, P10357539094273175482.a n = A021160 n

theorem P10357539094273175482.correct : P10357539094273175482.Spec := by
  intro n
  simp only [A021160]

end A021160

/-!
# A021164: Expansion of 1/((1-x)*(1-2*x)*(1-5*x)*(1-12*x)).

The programs for A021164, the canonical program `A021164.P11643823099446317434` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021164 has offset 0).

The definition of A021164 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+113x^2-214x^3+120x^4))` (program `A021164.P11643823099446317434`, by `A021164.P11643823099446317434.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021164.P11643823099446317434

`ogf(1/(1-20x+113x^2-214x^3+120x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021164

/-- `ogf(1/(1-20x+113x^2-214x^3+120x^4))` -/
def P11643823099446317434.Spec : Prop :=
  ∀ n, P11643823099446317434.a n = A021164 n

theorem P11643823099446317434.correct : P11643823099446317434.Spec := by
  intro n
  simp only [A021164]

end A021164

/-! ## A021164.P13899947183945561264

`∑[A016302(n)]`
-/

namespace A021164.P13899947183945561264
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016302 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021164.P13899947183945561264

namespace A021164

/-- `∑[A016302(n)]` -/
def P13899947183945561264.Spec : Prop :=
  ∀ n, P13899947183945561264.a n = A021164 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13899947183945561264.correct : P13899947183945561264.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021164, Nat.add_sub_cancel, A021164.P13899947183945561264.f1, A021164.P13899947183945561264.a, A021164.P11643823099446317434.a, A016302, A016302.P9536460820128176053.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -20, 113, -214, 120] [1] [1, -20, 113, -214, 120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 94, -120] [1] [1, -19, 94, -120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021164

/-! ## A021164.P13996301886989332643

`A016239(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021164.P13996301886989332643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016239 n + 2 * a (n - 1)

end

end A021164.P13996301886989332643

namespace A021164

/-- `A016239(n)+2*a(n-1)` -/
def P13996301886989332643.Spec : Prop :=
  ∀ n, P13996301886989332643.a n = A021164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13996301886989332643.correct : P13996301886989332643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021164] [A021164.P13996301886989332643.a, A021164.P11643823099446317434.a] [A016239, A016239.P12542780581874675155.a]

end A021164

/-! ## A021164.P7028875373097179835

`A016207(n)+5*a(n-1)` with `a(0)=1`
-/

namespace A021164.P7028875373097179835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016207 n + 5 * a (n - 1)

end

end A021164.P7028875373097179835

namespace A021164

/-- `A016207(n)+5*a(n-1)` -/
def P7028875373097179835.Spec : Prop :=
  ∀ n, P7028875373097179835.a n = A021164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7028875373097179835.correct : P7028875373097179835.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021164] [A021164.P7028875373097179835.a, A021164.P11643823099446317434.a] [A016207, A016207.P7933709714898111587.a]

end A021164

/-! ## A021164.P16196455872849943445

`∑[A016166(n)+2*a(n-1)]` with `a(0)=1`
-/

namespace A021164.P16196455872849943445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A016166 n + 2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021164.P16196455872849943445

namespace A021164

/-- `∑[A016166(n)+2*a(n-1)]` -/
def P16196455872849943445.Spec : Prop :=
  ∀ n, P16196455872849943445.a n = A021164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16196455872849943445.correct : P16196455872849943445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021164] [A021164.P16196455872849943445.f1, A021164.P16196455872849943445.a, A021164.P11643823099446317434.a] [A016166, A016166.P17525688324471248549.a]

end A021164

/-! ## A021164.P1344335694347547532

`(A025936(n)+A021064(n))/2`
-/

namespace A021164.P1344335694347547532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025936 n + A021064 n : ℚ) / 2

end

end A021164.P1344335694347547532

namespace A021164

/-- `(A025936(n)+A021064(n))/2` -/
def P1344335694347547532.Spec : Prop :=
  ∀ n, P1344335694347547532.a n = (A021164 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1344335694347547532.correct : P1344335694347547532.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021164, Nat.add_sub_cancel, A021164.P1344335694347547532.a, A021164.P11643823099446317434.a, A021064, A021064.P6258380572035032374.a, A025936, A025936.P16454778568757350075.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 113, -214, 120] [1, -18, 83, -138, 72] [1, -38, 556, -4046, 16183, -36956, 47628, -31968, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -22, 151, -402, 360] [1, -16, 53, -62, 24] [1, -38, 556, -4046, 16183, -36956, 47628, -31968, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 83, -138, 72] [1, -20, 113, -214, 120] [1, -38, 556, -4046, 16183, -36956, 47628, -31968, 8640] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021164

/-! ## A021164.P4226510958529778238

`2*A021279(n)-A022725(n)`
-/

namespace A021164.P4226510958529778238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021279 n - A022725 n

end

end A021164.P4226510958529778238

namespace A021164

/-- `2*A021279(n)-A022725(n)` -/
def P4226510958529778238.Spec : Prop :=
  ∀ n, P4226510958529778238.a n = A021164 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4226510958529778238.correct : P4226510958529778238.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021164, Nat.add_sub_cancel, A021164.P4226510958529778238.a, A021164.P11643823099446317434.a, A021279, A021279.P147926018533270593.a, A022725, A022725.P2744394538711271917.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 113, -214, 120] [1, -23, 158, -328, 192] [1, -43, 731, -6301, 29648, -77476, 110848, -80448, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -26, 221, -676, 480] [1, -17, 68, -100, 48] [1, -43, 731, -6301, 29648, -77476, 110848, -80448, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -23, 158, -328, 192] [1, -20, 113, -214, 120] [1, -43, 731, -6301, 29648, -77476, 110848, -80448, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021164

/-!
# A021166: Decimal expansion of 1/162.

The programs for A021166, there is no canonical definition to state claims against.
-/

/-! ## A021166.P10073810207417557977

`A021490(3*n)`
-/

namespace A021166.P10073810207417557977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021490 (3 * n)

end

end A021166.P10073810207417557977

/-!
# A021168: Decimal expansion of 1/164.

The programs for A021168, the canonical program `A021168.P11682449875899542808` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021168 has offset 0).

The definition of A021168 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021168.anchor (n : ℕ) : A021168 n = ((10 ^ (n + 1) / 164 % 10 : ℕ) : ℤ)` in `Proof.A021.A021168`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021168.P11682449875899542808

`a(n-5)` with `a(0)=0, a(1)=0, a(2)=6, a(3)=0, a(4)=9, a(5)=7, a(6)=5`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021168

/-- `a(n-5)` -/
def P11682449875899542808.Spec : Prop :=
  ∀ n, (P11682449875899542808.a n : ℤ) = A021168 n

theorem P11682449875899542808.correct : P11682449875899542808.Spec := by
  intro n
  simp only [A021168]

end A021168

/-!
# A021169: Decimal expansion of 1/165.

The programs for A021169, the canonical program `A021169.P13778284461279284757` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021169 has offset 0).

The definition of A021169 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021169.anchor (n : ℕ) : A021169 n = ((10 ^ (n + 1) / 165 % 10 : ℕ) : ℤ)` in `Proof.A021.A021169`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021169.P13778284461279284757

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=6`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021169

/-- `a(n-2)` -/
def P13778284461279284757.Spec : Prop :=
  ∀ n, (P13778284461279284757.a n : ℤ) = A021169 n

theorem P13778284461279284757.correct : P13778284461279284757.Spec := by
  intro n
  simp only [A021169]

end A021169

/-!
# A021171: Decimal expansion of 1/167.

The programs for A021171, there is no canonical definition to state claims against.
-/

/-! ## A021171.P8344588346003939366

`9-A021338(n+3)`
-/

namespace A021171.P8344588346003939366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A021338 (n + 3)

end

end A021171.P8344588346003939366

/-!
# A021174: Expansion of 1/((1-x)(1-2x)(1-6x)(1-7x)).

The programs for A021174, the canonical program `A021174.P6931284834891717298` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021174 has offset 0).

The definition of A021174 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+83x^2-152x^3+84x^4))` (program `A021174.P6931284834891717298`, by `A021174.P6931284834891717298.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021174.P6931284834891717298

`ogf(1/(1-16x+83x^2-152x^3+84x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021174

/-- `ogf(1/(1-16x+83x^2-152x^3+84x^4))` -/
def P6931284834891717298.Spec : Prop :=
  ∀ n, P6931284834891717298.a n = A021174 n

theorem P6931284834891717298.correct : P6931284834891717298.Spec := by
  intro n
  simp only [A021174]

end A021174

/-! ## A021174.P4835487723145802356

`(2*7^(n+3)-3*6^(n+3)+3*2^(n+3)-2)/60`
-/

namespace A021174.P4835487723145802356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 7 ^ (n + 3) : ℤ) - (3 * 6 ^ (n + 3) : ℤ) + (3 * 2 ^ (n + 3) : ℤ) - 2 : ℚ) / 60

end

end A021174.P4835487723145802356

namespace A021174

/-- `(2*7^(n+3)-3*6^(n+3)+3*2^(n+3)-2)/60` -/
def P4835487723145802356.Spec : Prop :=
  ∀ n, P4835487723145802356.a n = (A021174 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4835487723145802356.correct : P4835487723145802356.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P4835487723145802356.a, A021174.P6931284834891717298.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021174

/-! ## A021174.P1338550077574039148

`∑[A016304(n)]`
-/

namespace A021174.P1338550077574039148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016304 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021174.P1338550077574039148

namespace A021174

/-- `∑[A016304(n)]` -/
def P1338550077574039148.Spec : Prop :=
  ∀ n, P1338550077574039148.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1338550077574039148.correct : P1338550077574039148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P1338550077574039148.f1, A021174.P1338550077574039148.a, A021174.P6931284834891717298.a, A016304, A016304.P17050932384313392448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -152, 84] [1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 68, -84] [1] [1, -15, 68, -84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P4065732720934933531

`a(n-1)+A016241(n)+a(n-1)` with `a(0)=1`
-/

namespace A021174.P4065732720934933531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016241 n + a (n - 1))

end

end A021174.P4065732720934933531

namespace A021174

/-- `a(n-1)+A016241(n)+a(n-1)` -/
def P4065732720934933531.Spec : Prop :=
  ∀ n, P4065732720934933531.a n = A021174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4065732720934933531.correct : P4065732720934933531.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021174] [A021174.P4065732720934933531.a, A021174.P6931284834891717298.a] [A016241, A016241.P1272829318572700877.a]

end A021174

/-! ## A021174.P7535077727352919382

`2*A021124(n)-A021114(n)`
-/

namespace A021174.P7535077727352919382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021124 n - A021114 n

end

end A021174.P7535077727352919382

namespace A021174

/-- `2*A021124(n)-A021114(n)` -/
def P7535077727352919382.Spec : Prop :=
  ∀ n, P7535077727352919382.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7535077727352919382.correct : P7535077727352919382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P7535077727352919382.a, A021174.P6931284834891717298.a, A021114, A021114.P3316533125534690387.a, A021124, A021124.P13976478902979080514.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -14, 65, -112, 60] [1, -30, 372, -2466, 9459, -21312, 27464, -18528, 5040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 73, -129, 70] [1, -15, 74, -132, 72] [1, -30, 372, -2466, 9459, -21312, 27464, -18528, 5040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -14, 65, -112, 60] [1, -16, 83, -152, 84] [1, -30, 372, -2466, 9459, -21312, 27464, -18528, 5040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P1833100882645086793

`A016304(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A021174.P1833100882645086793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016304 n + a (A023443 n).toNat

end

end A021174.P1833100882645086793

namespace A021174

/-- `A016304(n)+a(A023443(n))` -/
def P1833100882645086793.Spec : Prop :=
  ∀ n, P1833100882645086793.a n = A021174 n

end A021174

/-! ## A021174.P11974276481824561249

`A016201(n+1)-A016200(n+1)`
-/

namespace A021174.P11974276481824561249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016201 (n + 1) - A016200 (n + 1)

end

end A021174.P11974276481824561249

namespace A021174

/-- `A016201(n+1)-A016200(n+1)` -/
def P11974276481824561249.Spec : Prop :=
  ∀ n, P11974276481824561249.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11974276481824561249.correct : P11974276481824561249.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P11974276481824561249.a, A021174.P6931284834891717298.a, A016200, A016200.P6171531235258922616.a, A016201, A016201.P10001800118573744383.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -152, 84] [1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 23, -14] [1, -6] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 20, -12] [1, -7] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P9346298621189415364

`∑[A016130(n+1)-A016129(n+1)]`
-/

namespace A021174.P9346298621189415364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016130 (n + 1) - A016129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021174.P9346298621189415364

namespace A021174

/-- `∑[A016130(n+1)-A016129(n+1)]` -/
def P9346298621189415364.Spec : Prop :=
  ∀ n, P9346298621189415364.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9346298621189415364.correct : P9346298621189415364.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P9346298621189415364.f1, A021174.P9346298621189415364.a, A021174.P6931284834891717298.a, A016129, A016129.P10937960504158751688.a, A016130, A016130.P3892296667253208942.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -152, 84] [1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 14] [1, -6] [1, -15, 68, -84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -8, 12] [1, -7] [1, -15, 68, -84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P5459674741243781244

`A016304(n)+A016304(n)-A016241(n)`
-/

namespace A021174.P5459674741243781244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016304 n + (A016304 n - A016241 n)

end

end A021174.P5459674741243781244

namespace A021174

/-- `A016304(n)+A016304(n)-A016241(n)` -/
def P5459674741243781244.Spec : Prop :=
  ∀ n, P5459674741243781244.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5459674741243781244.correct : P5459674741243781244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P5459674741243781244.a, A021174.P6931284834891717298.a, A016241, A016241.P1272829318572700877.a, A016304, A016304.P17050932384313392448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -152, 84] [1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 68, -84] [1, -1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 55, -42] [1, -2] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P16044475677009385835

`2*A016304(n)-A016241(n)`
-/

namespace A021174.P16044475677009385835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016304 n - A016241 n

end

end A021174.P16044475677009385835

namespace A021174

/-- `2*A016304(n)-A016241(n)` -/
def P16044475677009385835.Spec : Prop :=
  ∀ n, P16044475677009385835.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16044475677009385835.correct : P16044475677009385835.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P16044475677009385835.a, A021174.P6931284834891717298.a, A016241, A016241.P1272829318572700877.a, A016304, A016304.P17050932384313392448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 83, -152, 84] [1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 68, -84] [1, -1] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 55, -42] [1, -2] [1, -16, 83, -152, 84] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P16687965422803047410

`2*A021184(n)-A021224(n)`
-/

namespace A021174.P16687965422803047410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021184 n - A021224 n

end

end A021174.P16687965422803047410

namespace A021174

/-- `2*A021184(n)-A021224(n)` -/
def P16687965422803047410.Spec : Prop :=
  ∀ n, P16687965422803047410.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16687965422803047410.correct : P16687965422803047410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P16687965422803047410.a, A021174.P6931284834891717298.a, A021184, A021184.P17717853491178020863.a, A021224, A021224.P759418163543006549.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -17, 92, -172, 96] [1, -33, 447, -3207, 13152, -31224, 41840, -29040, 8064] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 103, -198, 112] [1, -15, 74, -132, 72] [1, -33, 447, -3207, 13152, -31224, 41840, -29040, 8064] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -17, 92, -172, 96] [1, -16, 83, -152, 84] [1, -33, 447, -3207, 13152, -31224, 41840, -29040, 8064] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-! ## A021174.P35249858594045991

`2*A021234(n)-A023951(n)`
-/

namespace A021174.P35249858594045991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021234 n - A023951 n

end

end A021174.P35249858594045991

namespace A021174

/-- `2*A021234(n)-A023951(n)` -/
def P35249858594045991.Spec : Prop :=
  ∀ n, P35249858594045991.a n = A021174 n

/-- Found by the tactic `common_recurrence`. -/
theorem P35249858594045991.correct : P35249858594045991.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021174, Nat.add_sub_cancel, A021174.P35249858594045991.a, A021174.P6931284834891717298.a, A021234, A021234.P15410938248954583349.a, A023951, A023951.P18094984345699250434.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -16, 83, -152, 84] [1, -20, 123, -244, 140] [1, -36, 526, -4024, 17377, -42868, 59040, -41776, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 195, -592, 420] [1, -12, 43, -60, 28] [1, -36, 526, -4024, 17377, -42868, 59040, -41776, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -20, 123, -244, 140] [1, -16, 83, -152, 84] [1, -36, 526, -4024, 17377, -42868, 59040, -41776, 11760] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021174

/-!
# A021179: Decimal expansion of 1/175.

The programs for A021179, the canonical program `A021179.P9640181905789644497` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021179 has offset 0).

The definition of A021179 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021179.anchor (n : ℕ) : A021179 n = ((10 ^ (n + 1) / 175 % 10 : ℕ) : ℤ)` in `Proof.A021.A021179`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021179.P10972205921702734911

`ogf((5x^2+2x^3-6x^4+8x^5)/(1-x+x^3-x^4))`
-/

namespace A021179.P10972205921702734911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 5, 2, -6, 8] [1, -1, 0, 1, -1] n

end

end A021179.P10972205921702734911

namespace A021179

/-- `ogf((5x^2+2x^3-6x^4+8x^5)/(1-x+x^3-x^4))` -/
def P10972205921702734911.Spec : Prop :=
  ∀ n, P10972205921702734911.a n = A021179 n

/-- Found by the tactic `generating_function`. -/
theorem P10972205921702734911.correct : P10972205921702734911.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021179, Nat.add_sub_cancel, A021179.P10972205921702734911.a, A021179.P9640181905789644497.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021179

/-! ## A021179.P9640181905789644497

`a(n-1)-a(n-3)+a(n-4)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=7, a(4)=1, a(5)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021179

/-- `a(n-1)-a(n-3)+a(n-4)` -/
def P9640181905789644497.Spec : Prop :=
  ∀ n, P9640181905789644497.a n = A021179 n

theorem P9640181905789644497.correct : P9640181905789644497.Spec := by
  intro n
  simp only [A021179]

end A021179

/-!
# A021180: Decimal expansion of 1/176.

The programs for A021180, the canonical program `A021180.P15208185130561396968` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021180 has offset 0).

The definition of A021180 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021180.anchor (n : ℕ) : A021180 n = ((10 ^ (n + 1) / 176 % 10 : ℕ) : ℤ)` in `Proof.A021.A021180`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021180.P15208185130561396968

`a(n-2)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=6, a(4)=8, a(5)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021180

/-- `a(n-2)` -/
def P15208185130561396968.Spec : Prop :=
  ∀ n, (P15208185130561396968.a n : ℤ) = A021180 n

theorem P15208185130561396968.correct : P15208185130561396968.Spec := by
  intro n
  simp only [A021180]

end A021180

/-!
# A021182: Decimal expansion of 1/178.

The programs for A021182, there is no canonical definition to state claims against.
-/

/-! ## A021182.P15149081282210995836

`A021093(A028310(n)+8)`
-/

namespace A021182.P15149081282210995836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021093 (A028310 n + 8).toNat

end

end A021182.P15149081282210995836

/-!
# A021184: Expansion of 1/((1-x)*(1-2*x)*(1-6*x)*(1-8*x)).

The programs for A021184, the canonical program `A021184.P17717853491178020863` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021184 has offset 0).

The definition of A021184 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+92x^2-172x^3+96x^4))` (program `A021184.P17717853491178020863`, by `A021184.P17717853491178020863.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021184.P17717853491178020863

`ogf(1/(1-17x+92x^2-172x^3+96x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021184

/-- `ogf(1/(1-17x+92x^2-172x^3+96x^4))` -/
def P17717853491178020863.Spec : Prop :=
  ∀ n, P17717853491178020863.a n = A021184 n

theorem P17717853491178020863.correct : P17717853491178020863.Spec := by
  intro n
  simp only [A021184]

end A021184

/-! ## A021184.P12059021720679907245

`(10*8^(n+3)-21*6^(n+3)+35*2^(n+3)-24)/840`
-/

namespace A021184.P12059021720679907245
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 * 8 ^ (n + 3) : ℤ) - (21 * 6 ^ (n + 3) : ℤ) + (35 * 2 ^ (n + 3) : ℤ) - 24 : ℚ) / 840

end

end A021184.P12059021720679907245

namespace A021184

/-- `(10*8^(n+3)-21*6^(n+3)+35*2^(n+3)-24)/840` -/
def P12059021720679907245.Spec : Prop :=
  ∀ n, P12059021720679907245.a n = (A021184 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12059021720679907245.correct : P12059021720679907245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021184, Nat.add_sub_cancel, A021184.P12059021720679907245.a, A021184.P17717853491178020863.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021184

/-! ## A021184.P15656043087879299913

`∑[A016305(n)]`
-/

namespace A021184.P15656043087879299913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016305 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021184.P15656043087879299913

namespace A021184

/-- `∑[A016305(n)]` -/
def P15656043087879299913.Spec : Prop :=
  ∀ n, P15656043087879299913.a n = A021184 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15656043087879299913.correct : P15656043087879299913.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021184, Nat.add_sub_cancel, A021184.P15656043087879299913.f1, A021184.P15656043087879299913.a, A021184.P17717853491178020863.a, A016305, A016305.P3694826121651103929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 92, -172, 96] [1] [1, -17, 92, -172, 96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 76, -96] [1] [1, -16, 76, -96] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021184

/-! ## A021184.P12753928948197221233

`∑[2^n*A016208(n)]`
-/

namespace A021184.P12753928948197221233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016208 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021184.P12753928948197221233

namespace A021184

/-- `∑[2^n*A016208(n)]` -/
def P12753928948197221233.Spec : Prop :=
  ∀ n, P12753928948197221233.a n = A021184 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12753928948197221233.correct : P12753928948197221233.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021184] [A021184.P12753928948197221233.f1, A021184.P12753928948197221233.a, A021184.P17717853491178020863.a] [A016208, A016208.P12265354449877673901.a]

end A021184

/-! ## A021184.P17510448940782082076

`A016243(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021184.P17510448940782082076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016243 n + 2 * a (n - 1)

end

end A021184.P17510448940782082076

namespace A021184

/-- `A016243(n)+2*a(n-1)` -/
def P17510448940782082076.Spec : Prop :=
  ∀ n, P17510448940782082076.a n = A021184 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17510448940782082076.correct : P17510448940782082076.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021184] [A021184.P17510448940782082076.a, A021184.P17717853491178020863.a] [A016243, A016243.P14256844032546154914.a]

end A021184

/-! ## A021184.P11008304055718014504

`A016200(n)+9*a(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A021184.P11008304055718014504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016200 n + 9 * a (n - 1) - a (n - 1)

end

end A021184.P11008304055718014504

namespace A021184

/-- `A016200(n)+9*a(n-1)-a(n-1)` -/
def P11008304055718014504.Spec : Prop :=
  ∀ n, P11008304055718014504.a n = A021184 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11008304055718014504.correct : P11008304055718014504.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021184] [A021184.P11008304055718014504.a, A021184.P17717853491178020863.a] [A016200, A016200.P6171531235258922616.a]

end A021184

/-!
# A021186: Decimal expansion of 1/182.

The programs for A021186, the canonical program `A021186.P7973352669346027` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021186 has offset 0).

The definition of A021186 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021186.anchor (n : ℕ) : A021186 n = ((10 ^ (n + 1) / 182 % 10 : ℕ) : ℤ)` in `Proof.A021.A021186`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021186.P7973352669346027

`9-a(n-3)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021186

/-- `9-a(n-3)` -/
def P7973352669346027.Spec : Prop :=
  ∀ n, P7973352669346027.a n = A021186 n

theorem P7973352669346027.correct : P7973352669346027.Spec := by
  intro n
  simp only [A021186]

end A021186

/-!
# A021189: Decimal expansion of 1/185.

The programs for A021189, the canonical program `A021189.P12990513210301284531` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021189 has offset 0).

The definition of A021189 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021189.anchor (n : ℕ) : A021189 n = ((10 ^ (n + 1) / 185 % 10 : ℕ) : ℤ)` in `Proof.A021.A021189`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021189.P12990513210301284531

`a(n-3)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=4`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021189

/-- `a(n-3)` -/
def P12990513210301284531.Spec : Prop :=
  ∀ n, (P12990513210301284531.a n : ℤ) = A021189 n

theorem P12990513210301284531.correct : P12990513210301284531.Spec := by
  intro n
  simp only [A021189]

end A021189

/-!
# A021193: Decimal expansion of 1/189.

The programs for A021193, the canonical program `A021193.P522082127870387411` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021193 has offset 0).

The definition of A021193 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021193.anchor (n : ℕ) : A021193 n = ((10 ^ (n + 1) / 189 % 10 : ℕ) : ℤ)` in `Proof.A021.A021193`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021193.P522082127870387411

`a(n-6)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=2, a(4)=9, a(5)=1`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021193

/-- `a(n-6)` -/
def P522082127870387411.Spec : Prop :=
  ∀ n, (P522082127870387411.a n : ℤ) = A021193 n

theorem P522082127870387411.correct : P522082127870387411.Spec := by
  intro n
  simp only [A021193]

end A021193

/-!
# A021194: Expansion of 1/((1-x)*(1-2*x)*(1-6*x)*(1-9*x)).

The programs for A021194, the canonical program `A021194.P16034336651775927824` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021194 has offset 0).

The definition of A021194 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+101x^2-192x^3+108x^4))` (program `A021194.P16034336651775927824`, by `A021194.P16034336651775927824.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021194.P16034336651775927824

`ogf(1/(1-18x+101x^2-192x^3+108x^4))`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021194

/-- `ogf(1/(1-18x+101x^2-192x^3+108x^4))` -/
def P16034336651775927824.Spec : Prop :=
  ∀ n, P16034336651775927824.a n = A021194 n

theorem P16034336651775927824.correct : P16034336651775927824.Spec := by
  intro n
  simp only [A021194]

end A021194

/-! ## A021194.P11212070926629959612

`(5*9^(n+3)-14*6^(n+3)+30*2^(n+3)-21)/840`
-/

namespace A021194.P11212070926629959612
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 9 ^ (n + 3) : ℤ) - (14 * 6 ^ (n + 3) : ℤ) + (30 * 2 ^ (n + 3) : ℤ) - 21 : ℚ) / 840

end

end A021194.P11212070926629959612

namespace A021194

/-- `(5*9^(n+3)-14*6^(n+3)+30*2^(n+3)-21)/840` -/
def P11212070926629959612.Spec : Prop :=
  ∀ n, P11212070926629959612.a n = (A021194 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11212070926629959612.correct : P11212070926629959612.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021194, Nat.add_sub_cancel, A021194.P11212070926629959612.a, A021194.P16034336651775927824.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A021194

/-! ## A021194.P1044062209075358400

`∑[A016306(n)]`
-/

namespace A021194.P1044062209075358400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016306 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A021194.P1044062209075358400

namespace A021194

/-- `∑[A016306(n)]` -/
def P1044062209075358400.Spec : Prop :=
  ∀ n, P1044062209075358400.a n = A021194 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1044062209075358400.correct : P1044062209075358400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021194, Nat.add_sub_cancel, A021194.P1044062209075358400.f1, A021194.P1044062209075358400.a, A021194.P16034336651775927824.a, A016306, A016306.P14595320327137861710.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 101, -192, 108] [1] [1, -18, 101, -192, 108] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 84, -108] [1] [1, -17, 84, -108] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021194

/-! ## A021194.P9133721462169550126

`A016244(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A021194.P9133721462169550126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016244 n + 2 * a (n - 1)

end

end A021194.P9133721462169550126

namespace A021194

/-- `A016244(n)+2*a(n-1)` -/
def P9133721462169550126.Spec : Prop :=
  ∀ n, P9133721462169550126.a n = A021194 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9133721462169550126.correct : P9133721462169550126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021194] [A021194.P9133721462169550126.a, A021194.P16034336651775927824.a] [A016244, A016244.P1915842618435308891.a]

end A021194

/-! ## A021194.P6517859790735520695

`A016200(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A021194.P6517859790735520695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016200 n + 9 * a (n - 1)

end

end A021194.P6517859790735520695

namespace A021194

/-- `A016200(n)+9*a(n-1)` -/
def P6517859790735520695.Spec : Prop :=
  ∀ n, P6517859790735520695.a n = A021194 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6517859790735520695.correct : P6517859790735520695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A021194] [A021194.P6517859790735520695.a, A021194.P16034336651775927824.a] [A016200, A016200.P6171531235258922616.a]

end A021194

/-! ## A021194.P18036394377494911946

`2*A021048(n)-A021029(n)`
-/

namespace A021194.P18036394377494911946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021048 n - A021029 n

end

end A021194.P18036394377494911946

namespace A021194

/-- `2*A021048(n)-A021029(n)` -/
def P18036394377494911946.Spec : Prop :=
  ∀ n, P18036394377494911946.a n = A021194 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18036394377494911946.correct : P18036394377494911946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021194, Nat.add_sub_cancel, A021194.P18036394377494911946.a, A021194.P16034336651775927824.a, A021029, A021029.P17291718932762861534.a, A021048, A021048.P10855668712314099658.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -12, 47, -72, 36] [1, -30, 364, -2322, 8491, -18240, 22536, -14688, 3888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -15, 65, -105, 54] [1, -15, 74, -132, 72] [1, -30, 364, -2322, 8491, -18240, 22536, -14688, 3888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -12, 47, -72, 36] [1, -18, 101, -192, 108] [1, -30, 364, -2322, 8491, -18240, 22536, -14688, 3888] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021194

/-! ## A021194.P16113047874501443796

`2*A021294(n)-A028000(n)`
-/

namespace A021194.P16113047874501443796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021294 n - A028000 n

end

end A021194.P16113047874501443796

namespace A021194

/-- `2*A021294(n)-A028000(n)` -/
def P16113047874501443796.Spec : Prop :=
  ∀ n, P16113047874501443796.a n = A021194 n

end A021194

/-! ## A021194.P13417756443198937682

`2*A021214(n)-A021304(n)`
-/

namespace A021194.P13417756443198937682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A021214 n - A021304 n

end

end A021194.P13417756443198937682

namespace A021194

/-- `2*A021214(n)-A021304(n)` -/
def P13417756443198937682.Spec : Prop :=
  ∀ n, P13417756443198937682.a n = A021194 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13417756443198937682.correct : P13417756443198937682.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021194, Nat.add_sub_cancel, A021194.P13417756443198937682.a, A021194.P16034336651775927824.a, A021214, A021214.P6466897203467107416.a, A021304, A021304.P4544040288360977447.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -18, 101, -192, 108] [1, -21, 128, -252, 144] [1, -39, 607, -4869, 21748, -54888, 76752, -54864, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -24, 173, -366, 216] [1, -15, 74, -132, 72] [1, -39, 607, -4869, 21748, -54888, 76752, -54864, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, -21, 128, -252, 144] [1, -18, 101, -192, 108] [1, -39, 607, -4869, 21748, -54888, 76752, -54864, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A021194

/-!
# A021196: Decimal expansion of 1/192.

The programs for A021196, the canonical program `A021196.P830391857349579451` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021196 has offset 0).

The definition of A021196 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021196.anchor (n : ℕ) : A021196 n = ((10 ^ (n + 1) / 192 % 10 : ℕ) : ℤ)` in `Proof.A021.A021196`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021196.P4163756397996071973

`ogf((5x^2-3x^3-2x^4+8x^5-5x^6)/(1-x))`
-/

namespace A021196.P4163756397996071973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 5, -3, -2, 8, -5] [1, -1] n

end

end A021196.P4163756397996071973

namespace A021196

/-- `ogf((5x^2-3x^3-2x^4+8x^5-5x^6)/(1-x))` -/
def P4163756397996071973.Spec : Prop :=
  ∀ n, P4163756397996071973.a n = A021196 n

/-- Found by the tactic `generating_function`. -/
theorem P4163756397996071973.correct : P4163756397996071973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A021196, Nat.add_sub_cancel, A021196.P4163756397996071973.a, A021196.P830391857349579451.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 7) _ _ (by simp)]
        simp only [show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A021196

/-! ## A021196.P830391857349579451

`a(n-1)` with `a(0)=0, a(1)=0, a(2)=5, a(3)=2, a(4)=0, a(5)=8, a(6)=3`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021196

/-- `a(n-1)` -/
def P830391857349579451.Spec : Prop :=
  ∀ n, (P830391857349579451.a n : ℤ) = A021196 n

theorem P830391857349579451.correct : P830391857349579451.Spec := by
  intro n
  simp only [A021196]

end A021196

/-!
# A021199: Decimal expansion of 1/195.

The programs for A021199, the canonical program `A021199.P10756791010868104540` is in `Seq.B000.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A021199 has offset 0).

The definition of A021199 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A021199.anchor (n : ℕ) : A021199 n = ((10 ^ (n + 1) / 195 % 10 : ℕ) : ℤ)` in `Proof.A021.A021199`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A021199.P10756791010868104540

`9-(a(n-2)+a(n-4))` with `a(0)=0, a(1)=0, a(2)=5, a(3)=1, a(4)=2`

The canonical program, it is in `Seq.B000.C005`.
-/

namespace A021199

/-- `9-(a(n-2)+a(n-4))` -/
def P10756791010868104540.Spec : Prop :=
  ∀ n, P10756791010868104540.a n = A021199 n

theorem P10756791010868104540.correct : P10756791010868104540.Spec := by
  intro n
  simp only [A021199]

end A021199

