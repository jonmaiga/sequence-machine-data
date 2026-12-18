import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C005
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C022
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C040
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C008
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C011
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A011117: Triangle of numbers S(x,y) = number of lattice paths from (0,0) to (x,y) that use step set { (0,1), (1,0), (2,0), (3,0), ....} and never pass below y = x.

The programs for A011117, the canonical program `A011117.P17481865900931100884` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011117 has offset 0).

The definition of A011117 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A011117.P17481865900931100884

`2*T(n,k-1)+T(n-1,k)-T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011117

/-- `2*T(n,k-1)+T(n-1,k)-T(n-1,k-1)` -/
def P17481865900931100884.Spec : Prop :=
  ∀ n, P17481865900931100884.a n = A011117 n

theorem P17481865900931100884.correct : P17481865900931100884.Spec := by
  intro n
  simp only [A011117]

end A011117

/-! ## A011117.P16195269567603650274

`T(n-1,k)+2*T(row(n), col(n)-1)-T(n-1,k-1)` with `a(0)=1`
-/

namespace A011117.P16195269567603650274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n + 2 * SequenceMachineLib.triAt a (SequenceMachineLib.triRow n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - 1) - SequenceMachineLib.triUpLeft a n

end

end A011117.P16195269567603650274

namespace A011117

/-- `T(n-1,k)+2*T(row(n), col(n)-1)-T(n-1,k-1)` -/
def P16195269567603650274.Spec : Prop :=
  ∀ n, P16195269567603650274.a n = A011117 n

end A011117

/-! ## A011117.P14271081491758160494

`A104219(∑[char[∑[n]]]²-(n+1))`
-/

namespace A011117.P14271081491758160494
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104219 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - (n + 1))

end

end A011117.P14271081491758160494

namespace A011117

/-- `A104219(∑[char[∑[n]]]²-(n+1))` -/
def P14271081491758160494.Spec : Prop :=
  ∀ n, P14271081491758160494.a n = A011117 n

end A011117

/-!
# A011185: A B_2 sequence: a(n) = least value such that sequence increases and pairwise sums of distinct elements are all distinct.

The programs for A011185, there is no canonical definition to state claims against.
-/

/-! ## A011185.P206575548360560039

`A010672(n)+1`
-/

namespace A011185.P206575548360560039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010672 n + 1

end

end A011185.P206575548360560039

/-! ## A011185.P11715240559772419096

`n-(A023443(n)-A010672(n))`
-/

namespace A011185.P11715240559772419096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A023443 n - A010672 n)

end

end A011185.P11715240559772419096

/-! ## A011185.P7352269180219369183

`A005408(n)-(2*n-A010672(n))`
-/

namespace A011185.P7352269180219369183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n - ((2 * n : ℤ) - A010672 n)

end

end A011185.P7352269180219369183

/-! ## A011185.P5120901449800422089

`A010697(n)-(A010687(n)-A010672(n))`
-/

namespace A011185.P5120901449800422089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010697 n - (A010687 n - A010672 n)

end

end A011185.P5120901449800422089

/-! ## A011185.P6888245885051700434

`A209387(n)-(A209386(n)-A010672(n))`
-/

namespace A011185.P6888245885051700434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209387 n - (A209386 n - A010672 n)

end

end A011185.P6888245885051700434

/-! ## A011185.P7879484653212597419

`A005282(1+n)-A133097(n+1)`
-/

namespace A011185.P7879484653212597419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005282 (1 + n) - A133097 (n + 1)

end

end A011185.P7879484653212597419

/-! ## A011185.P5779934525586099217

`A025582(n+1)+1-A133097(n+1)`
-/

namespace A011185.P5779934525586099217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025582 (n + 1) + (1 - A133097 (n + 1))

end

end A011185.P5779934525586099217

/-! ## A011185.P14877262735115540308

`A080432(n+1)/2`
-/

namespace A011185.P14877262735115540308
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A080432 (n + 1) : ℚ) / 2

end

end A011185.P14877262735115540308

/-! ## A011185.P6505284666716296146

`ceil(A080430(n+1)/2)`
-/

namespace A011185.P6505284666716296146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A080430 (n + 1) : ℚ) / 2⌉

end

end A011185.P6505284666716296146

/-! ## A011185.P2536720828857881854

`∑[A101274(A028310(n))]-A133097(n+1)`
-/

namespace A011185.P2536720828857881854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101274 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A133097 (n + 1)

end

end A011185.P2536720828857881854

/-!
# A011195: a(n) = n*(n+1)*(2*n+1)*(3*n+1)/6.

The programs for A011195, the canonical program `A011195.P7777600683628308277` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011195 has offset 0).

The definition of A011195 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)*(2*n+1)*(3*n+1)/6` (program `A011195.P15706556099333109268`, by `A011195.P15706556099333109268.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011195.P8498276875472454999

`ogf((4x+15x^2+5x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A011195.P8498276875472454999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, 15, 5] [1, -5, 10, -10, 5, -1] n

end

end A011195.P8498276875472454999

namespace A011195

/-- `ogf((4x+15x^2+5x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P8498276875472454999.Spec : Prop :=
  ∀ n, P8498276875472454999.a n = A011195 n

/-- Found by the tactic `generating_function`. -/
theorem P8498276875472454999.correct : P8498276875472454999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011195, Nat.add_sub_cancel, A011195.P8498276875472454999.a, A011195.P7777600683628308277.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A011195

/-! ## A011195.P15706556099333109268

`n*(n+1)*(2*n+1)*(3*n+1)/6`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A011195.P15706556099333109268
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n + 1) * (2 * n + 1) * (3 * n + 1) : ℚ) / 6

end

end A011195.P15706556099333109268

namespace A011195

/-- `n*(n+1)*(2*n+1)*(3*n+1)/6` -/
def P15706556099333109268.Spec : Prop :=
  ∀ n, P15706556099333109268.a n = (A011195 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15706556099333109268.correct : P15706556099333109268.Spec := by
  intro n
  simp only [A011195, Nat.add_sub_cancel, A011195.P15706556099333109268.a, A011195.P7777600683628308277.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A011195

/-! ## A011195.P16143690031134860026

`∑[2*n]²-∑[C(n, 2)]`
-/

namespace A011195.P16143690031134860026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

end

end A011195.P16143690031134860026

namespace A011195

/-- `∑[2*n]²-∑[C(n, 2)]` -/
def P16143690031134860026.Spec : Prop :=
  ∀ n, P16143690031134860026.a n = A011195 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16143690031134860026.correct : P16143690031134860026.Spec := by
  sequence_tactic Tactics.keepers_merged [A011195] [A011195.P16143690031134860026.f1, A011195.P16143690031134860026.f2, A011195.P16143690031134860026.a, A011195.P7777600683628308277.a] []

end A011195

/-! ## A011195.P7777600683628308277

`(n²+n)²-C(n+1, 3)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011195

/-- `(n²+n)²-C(n+1, 3)` -/
def P7777600683628308277.Spec : Prop :=
  ∀ n, P7777600683628308277.a n = A011195 n

theorem P7777600683628308277.correct : P7777600683628308277.Spec := by
  intro n
  simp only [A011195]

end A011195

/-! ## A011195.P14777953404377223866

`(3*n+1)*or(∑[n²], char[1])`
-/

namespace A011195.P14777953404377223866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 1) * Nat.lor (∑ j ∈ Finset.range (n + 1), f1 j) (if ∃ j, f2 j = n then 1 else 0)

end

end A011195.P14777953404377223866

namespace A011195

/-- `(3*n+1)*or(∑[n²], char[1])` -/
def P14777953404377223866.Spec : Prop :=
  ∀ n, (P14777953404377223866.a n : ℤ) = A011195 n

end A011195

/-! ## A011195.P450758407772031283

`A215646(n)+n²²`
-/

namespace A011195.P450758407772031283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215646 n + ((n ^ 2) ^ 2 : ℤ)

end

end A011195.P450758407772031283

namespace A011195

/-- `A215646(n)+n²²` -/
def P450758407772031283.Spec : Prop :=
  ∀ n, P450758407772031283.a n = A011195 n

/-- Found by the tactic `unfold_references`. -/
theorem P450758407772031283.correct : P450758407772031283.Spec := by
  intro n
  simp only [A011195, Nat.add_sub_cancel, A011195.P450758407772031283.a, A011195.P7777600683628308277.a, A215646, A215646.P9053808352572474404.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A011195

/-! ## A011195.P18260913054798964588

`∑[n²]*A016777(n)`
-/

namespace A011195.P18260913054798964588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A016777 n

end

end A011195.P18260913054798964588

namespace A011195

/-- `∑[n²]*A016777(n)` -/
def P18260913054798964588.Spec : Prop :=
  ∀ n, P18260913054798964588.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18260913054798964588.correct : P18260913054798964588.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P18260913054798964588.f1, A011195.P18260913054798964588.a, A011195.P7777600683628308277.a] [A016777, A016777.P9931792138852554157.a]

end A011195

/-! ## A011195.P9549433771365500346

`A219086(n)-∑[∑[n]]`
-/

namespace A011195.P9549433771365500346
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219086 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A011195.P9549433771365500346

namespace A011195

/-- `A219086(n)-∑[∑[n]]` -/
def P9549433771365500346.Spec : Prop :=
  ∀ n, P9549433771365500346.a n = A011195 n

end A011195

/-! ## A011195.P10314163672274771313

`∑[A317297(n+1)-∑[n]]`
-/

namespace A011195.P10314163672274771313
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317297 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011195.P10314163672274771313

namespace A011195

/-- `∑[A317297(n+1)-∑[n]]` -/
def P10314163672274771313.Spec : Prop :=
  ∀ n, P10314163672274771313.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10314163672274771313.correct : P10314163672274771313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P10314163672274771313.f2, A011195.P10314163672274771313.f1, A011195.P10314163672274771313.a, A011195.P7777600683628308277.a] [A317297, A317297.P8241889574889995076.a]

end A011195

/-! ## A011195.P7519456303216010127

`(n+1)²²-A100183(n+1)`
-/

namespace A011195.P7519456303216010127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) ^ 2) ^ 2 : ℤ) - A100183 (n + 1)

end

end A011195.P7519456303216010127

namespace A011195

/-- `(n+1)²²-A100183(n+1)` -/
def P7519456303216010127.Spec : Prop :=
  ∀ n, P7519456303216010127.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7519456303216010127.correct : P7519456303216010127.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P7519456303216010127.a, A011195.P7777600683628308277.a] [A100183, A100183.P10446977293558307655.a]

end A011195

/-! ## A011195.P3778580061931144615

`A100019(n)+A004068(n)`
-/

namespace A011195.P3778580061931144615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100019 n + A004068 n

end

end A011195.P3778580061931144615

namespace A011195

/-- `A100019(n)+A004068(n)` -/
def P3778580061931144615.Spec : Prop :=
  ∀ n, P3778580061931144615.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3778580061931144615.correct : P3778580061931144615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P3778580061931144615.a, A011195.P7777600683628308277.a] [A004068, A004068.P10357954129654491446.a, A100019, A100019.P10475415265072854522.a]

end A011195

/-! ## A011195.P15324547833826246072

`A072025(n)-A143058(n)`
-/

namespace A011195.P15324547833826246072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072025 n - A143058 n

end

end A011195.P15324547833826246072

namespace A011195

/-- `A072025(n)-A143058(n)` -/
def P15324547833826246072.Spec : Prop :=
  ∀ n, P15324547833826246072.a n = A011195 n

end A011195

/-! ## A011195.P15243569632988419503

`A085540(n)-A304993(n)`
-/

namespace A011195.P15243569632988419503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085540 n - A304993 n

end

end A011195.P15243569632988419503

namespace A011195

/-- `A085540(n)-A304993(n)` -/
def P15243569632988419503.Spec : Prop :=
  ∀ n, P15243569632988419503.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15243569632988419503.correct : P15243569632988419503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P15243569632988419503.a, A011195.P7777600683628308277.a] [A085540, A085540.P1594090999451982572.a, A304993, A304993.P13883220675694656387.a]

end A011195

/-! ## A011195.P11988745513045908912

`A257602(n)-A145126(n)`
-/

namespace A011195.P11988745513045908912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257602 n - A145126 n

end

end A011195.P11988745513045908912

namespace A011195

/-- `A257602(n)-A145126(n)` -/
def P11988745513045908912.Spec : Prop :=
  ∀ n, P11988745513045908912.a n = A011195 n

end A011195

/-! ## A011195.P7151075664743511406

`A304993(n)+A035291(n+1)`
-/

namespace A011195.P7151075664743511406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304993 n + A035291 (n + 1)

end

end A011195.P7151075664743511406

namespace A011195

/-- `A304993(n)+A035291(n+1)` -/
def P7151075664743511406.Spec : Prop :=
  ∀ n, P7151075664743511406.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7151075664743511406.correct : P7151075664743511406.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P7151075664743511406.a, A011195.P7777600683628308277.a] [A035291, A035291.P57266399188627660.a, A304993, A304993.P13883220675694656387.a]

end A011195

/-! ## A011195.P5587435912074126741

`A213827(n)+A153978(n+1)`
-/

namespace A011195.P5587435912074126741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213827 n + A153978 (n + 1)

end

end A011195.P5587435912074126741

namespace A011195

/-- `A213827(n)+A153978(n+1)` -/
def P5587435912074126741.Spec : Prop :=
  ∀ n, P5587435912074126741.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5587435912074126741.correct : P5587435912074126741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P5587435912074126741.a, A011195.P7777600683628308277.a] [A153978, A153978.P2323084902358907282.a, A213827, A213827.P14983845105146377065.a]

end A011195

/-! ## A011195.P1305805863072898691

`A035288(n+1)-A162148(n)`
-/

namespace A011195.P1305805863072898691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035288 (n + 1) - A162148 n

end

end A011195.P1305805863072898691

namespace A011195

/-- `A035288(n+1)-A162148(n)` -/
def P1305805863072898691.Spec : Prop :=
  ∀ n, P1305805863072898691.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1305805863072898691.correct : P1305805863072898691.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P1305805863072898691.a, A011195.P7777600683628308277.a] [A035288, A035288.P6990566060333130540.a, A162148, A162148.P5430377255311413739.a]

end A011195

/-! ## A011195.P5466773047195407820

`A292057(n+1)-A006002(n)`
-/

namespace A011195.P5466773047195407820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292057 (n + 1) - A006002 n

end

end A011195.P5466773047195407820

namespace A011195

/-- `A292057(n+1)-A006002(n)` -/
def P5466773047195407820.Spec : Prop :=
  ∀ n, P5466773047195407820.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5466773047195407820.correct : P5466773047195407820.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P5466773047195407820.a, A011195.P7777600683628308277.a] [A006002, A006002.P5274110491547706922.a, A292057, A292057.P12736380069118471021.a]

end A011195

/-! ## A011195.P12168146221151874028

`A165563(n)-A180415(n+1)`
-/

namespace A011195.P12168146221151874028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165563 n - A180415 (n + 1)

end

end A011195.P12168146221151874028

namespace A011195

/-- `A165563(n)-A180415(n+1)` -/
def P12168146221151874028.Spec : Prop :=
  ∀ n, P12168146221151874028.a n = A011195 n

/-- Found by the tactic `unfold_references`. -/
theorem P12168146221151874028.correct : P12168146221151874028.Spec := by
  intro n
  simp only [A011195, Nat.add_sub_cancel, A011195.P12168146221151874028.a, A011195.P7777600683628308277.a, A165563, A165563.P4429587067576573213.a, A180415, A180415.P13856507457389901301.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A011195

/-! ## A011195.P4289687778870730936

`A000330(n)+n*A059270(n)`
-/

namespace A011195.P4289687778870730936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n + (n : ℤ) * A059270 n

end

end A011195.P4289687778870730936

namespace A011195

/-- `A000330(n)+n*A059270(n)` -/
def P4289687778870730936.Spec : Prop :=
  ∀ n, P4289687778870730936.a n = A011195 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4289687778870730936.correct : P4289687778870730936.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011195] [A011195.P4289687778870730936.a, A011195.P7777600683628308277.a] [A000330, A000330.P6574240937923917945.a, A059270, A059270.P10030755250085824300.a]

end A011195

/-!
# A011197: a(n) = n*(n+1)*(2*n+1)*(3*n+1)*(4*n+1)/6.

The programs for A011197, the canonical program `A011197.P18107115798433356274` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011197 has offset 0).

The definition of A011197 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A011197.anchor (n : ℕ) : (A011197 n : ℚ) = (n * (n + 1) * (2 * n + 1) * (3 * n + 1) * (4 * n + 1) : ℚ) / 6` in `Proof.A011.A011197`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011197.P11129167002225906693

`ogf((20x+195x^2+230x^3+35x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A011197.P11129167002225906693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 20, 195, 230, 35] [1, -6, 15, -20, 15, -6, 1] n

end

end A011197.P11129167002225906693

namespace A011197

/-- `ogf((20x+195x^2+230x^3+35x^4)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P11129167002225906693.Spec : Prop :=
  ∀ n, P11129167002225906693.a n = A011197 n

end A011197

/-! ## A011197.P18107115798433356274

`n*(n+1)*(2*n+1)*(3*n+1)*(4*n+1)/6`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011197

/-- `n*(n+1)*(2*n+1)*(3*n+1)*(4*n+1)/6` -/
def P18107115798433356274.Spec : Prop :=
  ∀ n, P18107115798433356274.a n = (A011197 n : ℚ)

end A011197

/-! ## A011197.P11272926387594305318

`5*A094323(n)`
-/

namespace A011197.P11272926387594305318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A094323 n

end

end A011197.P11272926387594305318

namespace A011197

/-- `5*A094323(n)` -/
def P11272926387594305318.Spec : Prop :=
  ∀ n, P11272926387594305318.a n = A011197 n

end A011197

/-! ## A011197.P3487572016524500828

`∑[n²]*A033577(n)`
-/

namespace A011197.P3487572016524500828
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A033577 n

end

end A011197.P3487572016524500828

namespace A011197

/-- `∑[n²]*A033577(n)` -/
def P3487572016524500828.Spec : Prop :=
  ∀ n, P3487572016524500828.a n = A011197 n

end A011197

/-! ## A011197.P11900470464003721154

`A011195(n)*A016813(n)`
-/

namespace A011197.P11900470464003721154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011195 n * A016813 n

end

end A011197.P11900470464003721154

namespace A011197

/-- `A011195(n)*A016813(n)` -/
def P11900470464003721154.Spec : Prop :=
  ∀ n, P11900470464003721154.a n = A011197 n

end A011197

/-! ## A011197.P11363780134165517572

`A011195(n)+A008574(n)*A011195(n)`
-/

namespace A011197.P11363780134165517572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011195 n + A008574 n * A011195 n

end

end A011197.P11363780134165517572

namespace A011197

/-- `A011195(n)+A008574(n)*A011195(n)` -/
def P11363780134165517572.Spec : Prop :=
  ∀ n, P11363780134165517572.a n = A011197 n

end A011197

/-! ## A011197.P8103420270474526587

`A000330(n)*A164576(2*n+1)`
-/

namespace A011197.P8103420270474526587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000330 n * A164576 (2 * n + 1)

end

end A011197.P8103420270474526587

namespace A011197

/-- `A000330(n)*A164576(2*n+1)` -/
def P8103420270474526587.Spec : Prop :=
  ∀ n, P8103420270474526587.a n = A011197 n

end A011197

/-!
# A011199: a(n) = (n+1)*(2*n+1)*(3*n+1).

The programs for A011199, the canonical program `A011199.P5039899721906082050` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A011199 has offset 0).

The definition of A011199 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*(2*n+1)*(3*n+1)` (program `A011199.P5039899721906082050`, by `A011199.P5039899721906082050.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A011199.P198927373003693642

`ogf((1+20x+15x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A011199.P198927373003693642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 20, 15] [1, -4, 6, -4, 1] n

end

end A011199.P198927373003693642

namespace A011199

/-- `ogf((1+20x+15x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P198927373003693642.Spec : Prop :=
  ∀ n, P198927373003693642.a n = A011199 n

/-- Found by the tactic `generating_function`. -/
theorem P198927373003693642.correct : P198927373003693642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A011199, Nat.add_sub_cancel, A011199.P198927373003693642.a, A011199.P5039899721906082050.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A011199

/-! ## A011199.P5039899721906082050

`(n+1)*(2*n+1)*(3*n+1)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A011199

/-- `(n+1)*(2*n+1)*(3*n+1)` -/
def P5039899721906082050.Spec : Prop :=
  ∀ n, (P5039899721906082050.a n : ℤ) = A011199 n

theorem P5039899721906082050.correct : P5039899721906082050.Spec := by
  intro n
  simp only [A011199]

end A011199

/-! ## A011199.P14652254988349249557

`lcm(∑[6*n+1], Δ[n²])`
-/

namespace A011199.P14652254988349249557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A011199.P14652254988349249557

namespace A011199

/-- `lcm(∑[6*n+1], Δ[n²])` -/
def P14652254988349249557.Spec : Prop :=
  ∀ n, (P14652254988349249557.a n : ℤ) = A011199 n

end A011199

/-! ## A011199.P9170798919155608349

`∑[C(6*n+1, 2)+n+1]`
-/

namespace A011199.P9170798919155608349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (6 * n + 1) 2 + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011199.P9170798919155608349

namespace A011199

/-- `∑[C(6*n+1, 2)+n+1]` -/
def P9170798919155608349.Spec : Prop :=
  ∀ n, (P9170798919155608349.a n : ℤ) = A011199 n

end A011199

/-! ## A011199.P14203950041469372604

`∑[6+a(n-1)]*Δ[n²]` with `a(0)=1`
-/

namespace A011199.P14203950041469372604
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 + f1 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A011199.P14203950041469372604

namespace A011199

/-- `∑[6+a(n-1)]*Δ[n²]` -/
def P14203950041469372604.Spec : Prop :=
  ∀ n, P14203950041469372604.a n = A011199 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14203950041469372604.correct : P14203950041469372604.Spec := by
  sequence_tactic Tactics.keepers_merged [A011199] [A011199.P14203950041469372604.f1, A011199.P14203950041469372604.f2, A011199.P14203950041469372604.a, A011199.P5039899721906082050.a] []

end A011199

/-! ## A011199.P13346236591951076716

`(Δ[Δ[C(n², 2)]]-n)*n+1`
-/

namespace A011199.P13346236591951076716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n ^ 2) 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n - (n : ℤ)) * (n : ℤ) + 1

end

end A011199.P13346236591951076716

namespace A011199

/-- `(Δ[Δ[C(n², 2)]]-n)*n+1` -/
def P13346236591951076716.Spec : Prop :=
  ∀ n, P13346236591951076716.a n = A011199 n

/-- Found by the tactic `unfold_references`. -/
theorem P13346236591951076716.correct : P13346236591951076716.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P13346236591951076716.f2, A011199.P13346236591951076716.f1, A011199.P13346236591951076716.a, A011199.P5039899721906082050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A011199

/-! ## A011199.P6621886196005879601

`(1+3*n)*C(2*(n+1), 2)`
-/

namespace A011199.P6621886196005879601
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + 3 * n) * Nat.choose (2 * (n + 1)) 2

end

end A011199.P6621886196005879601

namespace A011199

/-- `(1+3*n)*C(2*(n+1), 2)` -/
def P6621886196005879601.Spec : Prop :=
  ∀ n, (P6621886196005879601.a n : ℤ) = A011199 n

/-- Found by the tactic `unfold_references`. -/
theorem P6621886196005879601.correct : P6621886196005879601.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P6621886196005879601.a, A011199.P5039899721906082050.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A011199

/-! ## A011199.P14097504807144907941

`-((∑[12*n-1]+2)*xor(n, -1))`
-/

namespace A011199.P14097504807144907941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((∑ j ∈ Finset.range (n + 1), f1 j + 2) * Int.xor (n : ℤ) (-1))

end

end A011199.P14097504807144907941

namespace A011199

/-- `-((∑[12*n-1]+2)*xor(n, -1))` -/
def P14097504807144907941.Spec : Prop :=
  ∀ n, P14097504807144907941.a n = A011199 n

end A011199

/-! ## A011199.P1737493572411653404

`(2*n+1)*∑[6+a(n-1)]` with `a(0)=1`
-/

namespace A011199.P1737493572411653404
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  6 + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A011199.P1737493572411653404

namespace A011199

/-- `(2*n+1)*∑[6+a(n-1)]` -/
def P1737493572411653404.Spec : Prop :=
  ∀ n, (P1737493572411653404.a n : ℤ) = A011199 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1737493572411653404.correct : P1737493572411653404.Spec := by
  sequence_tactic Tactics.keepers_merged [A011199] [A011199.P1737493572411653404.f1, A011199.P1737493572411653404.a, A011199.P5039899721906082050.a] []

end A011199

/-! ## A011199.P10466556134002062764

`A062938(n)-n²²`
-/

namespace A011199.P10466556134002062764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062938 n - ((n ^ 2) ^ 2 : ℤ)

end

end A011199.P10466556134002062764

namespace A011199

/-- `A062938(n)-n²²` -/
def P10466556134002062764.Spec : Prop :=
  ∀ n, P10466556134002062764.a n = A011199 n

/-- Found by the tactic `unfold_references`. -/
theorem P10466556134002062764.correct : P10466556134002062764.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P10466556134002062764.a, A011199.P5039899721906082050.a, A062938, A062938.P5210963884579662397.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A011199

/-! ## A011199.P12247605598084768762

`∑[2*A147296(n)+1]`
-/

namespace A011199.P12247605598084768762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A147296 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011199.P12247605598084768762

namespace A011199

/-- `∑[2*A147296(n)+1]` -/
def P12247605598084768762.Spec : Prop :=
  ∀ n, P12247605598084768762.a n = A011199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12247605598084768762.correct : P12247605598084768762.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011199] [A011199.P12247605598084768762.f1, A011199.P12247605598084768762.a, A011199.P5039899721906082050.a] [A147296, A147296.P3605709138452781436.a]

end A011199

/-! ## A011199.P5825902438997305066

`∑[A144314(n)+1+n]`
-/

namespace A011199.P5825902438997305066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144314 n + 1 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011199.P5825902438997305066

namespace A011199

/-- `∑[A144314(n)+1+n]` -/
def P5825902438997305066.Spec : Prop :=
  ∀ n, P5825902438997305066.a n = A011199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5825902438997305066.correct : P5825902438997305066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011199] [A011199.P5825902438997305066.f1, A011199.P5825902438997305066.a, A011199.P5039899721906082050.a] [A144314, A144314.P8498779635623249334.a]

end A011199

/-! ## A011199.P16499463402030178337

`A214092(n+1)+∑[n]`
-/

namespace A011199.P16499463402030178337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214092 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A011199.P16499463402030178337

namespace A011199

/-- `A214092(n+1)+∑[n]` -/
def P16499463402030178337.Spec : Prop :=
  ∀ n, P16499463402030178337.a n = A011199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16499463402030178337.correct : P16499463402030178337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011199] [A011199.P16499463402030178337.f1, A011199.P16499463402030178337.a, A011199.P5039899721906082050.a] [A214092, A214092.P10654078008587182587.a]

end A011199

/-! ## A011199.P17653592153883351650

`∑[A081272(n)-2*n]`
-/

namespace A011199.P17653592153883351650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081272 n - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011199.P17653592153883351650

namespace A011199

/-- `∑[A081272(n)-2*n]` -/
def P17653592153883351650.Spec : Prop :=
  ∀ n, P17653592153883351650.a n = A011199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17653592153883351650.correct : P17653592153883351650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011199] [A011199.P17653592153883351650.f1, A011199.P17653592153883351650.a, A011199.P5039899721906082050.a] [A081272, A081272.P2942107853835122224.a]

end A011199

/-! ## A011199.P9701202222921402498

`A213829(n+1)-(n+1)²`
-/

namespace A011199.P9701202222921402498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213829 (n + 1) - ((n + 1) ^ 2 : ℤ)

end

end A011199.P9701202222921402498

namespace A011199

/-- `A213829(n+1)-(n+1)²` -/
def P9701202222921402498.Spec : Prop :=
  ∀ n, P9701202222921402498.a n = A011199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9701202222921402498.correct : P9701202222921402498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011199] [A011199.P9701202222921402498.a, A011199.P5039899721906082050.a] [A213829, A213829.P6978316186331925681.a]

end A011199

/-! ## A011199.P4001140368248103975

`(A128822(n+1)+n²)/2`
-/

namespace A011199.P4001140368248103975
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A128822 (n + 1) + (n ^ 2 : ℤ) : ℚ) / 2

end

end A011199.P4001140368248103975

namespace A011199

/-- `(A128822(n+1)+n²)/2` -/
def P4001140368248103975.Spec : Prop :=
  ∀ n, P4001140368248103975.a n = (A011199 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4001140368248103975.correct : P4001140368248103975.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P4001140368248103975.a, A011199.P5039899721906082050.a, A128822, A128822.P15181935527699638025.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A011199

/-! ## A011199.P14690330945589226582

`∑[A298037(2*n)-2*n]`
-/

namespace A011199.P14690330945589226582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298037 (2 * n) - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A011199.P14690330945589226582

namespace A011199

/-- `∑[A298037(2*n)-2*n]` -/
def P14690330945589226582.Spec : Prop :=
  ∀ n, P14690330945589226582.a n = A011199 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14690330945589226582.correct : P14690330945589226582.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A011199] [A011199.P14690330945589226582.f1, A011199.P14690330945589226582.a, A011199.P5039899721906082050.a] [A298037, A298037.P14775450017104398403.a]

end A011199

/-! ## A011199.P2416717350184122155

`A139757(n)+A055112(n)`
-/

namespace A011199.P2416717350184122155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139757 n + A055112 n

end

end A011199.P2416717350184122155

namespace A011199

/-- `A139757(n)+A055112(n)` -/
def P2416717350184122155.Spec : Prop :=
  ∀ n, P2416717350184122155.a n = A011199 n

/-- Found by the tactic `unfold_references`. -/
theorem P2416717350184122155.correct : P2416717350184122155.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P2416717350184122155.a, A011199.P5039899721906082050.a, A055112, A055112.P15553195109781773626.a, A139757, A139757.P12680836282204562874.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A011199

/-! ## A011199.P14962260603217980624

`A005904(n)-A084367(n)`
-/

namespace A011199.P14962260603217980624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005904 n - A084367 n

end

end A011199.P14962260603217980624

namespace A011199

/-- `A005904(n)-A084367(n)` -/
def P14962260603217980624.Spec : Prop :=
  ∀ n, P14962260603217980624.a n = A011199 n

/-- Found by the tactic `unfold_references`. -/
theorem P14962260603217980624.correct : P14962260603217980624.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P14962260603217980624.a, A011199.P5039899721906082050.a, A005904, A005904.P6150330656000877991.a, A084367, A084367.P17760541641912809913.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A011199

/-! ## A011199.P5045318957473085017

`A016755(n)-A099721(n)`
-/

namespace A011199.P5045318957473085017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016755 n - A099721 n

end

end A011199.P5045318957473085017

namespace A011199

/-- `A016755(n)-A099721(n)` -/
def P5045318957473085017.Spec : Prop :=
  ∀ n, P5045318957473085017.a n = A011199 n

/-- Found by the tactic `unfold_references`. -/
theorem P5045318957473085017.correct : P5045318957473085017.Spec := by
  intro n
  simp only [A011199, Nat.add_sub_cancel, A011199.P5045318957473085017.a, A011199.P5039899721906082050.a, A016755, A016755.P5941101717872313811.a, A099721, A099721.P13421266014638133477.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A011199

