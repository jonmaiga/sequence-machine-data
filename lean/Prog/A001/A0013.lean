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
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A001300: Number of ways of making change for n cents using coins of 1, 5, 10, 25, 50 cents.

The programs for A001300, the canonical program `A001300.P15797380405414889090` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001300 has offset 0).

The definition of A001300 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001300.P15797380405414889090

`A000064(floor(n/5))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001300

/-- `A000064(floor(n/5))` -/
def P15797380405414889090.Spec : Prop :=
  ∀ n, P15797380405414889090.a n = A001300 n

theorem P15797380405414889090.correct : P15797380405414889090.Spec := by
  intro n
  simp only [A001300]

end A001300

/-! ## A001300.P14144351946147769985

`A001343(2*(n-n%5))`
-/

namespace A001300.P14144351946147769985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001343 (2 * ((n : ℤ) - ((n % 5 : ℕ) : ℤ))).toNat

end

end A001300.P14144351946147769985

namespace A001300

/-- `A001343(2*(n-n%5))` -/
def P14144351946147769985.Spec : Prop :=
  ∀ n, P14144351946147769985.a n = A001300 n

end A001300

/-! ## A001300.P11161705460678628623

`fp[fp[A001343(2*n)]]`
-/

namespace A001300.P11161705460678628623
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001343 (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A001300.P11161705460678628623

namespace A001300

/-- `fp[fp[A001343(2*n)]]` -/
def P11161705460678628623.Spec : Prop :=
  ∀ n, (P11161705460678628623.a n : ℤ) = A001300 n

end A001300

/-! ## A001300.P2153513933976662553

`A057536(n)+A169718(n)-A245574(n)`
-/

namespace A001300.P2153513933976662553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057536 n + (A169718 n - A245574 n)

end

end A001300.P2153513933976662553

namespace A001300

/-- `A057536(n)+A169718(n)-A245574(n)` -/
def P2153513933976662553.Spec : Prop :=
  ∀ n, P2153513933976662553.a n = A001300 n

end A001300

/-!
# A001301: Number of ways of making change for n cents using coins of 1, 2, 5, 10, 25 cents.

The programs for A001301, the canonical program `A001301.P3059956819678304744` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001301 has offset 0).

The definition of A001301 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3821 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001301.P3059956819678304744

`A001299(n)+a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A001301

/-- `A001299(n)+a(n-2)` -/
def P3059956819678304744.Spec : Prop :=
  ∀ n, P3059956819678304744.a n = A001301 n

theorem P3059956819678304744.correct : P3059956819678304744.Spec := by
  intro n
  simp only [A001301]

end A001301

/-! ## A001301.P14168187910345633773

`A001304(floor(n/5))+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001301.P14168187910345633773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A001304 ⌊(n : ℚ) / 5⌋.toNat + a (n - 2)

end

end A001301.P14168187910345633773

namespace A001301

/-- `A001304(floor(n/5))+a(n-2)` -/
def P14168187910345633773.Spec : Prop :=
  ∀ n, P14168187910345633773.a n = A001301 n

end A001301

/-! ## A001301.P10006494269754073535

`∑[A001299(n)-a(A023443(n))]` with `a(0)=1`
-/

namespace A001301.P10006494269754073535
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A001299 n - f1 (A023443 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001301.P10006494269754073535

namespace A001301

/-- `∑[A001299(n)-a(A023443(n))]` -/
def P10006494269754073535.Spec : Prop :=
  ∀ n, P10006494269754073535.a n = A001301 n

end A001301

/-! ## A001301.P9826512433090408167

`A001302(n)-A102683(A306100(n))`
-/

namespace A001301.P9826512433090408167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001302 n - A102683 (A306100 n).toNat

end

end A001301.P9826512433090408167

namespace A001301

/-- `A001302(n)-A102683(A306100(n))` -/
def P9826512433090408167.Spec : Prop :=
  ∀ n, P9826512433090408167.a n = A001301 n

end A001301

/-! ## A001301.P4447574052950385042

`A001302(n)-A185284(A211990(n+1))`
-/

namespace A001301.P4447574052950385042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001302 n - A185284 (A211990 (n + 1)).toNat

end

end A001301.P4447574052950385042

namespace A001301

/-- `A001302(n)-A185284(A211990(n+1))` -/
def P4447574052950385042.Spec : Prop :=
  ∀ n, P4447574052950385042.a n = A001301 n

end A001301

/-!
# A001302: Number of ways of making change for n cents using coins of 1, 2, 5, 10, 25, 50 cents.

The programs for A001302, the canonical program `A001302.P10756465463552222817` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001302 has offset 0).

The definition of A001302 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A001300, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A001302.P10756465463552222817

`∑{#}[floor(n/2), A001300(n-2*#)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A001302

/-- `∑{#}[floor(n/2), A001300(n-2*#)]` -/
def P10756465463552222817.Spec : Prop :=
  ∀ n, P10756465463552222817.a n = A001302 n

theorem P10756465463552222817.correct : P10756465463552222817.Spec := by
  intro n
  simp only [A001302]

end A001302

/-! ## A001302.P14737467050433742912

`A001300(n)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001302.P14737467050433742912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A001300 n + a (n - 2)

end

end A001302.P14737467050433742912

namespace A001302

/-- `A001300(n)+a(n-2)` -/
def P14737467050433742912.Spec : Prop :=
  ∀ n, P14737467050433742912.a n = A001302 n

end A001302

/-! ## A001302.P4952676838012578119

`∑[A001300(n)-a(A023443(n))]` with `a(0)=1`
-/

namespace A001302.P4952676838012578119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A001300 n - f1 (A023443 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001302.P4952676838012578119

namespace A001302

/-- `∑[A001300(n)-a(A023443(n))]` -/
def P4952676838012578119.Spec : Prop :=
  ∀ n, P4952676838012578119.a n = A001302 n

end A001302

/-! ## A001302.P1916507438160730049

`∑[A001300(n)-a(A028310(n)-1)]` with `a(0)=1`
-/

namespace A001302.P1916507438160730049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A001300 n - f1 (A028310 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001302.P1916507438160730049

namespace A001302

/-- `∑[A001300(n)-a(A028310(n)-1)]` -/
def P1916507438160730049.Spec : Prop :=
  ∀ n, P1916507438160730049.a n = A001302 n

end A001302

/-! ## A001302.P1487596896549961072

`A185284(A006257(n))+A001301(n)`
-/

namespace A001302.P1487596896549961072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A006257 n).toNat + A001301 n

end

end A001302.P1487596896549961072

namespace A001302

/-- `A185284(A006257(n))+A001301(n)` -/
def P1487596896549961072.Spec : Prop :=
  ∀ n, P1487596896549961072.a n = A001302 n

end A001302

/-! ## A001302.P10470518994272946668

`A102683(A306100(n))+A001301(n)`
-/

namespace A001302.P10470518994272946668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A306100 n).toNat + A001301 n

end

end A001302.P10470518994272946668

namespace A001302

/-- `A102683(A306100(n))+A001301(n)` -/
def P10470518994272946668.Spec : Prop :=
  ∀ n, P10470518994272946668.a n = A001302 n

end A001302

/-! ## A001302.P2778141852930029088

`A185284(A211990(n+1))+A001301(n)`
-/

namespace A001302.P2778141852930029088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A211990 (n + 1)).toNat + A001301 n

end

end A001302.P2778141852930029088

namespace A001302

/-- `A185284(A211990(n+1))+A001301(n)` -/
def P2778141852930029088.Spec : Prop :=
  ∀ n, P2778141852930029088.a n = A001302 n

end A001302

/-!
# A001303: Stirling numbers of first kind, s(n+3, n), negated.

The programs for A001303, the canonical program `A001303.P6537612790986009647` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001303 has offset 1).

The definition of A001303 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001303.P6537612790986009647

`C(n+4, 4)*C(n+4, 2)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001303

/-- `C(n+4, 4)*C(n+4, 2)` -/
def P6537612790986009647.Spec : Prop :=
  ∀ n, (P6537612790986009647.a n : ℤ) = A001303 (n + 1)

theorem P6537612790986009647.correct : P6537612790986009647.Spec := by
  intro n
  simp only [A001303, Nat.add_sub_cancel]

end A001303

/-! ## A001303.P147887540903531306

`ogf((6+8x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A001303.P147887540903531306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, 8, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A001303.P147887540903531306

namespace A001303

/-- `ogf((6+8x+x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P147887540903531306.Spec : Prop :=
  ∀ n, P147887540903531306.a n = A001303 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P147887540903531306.correct : P147887540903531306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001303, Nat.add_sub_cancel, A001303.P147887540903531306.a, A001303.P6537612790986009647.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 7) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A001303

/-! ## A001303.P15097345045937308802

`(n+4)²/((n+1)²-1)*a(n-1)` with `a(0)=6`
-/

namespace A001303.P15097345045937308802
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [6] fun n a =>
  ((n + 4) ^ 2 : ℚ) / (((n + 1) ^ 2 : ℤ) - 1 : ℚ) * a (n - 1)

end

end A001303.P15097345045937308802

namespace A001303

/-- `(n+4)²/((n+1)²-1)*a(n-1)` -/
def P15097345045937308802.Spec : Prop :=
  ∀ n, P15097345045937308802.a n = (A001303 (n + 1) : ℚ)

end A001303

/-! ## A001303.P15179426764757069600

`(n+1)*(n+2)*(n+3)²*(n+4)²/48`
-/

namespace A001303.P15179426764757069600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) * (n + 3) ^ 2 * (n + 4) ^ 2 : ℚ) / 48

end

end A001303.P15179426764757069600

namespace A001303

/-- `(n+1)*(n+2)*(n+3)²*(n+4)²/48` -/
def P15179426764757069600.Spec : Prop :=
  ∀ n, P15179426764757069600.a n = (A001303 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15179426764757069600.correct : P15179426764757069600.Spec := by
  intro n
  simp only [A001303, Nat.add_sub_cancel, A001303.P15179426764757069600.a, A001303.P6537612790986009647.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001303

/-! ## A001303.P4173295316425998661

`∑[A000914(n+1)*(n+3)]`
-/

namespace A001303.P4173295316425998661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000914 (n + 1) * (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001303.P4173295316425998661

namespace A001303

/-- `∑[A000914(n+1)*(n+3)]` -/
def P4173295316425998661.Spec : Prop :=
  ∀ n, P4173295316425998661.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P11739450723775076362

`(n+3)/2*A027764(n+3)`
-/

namespace A001303.P11739450723775076362
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℚ) / 2 * (A027764 (n + 3) : ℚ)

end

end A001303.P11739450723775076362

namespace A001303

/-- `(n+3)/2*A027764(n+3)` -/
def P11739450723775076362.Spec : Prop :=
  ∀ n, P11739450723775076362.a n = (A001303 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P11739450723775076362.correct : P11739450723775076362.Spec := by
  intro n
  simp only [A001303, Nat.add_sub_cancel, A001303.P11739450723775076362.a, A001303.P6537612790986009647.a, A027764, A027764.P14325653007751828854.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001303

/-! ## A001303.P8476200058725068442

`∑[(n+3)*∑[A006002(n+1)]]`
-/

namespace A001303.P8476200058725068442
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001303.P8476200058725068442

namespace A001303

/-- `∑[(n+3)*∑[A006002(n+1)]]` -/
def P8476200058725068442.Spec : Prop :=
  ∀ n, P8476200058725068442.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P988847586582085997

`A027801(n+1)+∑[∑[∑[n+1]]]`
-/

namespace A001303.P988847586582085997
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027801 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A001303.P988847586582085997

namespace A001303

/-- `A027801(n+1)+∑[∑[∑[n+1]]]` -/
def P988847586582085997.Spec : Prop :=
  ∀ n, P988847586582085997.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P5426879507553418904

`∑[∑[∑[(n+1)*A005891(n+1)]]]`
-/

namespace A001303.P5426879507553418904
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A005891 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001303.P5426879507553418904

namespace A001303

/-- `∑[∑[∑[(n+1)*A005891(n+1)]]]` -/
def P5426879507553418904.Spec : Prop :=
  ∀ n, P5426879507553418904.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P1746989649705876066

`A001249(n+1)-A006542(n+5)`
-/

namespace A001303.P1746989649705876066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001249 (n + 1) - A006542 (n + 5)

end

end A001303.P1746989649705876066

namespace A001303

/-- `A001249(n+1)-A006542(n+5)` -/
def P1746989649705876066.Spec : Prop :=
  ∀ n, P1746989649705876066.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P6609671972936463189

`A027778(n+3)-A027764(n+3)`
-/

namespace A001303.P6609671972936463189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027778 (n + 3) - A027764 (n + 3)

end

end A001303.P6609671972936463189

namespace A001303

/-- `A027778(n+3)-A027764(n+3)` -/
def P6609671972936463189.Spec : Prop :=
  ∀ n, P6609671972936463189.a n = A001303 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6609671972936463189.correct : P6609671972936463189.Spec := by
  intro n
  simp only [A001303, Nat.add_sub_cancel, A001303.P6609671972936463189.a, A001303.P6537612790986009647.a, A027764, A027764.P14325653007751828854.a, A027778, A027778.P605010904864149133.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001303

/-! ## A001303.P1450270782304271555

`A213550(A000124(n))+A027801(n+1)`
-/

namespace A001303.P1450270782304271555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213550 (A000124 n).toNat + A027801 (n + 1)

end

end A001303.P1450270782304271555

namespace A001303

/-- `A213550(A000124(n))+A027801(n+1)` -/
def P1450270782304271555.Spec : Prop :=
  ∀ n, P1450270782304271555.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P13596488799999842723

`A348539(A000217(n+2)+2)`
-/

namespace A001303.P13596488799999842723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348539 (A000217 (n + 2) + 2).toNat

end

end A001303.P13596488799999842723

namespace A001303

/-- `A348539(A000217(n+2)+2)` -/
def P13596488799999842723.Spec : Prop :=
  ∀ n, P13596488799999842723.a n = A001303 (n + 1)

end A001303

/-! ## A001303.P13296681383225664652

`A348539(∑[n+3])`
-/

namespace A001303.P13296681383225664652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A348539 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001303.P13296681383225664652

namespace A001303

/-- `A348539(∑[n+3])` -/
def P13296681383225664652.Spec : Prop :=
  ∀ n, P13296681383225664652.a n = A001303 (n + 1)

end A001303

/-!
# A001304: Expansion of 1/((1-x)^2*(1-x^2)*(1-x^5)).

The programs for A001304, the canonical program `A001304.P3000447044284911168` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001304 has offset 0).

The definition of A001304 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-2x+2x^3-x^4-x^5+2x^6-2x^8+x^9))` (program `A001304.P3000447044284911168`, by `A001304.P3000447044284911168.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001304.P3000447044284911168

`ogf(1/(1-2x+2x^3-x^4-x^5+2x^6-2x^8+x^9))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001304

/-- `ogf(1/(1-2x+2x^3-x^4-x^5+2x^6-2x^8+x^9))` -/
def P3000447044284911168.Spec : Prop :=
  ∀ n, P3000447044284911168.a n = A001304 n

theorem P3000447044284911168.correct : P3000447044284911168.Spec := by
  intro n
  simp only [A001304]

end A001304

/-! ## A001304.P15687345927043035668

`floor((n+8)*(2*n²+11*n+18)/120)`
-/

namespace A001304.P15687345927043035668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n + 8) * (2 * n ^ 2 + 11 * n + 18) : ℚ) / 120⌋

end

end A001304.P15687345927043035668

namespace A001304

/-- `floor((n+8)*(2*n²+11*n+18)/120)` -/
def P15687345927043035668.Spec : Prop :=
  ∀ n, P15687345927043035668.a n = A001304 n

end A001304

/-! ## A001304.P12993921144731883414

`a(n-1)+round((n+4)²/20)` with `a(0)=1`
-/

namespace A001304.P12993921144731883414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + SequenceMachineLib.roundAway (((n + 4) ^ 2 : ℚ) / 20)

end

end A001304.P12993921144731883414

namespace A001304

/-- `a(n-1)+round((n+4)²/20)` -/
def P12993921144731883414.Spec : Prop :=
  ∀ n, P12993921144731883414.a n = A001304 n

end A001304

/-! ## A001304.P17307782314111125912

`∑[A000115(n)]`
-/

namespace A001304.P17307782314111125912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000115 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P17307782314111125912

namespace A001304

/-- `∑[A000115(n)]` -/
def P17307782314111125912.Spec : Prop :=
  ∀ n, P17307782314111125912.a n = A001304 n

end A001304

/-! ## A001304.P8029887396337731986

`A177239(4+n)`
-/

namespace A001304.P8029887396337731986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177239 (4 + n)

end

end A001304.P8029887396337731986

namespace A001304

/-- `A177239(4+n)` -/
def P8029887396337731986.Spec : Prop :=
  ∀ n, P8029887396337731986.a n = A001304 n

end A001304

/-! ## A001304.P9434825705860450918

`A029013(Δ[n²])`
-/

namespace A001304.P9434825705860450918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029013 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A001304.P9434825705860450918

namespace A001304

/-- `A029013(Δ[n²])` -/
def P9434825705860450918.Spec : Prop :=
  ∀ n, P9434825705860450918.a n = A001304 n

end A001304

/-! ## A001304.P10819611836563508592

`∑[∑[A008616(n)]]`
-/

namespace A001304.P10819611836563508592
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P10819611836563508592

namespace A001304

/-- `∑[∑[A008616(n)]]` -/
def P10819611836563508592.Spec : Prop :=
  ∀ n, P10819611836563508592.a n = A001304 n

end A001304

/-! ## A001304.P9210207812178654587

`ceil(A035107(n)/5)`
-/

namespace A001304.P9210207812178654587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A035107 n : ℚ) / 5⌉

end

end A001304.P9210207812178654587

namespace A001304

/-- `ceil(A035107(n)/5)` -/
def P9210207812178654587.Spec : Prop :=
  ∀ n, P9210207812178654587.a n = A001304 n

end A001304

/-! ## A001304.P690394343646504318

`∑[A005868(2*n)]`
-/

namespace A001304.P690394343646504318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005868 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P690394343646504318

namespace A001304

/-- `∑[A005868(2*n)]` -/
def P690394343646504318.Spec : Prop :=
  ∀ n, P690394343646504318.a n = A001304 n

end A001304

/-! ## A001304.P385394344453605320

`∑[A025802(2*n)]`
-/

namespace A001304.P385394344453605320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025802 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P385394344453605320

namespace A001304

/-- `∑[A025802(2*n)]` -/
def P385394344453605320.Spec : Prop :=
  ∀ n, P385394344453605320.a n = A001304 n

end A001304

/-! ## A001304.P10197788006359516859

`∑[∑[A165190(2*n)]]`
-/

namespace A001304.P10197788006359516859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P10197788006359516859

namespace A001304

/-- `∑[∑[A165190(2*n)]]` -/
def P10197788006359516859.Spec : Prop :=
  ∀ n, P10197788006359516859.a n = A001304 n

end A001304

/-! ## A001304.P6039073070550076557

`∑[A025778(2*n+1)]`
-/

namespace A001304.P6039073070550076557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025778 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P6039073070550076557

namespace A001304

/-- `∑[A025778(2*n+1)]` -/
def P6039073070550076557.Spec : Prop :=
  ∀ n, P6039073070550076557.a n = A001304 n

end A001304

/-! ## A001304.P3753351123768154442

`A008732(n)+a(n-2)` with `a(0)=1, a(1)=2`
-/

namespace A001304.P3753351123768154442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A008732 n + a (n - 2)

end

end A001304.P3753351123768154442

namespace A001304

/-- `A008732(n)+a(n-2)` -/
def P3753351123768154442.Spec : Prop :=
  ∀ n, P3753351123768154442.a n = A001304 n

end A001304

/-! ## A001304.P813486430890507474

`A122047(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A001304.P813486430890507474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A122047 (n + 2) - a (n - 1)

end

end A001304.P813486430890507474

namespace A001304

/-- `A122047(n+2)-a(n-1)` -/
def P813486430890507474.Spec : Prop :=
  ∀ n, P813486430890507474.a n = A001304 n

end A001304

/-! ## A001304.P17983890089090681896

`∑[2*A008720(n)]-A008720(n)`
-/

namespace A001304.P17983890089090681896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008720 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008720 n

end

end A001304.P17983890089090681896

namespace A001304

/-- `∑[2*A008720(n)]-A008720(n)` -/
def P17983890089090681896.Spec : Prop :=
  ∀ n, P17983890089090681896.a n = A001304 n

end A001304

/-! ## A001304.P17875774179213483947

`A008669(n)+A008667(2*n+1)`
-/

namespace A001304.P17875774179213483947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008669 n + A008667 (2 * n + 1)

end

end A001304.P17875774179213483947

namespace A001304

/-- `A008669(n)+A008667(2*n+1)` -/
def P17875774179213483947.Spec : Prop :=
  ∀ n, P17875774179213483947.a n = A001304 n

end A001304

/-! ## A001304.P12092307969208592846

`A029204(2*n+1)+A029014(2*n)`
-/

namespace A001304.P12092307969208592846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029204 (2 * n + 1) + A029014 (2 * n)

end

end A001304.P12092307969208592846

namespace A001304

/-- `A029204(2*n+1)+A029014(2*n)` -/
def P12092307969208592846.Spec : Prop :=
  ∀ n, P12092307969208592846.a n = A001304 n

end A001304

/-! ## A001304.P9063448988932742943

`A008669(2*n+1)-∑[∑[A008615(n+1)]]`
-/

namespace A001304.P9063448988932742943
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008615 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008669 (2 * n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P9063448988932742943

namespace A001304

/-- `A008669(2*n+1)-∑[∑[A008615(n+1)]]` -/
def P9063448988932742943.Spec : Prop :=
  ∀ n, P9063448988932742943.a n = A001304 n

end A001304

/-! ## A001304.P8336054353355882751

`∑[A025835(3*n)]`
-/

namespace A001304.P8336054353355882751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025835 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001304.P8336054353355882751

namespace A001304

/-- `∑[A025835(3*n)]` -/
def P8336054353355882751.Spec : Prop :=
  ∀ n, P8336054353355882751.a n = A001304 n

end A001304

/-! ## A001304.P18232772458618739980

`A029146(3*(n+1)+1)`
-/

namespace A001304.P18232772458618739980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029146 (3 * (n + 1) + 1)

end

end A001304.P18232772458618739980

namespace A001304

/-- `A029146(3*(n+1)+1)` -/
def P18232772458618739980.Spec : Prop :=
  ∀ n, P18232772458618739980.a n = A001304 n

end A001304

/-!
# A001305: Expansion of 1/((1-x)^2*(1-x^2)*(1-x^5)*(1-x^10)*(1-x^20)).

The programs for A001305, there is no canonical definition to state claims against.
-/

/-! ## A001305.P10632873988040049262

`A169718(5*n)`
-/

namespace A001305.P10632873988040049262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (5 * n)

end

end A001305.P10632873988040049262

/-! ## A001305.P8153366652316086196

`record[A169718(and(n+1, n))]`
-/

namespace A001305.P8153366652316086196
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (Nat.land (n + 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P8153366652316086196

/-! ## A001305.P9322448412294708474

`record[A169718(n)/(-1)^n]`
-/

namespace A001305.P9322448412294708474
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A169718 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P9322448412294708474

/-! ## A001305.P1833737014141506407

`record[A169718(A191558(n+1))]`
-/

namespace A001305.P1833737014141506407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A191558 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P1833737014141506407

/-! ## A001305.P1742399896970421097

`record[A169718(A302032(n+1))]`
-/

namespace A001305.P1742399896970421097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A302032 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P1742399896970421097

/-! ## A001305.P8360285492069550287

`record[A169718(A000265(n+1)+1)]`
-/

namespace A001305.P8360285492069550287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A000265 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P8360285492069550287

/-! ## A001305.P4331051457295814049

`record[gcd(A169718(n), A324179(n+1))]`
-/

namespace A001305.P4331051457295814049
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A169718 n) (A324179 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P4331051457295814049

/-! ## A001305.P9757469802669343497

`record[A169718(xor(1, n))]`
-/

namespace A001305.P9757469802669343497
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (Nat.xor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P9757469802669343497

/-! ## A001305.P9265335638692623240

`record[A169718((n+1)%6+n)]`
-/

namespace A001305.P9265335638692623240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 ((n + 1) % 6 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P9265335638692623240

/-! ## A001305.P9001759116200719827

`record[A169718(A026741(n))]`
-/

namespace A001305.P9001759116200719827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A026741 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P9001759116200719827

/-! ## A001305.P7483845010556098228

`record[A169718(A266593(n))]`
-/

namespace A001305.P7483845010556098228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A266593 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P7483845010556098228

/-! ## A001305.P13158933306350887575

`record[A169718(A000265(n+1))]`
-/

namespace A001305.P13158933306350887575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A000265 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P13158933306350887575

/-! ## A001305.P690839127653614908

`record[A169718(A038387(n+1))]`
-/

namespace A001305.P690839127653614908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A038387 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P690839127653614908

/-! ## A001305.P1652707717762071094

`record[A169718(A242112(n))]`
-/

namespace A001305.P1652707717762071094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A242112 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P1652707717762071094

/-! ## A001305.P16848857489878320469

`record[A169718(gcd(n, A001343(n)))]`
-/

namespace A001305.P16848857489878320469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (Int.gcd (n : ℤ) (A001343 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P16848857489878320469

/-! ## A001305.P17614340575477875629

`record[A169718(A335354(n+1))]`
-/

namespace A001305.P17614340575477875629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (A335354 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001305.P17614340575477875629

/-!
# A001306: Number of ways of making change for n cents using coins of 1, 5, 10, 20, 50, 100 cents.

The programs for A001306, the canonical program `A001306.P13591141567475542763` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001306 has offset 0).

The definition of A001306 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3830 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001306.P10917673328686702434

`∑[A001343(n)]`
-/

namespace A001306.P10917673328686702434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001343 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001306.P10917673328686702434

namespace A001306

/-- `∑[A001343(n)]` -/
def P10917673328686702434.Spec : Prop :=
  ∀ n, P10917673328686702434.a n = A001306 n

end A001306

/-! ## A001306.P14162900697274141196

`A001307(floor(n/5))`
-/

namespace A001306.P14162900697274141196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001307 ⌊(n : ℚ) / 5⌋.toNat

end

end A001306.P14162900697274141196

namespace A001306

/-- `A001307(floor(n/5))` -/
def P14162900697274141196.Spec : Prop :=
  ∀ n, P14162900697274141196.a n = A001306 n

end A001306

/-! ## A001306.P12382104570970085012

`A001343(n)+a(A023443(n))` with `a(0)=1`
-/

namespace A001306.P12382104570970085012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001343 n + a (A023443 n).toNat

end

end A001306.P12382104570970085012

namespace A001306

/-- `A001343(n)+a(A023443(n))` -/
def P12382104570970085012.Spec : Prop :=
  ∀ n, P12382104570970085012.a n = A001306 n

end A001306

/-! ## A001306.P8992493384392681450

`a(n-1)+A001343(n)%A008778(n)` with `a(0)=1`
-/

namespace A001306.P8992493384392681450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (A001343 n) (A008778 n)

end

end A001306.P8992493384392681450

namespace A001306

/-- `a(n-1)+A001343(n)%A008778(n)` -/
def P8992493384392681450.Spec : Prop :=
  ∀ n, P8992493384392681450.a n = A001306 n

end A001306

/-! ## A001306.P15263958488027517848

`∑[A001300(floor(n/2)+1)*A079998(n)]`
-/

namespace A001306.P15263958488027517848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (⌊(n : ℚ) / 2⌋ + 1).toNat * A079998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001306.P15263958488027517848

namespace A001306

/-- `∑[A001300(floor(n/2)+1)*A079998(n)]` -/
def P15263958488027517848.Spec : Prop :=
  ∀ n, P15263958488027517848.a n = A001306 n

end A001306

/-! ## A001306.P13591141567475542763

`∑[A000064(A059995(n))*A079998(n)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001306

/-- `∑[A000064(A059995(n))*A079998(n)]` -/
def P13591141567475542763.Spec : Prop :=
  ∀ n, P13591141567475542763.a n = A001306 n

theorem P13591141567475542763.correct : P13591141567475542763.Spec := by
  intro n
  simp only [A001306]

end A001306

/-! ## A001306.P6043637671753700320

`A000027(A001343(n)+a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A001306.P6043637671753700320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A000027 (A001343 n + a (n - 1)).toNat

end

end A001306.P6043637671753700320

namespace A001306

/-- `A000027(A001343(n)+a(n-1))` -/
def P6043637671753700320.Spec : Prop :=
  ∀ n, P6043637671753700320.a n = A001306 n

end A001306

/-! ## A001306.P9970576593541192714

`A061579(A061579(a(n-1)))+A001343(n)` with `a(0)=1`
-/

namespace A001306.P9970576593541192714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A061579 (A061579 (a (n - 1)).toNat).toNat + A001343 n

end

end A001306.P9970576593541192714

namespace A001306

/-- `A061579(A061579(a(n-1)))+A001343(n)` -/
def P9970576593541192714.Spec : Prop :=
  ∀ n, P9970576593541192714.a n = A001306 n

end A001306

/-!
# A001307: Expansion of 1/(1-x)^2/(1-x^2)/(1-x^4)/(1-x^10)/(1-x^20).

The programs for A001307, the canonical program `A001307.P15031898288533116587` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001307 has offset 0).

The definition of A001307 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4496 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001307.P15031898288533116587

`∑[A358206(n)]`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A001307

/-- `∑[A358206(n)]` -/
def P15031898288533116587.Spec : Prop :=
  ∀ n, P15031898288533116587.a n = A001307 n

theorem P15031898288533116587.correct : P15031898288533116587.Spec := by
  intro n
  simp only [A001307]

end A001307

/-! ## A001307.P1908479887538393629

`∑[A000064(floor(n/2))]`
-/

namespace A001307.P1908479887538393629
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000064 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P1908479887538393629

namespace A001307

/-- `∑[A000064(floor(n/2))]` -/
def P1908479887538393629.Spec : Prop :=
  ∀ n, P1908479887538393629.a n = A001307 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1908479887538393629.correct : P1908479887538393629.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001307] [A001307.P1908479887538393629.f1, A001307.P1908479887538393629.a, A001307.P15031898288533116587.f1, A001307.P15031898288533116587.a] []

end A001307

/-! ## A001307.P3131073417721723410

`∑[A001300(∑[gcd(2, n)²]-4)]`
-/

namespace A001307.P3131073417721723410
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (∑ j ∈ Finset.range (n + 1), f2 j - 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P3131073417721723410

namespace A001307

/-- `∑[A001300(∑[gcd(2, n)²]-4)]` -/
def P3131073417721723410.Spec : Prop :=
  ∀ n, P3131073417721723410.a n = A001307 n

end A001307

/-! ## A001307.P7128427703751289936

`∑[A001300(A110654(n)+A005843(n))]`
-/

namespace A001307.P7128427703751289936
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (A110654 n + A005843 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P7128427703751289936

namespace A001307

/-- `∑[A001300(A110654(n)+A005843(n))]` -/
def P7128427703751289936.Spec : Prop :=
  ∀ n, P7128427703751289936.a n = A001307 n

end A001307

/-! ## A001307.P5039836558993990249

`∑[A001300(∑[gcd(6, n)]-3)]`
-/

namespace A001307.P5039836558993990249
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 6 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (∑ j ∈ Finset.range (n + 1), f2 j - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P5039836558993990249

namespace A001307

/-- `∑[A001300(∑[gcd(6, n)]-3)]` -/
def P5039836558993990249.Spec : Prop :=
  ∀ n, P5039836558993990249.a n = A001307 n

end A001307

/-! ## A001307.P5297804035016929288

`∑[A001300(A047216(n+1))]`
-/

namespace A001307.P5297804035016929288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (A047216 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P5297804035016929288

namespace A001307

/-- `∑[A001300(A047216(n+1))]` -/
def P5297804035016929288.Spec : Prop :=
  ∀ n, P5297804035016929288.a n = A001307 n

end A001307

/-! ## A001307.P610923697640562959

`∑[A001300(2*A047201(n+1))]`
-/

namespace A001307.P610923697640562959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (2 * A047201 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P610923697640562959

namespace A001307

/-- `∑[A001300(2*A047201(n+1))]` -/
def P610923697640562959.Spec : Prop :=
  ∀ n, P610923697640562959.a n = A001307 n

end A001307

/-! ## A001307.P8160255534271606391

`∑[A001300(A028242(n)+2*n)]`
-/

namespace A001307.P8160255534271606391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (A028242 n + (2 * n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P8160255534271606391

namespace A001307

/-- `∑[A001300(A028242(n)+2*n)]` -/
def P8160255534271606391.Spec : Prop :=
  ∀ n, P8160255534271606391.a n = A001307 n

end A001307

/-! ## A001307.P7892311287092832491

`∑[A001300(A028242(n)+n+n)]`
-/

namespace A001307.P7892311287092832491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (A028242 n + (n : ℤ) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P7892311287092832491

namespace A001307

/-- `∑[A001300(A028242(n)+n+n)]` -/
def P7892311287092832491.Spec : Prop :=
  ∀ n, P7892311287092832491.a n = A001307 n

end A001307

/-! ## A001307.P3129730861882130661

`∑[A001300(A110654(5*n))]`
-/

namespace A001307.P3129730861882130661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (A110654 (5 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P3129730861882130661

namespace A001307

/-- `∑[A001300(A110654(5*n))]` -/
def P3129730861882130661.Spec : Prop :=
  ∀ n, P3129730861882130661.a n = A001307 n

end A001307

/-! ## A001307.P11807493014581785763

`∑[A001300(A028242(5*n))]`
-/

namespace A001307.P11807493014581785763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001300 (A028242 (5 * n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P11807493014581785763

namespace A001307

/-- `∑[A001300(A028242(5*n))]` -/
def P11807493014581785763.Spec : Prop :=
  ∀ n, P11807493014581785763.a n = A001307 n

end A001307

/-! ## A001307.P16832326116899058822

`∑[A001343(5*n)]`
-/

namespace A001307.P16832326116899058822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001343 (5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001307.P16832326116899058822

namespace A001307

/-- `∑[A001343(5*n)]` -/
def P16832326116899058822.Spec : Prop :=
  ∀ n, P16832326116899058822.a n = A001307 n

end A001307

/-! ## A001307.P14950417573034529634

`A001306(5*n)`
-/

namespace A001307.P14950417573034529634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001306 (5 * n)

end

end A001307.P14950417573034529634

namespace A001307

/-- `A001306(5*n)` -/
def P14950417573034529634.Spec : Prop :=
  ∀ n, P14950417573034529634.a n = A001307 n

end A001307

/-! ## A001307.P1827835100982970497

`record[A001306(n)/A220130(n)]`
-/

namespace A001307.P1827835100982970497
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001306 n : ℚ) / (A220130 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001307.P1827835100982970497

namespace A001307

/-- `record[A001306(n)/A220130(n)]` -/
def P1827835100982970497.Spec : Prop :=
  ∀ n, P1827835100982970497.a n = (A001307 n : ℚ)

end A001307

/-! ## A001307.P12822830648321380897

`record[A001306(n)/A220131(n)]`
-/

namespace A001307.P12822830648321380897
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001306 n : ℚ) / (A220131 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001307.P12822830648321380897

namespace A001307

/-- `record[A001306(n)/A220131(n)]` -/
def P12822830648321380897.Spec : Prop :=
  ∀ n, P12822830648321380897.a n = (A001307 n : ℚ)

end A001307

/-! ## A001307.P11722777263040735167

`record[A001306(gcd(n, A001343(n)))]`
-/

namespace A001307.P11722777263040735167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001306 (Int.gcd (n : ℤ) (A001343 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001307.P11722777263040735167

namespace A001307

/-- `record[A001306(gcd(n, A001343(n)))]` -/
def P11722777263040735167.Spec : Prop :=
  ∀ n, P11722777263040735167.a n = A001307 n

end A001307

/-! ## A001307.P15778514518839631583

`record[A001306(n)-A001343(n+1)]`
-/

namespace A001307.P15778514518839631583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001306 n - A001343 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001307.P15778514518839631583

namespace A001307

/-- `record[A001306(n)-A001343(n+1)]` -/
def P15778514518839631583.Spec : Prop :=
  ∀ n, P15778514518839631583.a n = A001307 n

end A001307

/-! ## A001307.P5100476807559824544

`record[gcd(A001306(n+1), A001306(n))]`
-/

namespace A001307.P5100476807559824544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A001306 (n + 1)) (A001306 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001307.P5100476807559824544

namespace A001307

/-- `record[gcd(A001306(n+1), A001306(n))]` -/
def P5100476807559824544.Spec : Prop :=
  ∀ n, (P5100476807559824544.a n : ℤ) = A001307 n

end A001307

/-!
# A001308: Order of Chevalley group D_n (2).

The programs for A001308, there is no canonical definition to state claims against.
-/

/-! ## A001308.P937522905739589904

`A002884(n+1)/A002884(n)*A003923(n)`
-/

namespace A001308.P937522905739589904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002884 (n + 1) : ℚ) / (A002884 n : ℚ) * (A003923 n : ℚ)

end

end A001308.P937522905739589904

/-!
# A001309: Order of real Clifford group L_n connected with Barnes-Wall lattices in dimension 2^n.

The programs for A001309, there is no canonical definition to state claims against.
-/

/-! ## A001309.P2973073802830880722

`∑[A014067(n)]*A014115(n)`
-/

namespace A001309.P2973073802830880722
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014067 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A014115 n

end

end A001309.P2973073802830880722

/-! ## A001309.P459093406340914277

`∑[A014071(n)]*A014115(n)`
-/

namespace A001309.P459093406340914277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014071 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A014115 n

end

end A001309.P459093406340914277

/-! ## A001309.P10169756875402433926

`A014115(n)*A333571(A133263(n))`
-/

namespace A001309.P10169756875402433926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014115 n * A333571 (A133263 n).toNat

end

end A001309.P10169756875402433926

/-! ## A001309.P12133721178860649873

`A020639(A025052(n+1))*A014115(n)`
-/

namespace A001309.P12133721178860649873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A025052 (n + 1)).toNat * A014115 n

end

end A001309.P12133721178860649873

/-! ## A001309.P3054937415352353986

`A020639(A033196(n+1))*A014115(n)`
-/

namespace A001309.P3054937415352353986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A033196 (n + 1)).toNat * A014115 n

end

end A001309.P3054937415352353986

/-!
# A001310: Number of ways of making change for n cents using coins of 1, 2, 4, 10, 20, 40, 100 cents.

The programs for A001310, the canonical program `A001310.P779058251694084573` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001310 has offset 0).

The definition of A001310 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2048 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001310.P779058251694084573

`∑{#}[floor(n/2), A001313(#)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A001310

/-- `∑{#}[floor(n/2), A001313(#)]` -/
def P779058251694084573.Spec : Prop :=
  ∀ n, P779058251694084573.a n = A001310 n

theorem P779058251694084573.correct : P779058251694084573.Spec := by
  intro n
  simp only [A001310]

end A001310

/-! ## A001310.P16641998689282640482

`A169718(∑[A174296(n²)])`
-/

namespace A001310.P16641998689282640482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174296 (n ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169718 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A001310.P16641998689282640482

namespace A001310

/-- `A169718(∑[A174296(n²)])` -/
def P16641998689282640482.Spec : Prop :=
  ∀ n, P16641998689282640482.a n = A001310 n

end A001310

/-!
# A001311: Final 2 digits of 6^n.

The programs for A001311, the canonical program `A001311.P744228098181852750` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001311 has offset 0).

The definition of A001311 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001311.P744228098181852750

`(6*a(n-1))%100` with `a(0)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001311

/-- `(6*a(n-1))%100` -/
def P744228098181852750.Spec : Prop :=
  ∀ n, (P744228098181852750.a n : ℤ) = A001311 n

theorem P744228098181852750.correct : P744228098181852750.Spec := by
  intro n
  simp only [A001311]

end A001311

/-!
# A001312: Number of ways of making change for n cents using coins of 1, 2, 5, 10, 50, 100 cents.

The programs for A001312, there is no canonical definition to state claims against.
-/

/-! ## A001312.P2198845350966939868

`A182086(A172471(∑[n]))`
-/

namespace A001312.P2198845350966939868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182086 (A172471 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A001312.P2198845350966939868

/-! ## A001312.P967382417121576233

`A006466(∑[n])*A182086(n)`
-/

namespace A001312.P967382417121576233
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006466 (∑ j ∈ Finset.range (n + 1), f1 j) * A182086 n

end

end A001312.P967382417121576233

/-! ## A001312.P7829948118886096137

`A182086(n)%A016825(∑[n])`
-/

namespace A001312.P7829948118886096137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182086 n) (A016825 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A001312.P7829948118886096137

/-! ## A001312.P1632113037824635773

`Δ[A012265(n)]²*A182086(n)`
-/

namespace A001312.P1632113037824635773
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A012265 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 * A182086 n

end

end A001312.P1632113037824635773

/-! ## A001312.P5847614112286171831

`A182086(n)+A000007(5*(10*n+5))`
-/

namespace A001312.P5847614112286171831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182086 n + A000007 (5 * (10 * n + 5))

end

end A001312.P5847614112286171831

/-! ## A001312.P14695321111128139928

`A271102(A053741(n))+A182086(n)`
-/

namespace A001312.P14695321111128139928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271102 (A053741 n).toNat + A182086 n

end

end A001312.P14695321111128139928

/-! ## A001312.P16019222010626206287

`A182086(n)*A325470(A065383(n))`
-/

namespace A001312.P16019222010626206287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182086 n * A325470 (A065383 n).toNat

end

end A001312.P16019222010626206287

/-! ## A001312.P2009177930277853999

`A182086(n)+A008683(A182074(3*n+4))`
-/

namespace A001312.P2009177930277853999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182086 n + A008683 (A182074 (3 * n + 4)).toNat

end

end A001312.P2009177930277853999

/-! ## A001312.P6988533961259901829

`and(A164291(n+2), A182086(n))`
-/

namespace A001312.P6988533961259901829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A164291 (n + 2)) (A182086 n)

end

end A001312.P6988533961259901829

/-! ## A001312.P17324850140247065441

`A042974(A034856(n+1))*A182086(n)`
-/

namespace A001312.P17324850140247065441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042974 (A034856 (n + 1)).toNat * A182086 n

end

end A001312.P17324850140247065441

/-! ## A001312.P14417623046216773460

`and(A060160(n+1), A182086(n))`
-/

namespace A001312.P14417623046216773460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A060160 (n + 1)) (A182086 n)

end

end A001312.P14417623046216773460

/-! ## A001312.P6348142583437672696

`A057521(A061068(n+1))*A182086(n)`
-/

namespace A001312.P6348142583437672696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A061068 (n + 1)).toNat * A182086 n

end

end A001312.P6348142583437672696

/-! ## A001312.P12583825849835306203

`A182086(n)%A006497(n)`
-/

namespace A001312.P12583825849835306203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182086 n) (A006497 n)

end

end A001312.P12583825849835306203

/-! ## A001312.P2723579864634203789

`A182086(n)%A002317(n)`
-/

namespace A001312.P2723579864634203789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182086 n) (A002317 n)

end

end A001312.P2723579864634203789

/-! ## A001312.P9804882383188642692

`A182086(n)%A000980(n)`
-/

namespace A001312.P9804882383188642692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A182086 n) (A000980 n)

end

end A001312.P9804882383188642692

/-!
# A001313: Number of ways of making change for n cents using coins of 1, 2, 5, 10, 20, 50 cents.

The programs for A001313, the canonical program `A001313.P16589070753365997219` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001313 has offset 0).

The definition of A001313 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4012 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001313.P16589070753365997219

`∑[A001319(n)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A001313

/-- `∑[A001319(n)]` -/
def P16589070753365997219.Spec : Prop :=
  ∀ n, P16589070753365997219.a n = A001313 n

theorem P16589070753365997219.correct : P16589070753365997219.Spec := by
  intro n
  simp only [A001313]

end A001313

/-! ## A001313.P15685495894135967

`a(n-1)+A001319(n)+A000038(n)` with `a(0)=1`
-/

namespace A001313.P15685495894135967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A001319 n + A000038 n)

end

end A001313.P15685495894135967

namespace A001313

/-- `a(n-1)+A001319(n)+A000038(n)` -/
def P15685495894135967.Spec : Prop :=
  ∀ n, P15685495894135967.a n = A001313 n

end A001313

/-! ## A001313.P7450943369808118773

`A028310(a(n-1))+A001319(n)` with `a(0)=1`
-/

namespace A001313.P7450943369808118773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A028310 (a (n - 1)).toNat + A001319 n

end

end A001313.P7450943369808118773

namespace A001313

/-- `A028310(a(n-1))+A001319(n)` -/
def P7450943369808118773.Spec : Prop :=
  ∀ n, P7450943369808118773.a n = A001313 n

end A001313

/-! ## A001313.P12723265654998678701

`A057537(n)-A008290(A196222(n))`
-/

namespace A001313.P12723265654998678701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057537 n - A008290 (A196222 n).toNat

end

end A001313.P12723265654998678701

namespace A001313

/-- `A057537(n)-A008290(A196222(n))` -/
def P12723265654998678701.Spec : Prop :=
  ∀ n, P12723265654998678701.a n = A001313 n

end A001313

/-! ## A001313.P12683270259490499167

`A339094(n)-A008290(A196222(n))`
-/

namespace A001313.P12683270259490499167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339094 n - A008290 (A196222 n).toNat

end

end A001313.P12683270259490499167

namespace A001313

/-- `A339094(n)-A008290(A196222(n))` -/
def P12683270259490499167.Spec : Prop :=
  ∀ n, P12683270259490499167.a n = A001313 n

end A001313

/-! ## A001313.P4207971445413157103

`A057536(n)+A057537(n)-A245574(n)`
-/

namespace A001313.P4207971445413157103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057536 n + (A057537 n - A245574 n)

end

end A001313.P4207971445413157103

namespace A001313

/-- `A057536(n)+A057537(n)-A245574(n)` -/
def P4207971445413157103.Spec : Prop :=
  ∀ n, P4207971445413157103.a n = A001313 n

end A001313

/-! ## A001313.P1573146175622852625

`A057536(n)+A339094(n)-A245574(n)`
-/

namespace A001313.P1573146175622852625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057536 n + (A339094 n - A245574 n)

end

end A001313.P1573146175622852625

namespace A001313

/-- `A057536(n)+A339094(n)-A245574(n)` -/
def P1573146175622852625.Spec : Prop :=
  ∀ n, P1573146175622852625.a n = A001313 n

end A001313

/-!
# A001314: Number of (unordered) ways of making change for n cents using coins of 2, 5 (two kinds), 10, 20, 50 cents.

The programs for A001314, there is no canonical definition to state claims against.
-/

/-! ## A001314.P10979722520424070387

`A283431(∑[(-1)^(n%5)]^3)`
-/

namespace A001314.P10979722520424070387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n % 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283431 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 3).toNat

end

end A001314.P10979722520424070387

/-! ## A001314.P10138812968034026665

`A257564(A194509(n+1)^3)`
-/

namespace A001314.P10138812968034026665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257564 (A194509 (n + 1) ^ 3).toNat

end

end A001314.P10138812968034026665

/-! ## A001314.P11283518047166597350

`A255270(A194509(n+1)^6)`
-/

namespace A001314.P11283518047166597350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255270 (A194509 (n + 1) ^ 6).toNat

end

end A001314.P11283518047166597350

/-! ## A001314.P17134258355812415944

`A330282(a(n-5))` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=1`
-/

namespace A001314.P17134258355812415944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 1] fun n a =>
  A330282 (a (n - 5)).toNat

end

end A001314.P17134258355812415944

/-! ## A001314.P9184274216711934077

`A124060(A024741(n+1))`
-/

namespace A001314.P9184274216711934077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124060 (A024741 (n + 1)).toNat

end

end A001314.P9184274216711934077

/-!
# A001315: a(n) = Sum_{k=0..n} 2^binomial(n,k).

The programs for A001315, the canonical program `A001315.P11928862166014359292` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001315 has offset 0).

The definition of A001315 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, 2^C(n, #)]` (program `A001315.P11928862166014359292`, by `A001315.P11928862166014359292.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001315.P11928862166014359292

`∑{#}[n, 2^C(n, #)]`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001315

/-- `∑{#}[n, 2^C(n, #)]` -/
def P11928862166014359292.Spec : Prop :=
  ∀ n, (P11928862166014359292.a n : ℤ) = A001315 n

theorem P11928862166014359292.correct : P11928862166014359292.Spec := by
  intro n
  simp only [A001315]

end A001315

/-! ## A001315.P4325016814637124898

`A302546(n)+2`
-/

namespace A001315.P4325016814637124898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302546 n + 2

end

end A001315.P4325016814637124898

namespace A001315

/-- `A302546(n)+2` -/
def P4325016814637124898.Spec : Prop :=
  ∀ n, P4325016814637124898.a n = A001315 n

/-- Found by the tactic `unfold_references`. -/
theorem P4325016814637124898.correct : P4325016814637124898.Spec := by
  intro n
  simp only [A001315, Nat.add_sub_cancel, A001315.P4325016814637124898.a, A001315.P11928862166014359292.f1, A001315.P11928862166014359292.a, A302546, A302546.P15544968070153401747.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001315

/-! ## A001315.P5525058501367567895

`A169974(n)+n`
-/

namespace A001315.P5525058501367567895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169974 n + (n : ℤ)

end

end A001315.P5525058501367567895

namespace A001315

/-- `A169974(n)+n` -/
def P5525058501367567895.Spec : Prop :=
  ∀ n, P5525058501367567895.a n = A001315 n

end A001315

/-! ## A001315.P12535654787934819733

`1+A306020(n)+n`
-/

namespace A001315.P12535654787934819733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A306020 n + (n : ℤ)

end

end A001315.P12535654787934819733

namespace A001315

/-- `1+A306020(n)+n` -/
def P12535654787934819733.Spec : Prop :=
  ∀ n, P12535654787934819733.a n = A001315 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12535654787934819733.correct : P12535654787934819733.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A001315] [A001315.P12535654787934819733.a, A001315.P11928862166014359292.f1, A001315.P11928862166014359292.a] [A306020, A306020.P12964979202059882125.f1, A306020.P12964979202059882125.a]

end A001315

/-! ## A001315.P15741166036910183107

`∑{#}[n, A000079(C(n, #))]`
-/

namespace A001315.P15741166036910183107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000079 (Nat.choose n k)

end

end A001315.P15741166036910183107

namespace A001315

/-- `∑{#}[n, A000079(C(n, #))]` -/
def P15741166036910183107.Spec : Prop :=
  ∀ n, P15741166036910183107.a n = A001315 n

/-- Found by the tactic `unfold_references`. -/
theorem P15741166036910183107.correct : P15741166036910183107.Spec := by
  intro n
  simp only [A001315, Nat.add_sub_cancel, A001315.P15741166036910183107.f1, A001315.P15741166036910183107.a, A001315.P11928862166014359292.f1, A001315.P11928862166014359292.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001315

/-!
# A001316: Gould's sequence: a(n) = Sum_{k=0..n} (binomial(n,k) mod 2); number of odd entries in row n of Pascal's triangle (A007318); a(n) = 2^A000120(n).

The programs for A001316, the canonical program `A001316.P6434973587264609955` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001316 has offset 0).

The definition of A001316 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n, #)%2]` (program `A001316.P6434973587264609955`, by `A001316.P6434973587264609955.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001316.P5665181392561187663

`A038573(n)+1`
-/

namespace A001316.P5665181392561187663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038573 n + 1

end

end A001316.P5665181392561187663

namespace A001316

/-- `A038573(n)+1` -/
def P5665181392561187663.Spec : Prop :=
  ∀ n, P5665181392561187663.a n = A001316 n

end A001316

/-! ## A001316.P6850078358198232129

`2^A000120(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A001316.P6850078358198232129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000120 n : ℤ)

end

end A001316.P6850078358198232129

namespace A001316

/-- `2^A000120(n)` -/
def P6850078358198232129.Spec : Prop :=
  ∀ n, P6850078358198232129.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P16212271356991730472

`2*a(n-1)/A006519(n)` with `a(0)=1`
-/

namespace A001316.P16212271356991730472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) / (A006519 n : ℚ)

end

end A001316.P16212271356991730472

namespace A001316

/-- `2*a(n-1)/A006519(n)` -/
def P16212271356991730472.Spec : Prop :=
  ∀ n, P16212271356991730472.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P6434973587264609955

`∑{#}[n, C(n, #)%2]`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001316

/-- `∑{#}[n, C(n, #)%2]` -/
def P6434973587264609955.Spec : Prop :=
  ∀ n, (P6434973587264609955.a n : ℤ) = A001316 n

theorem P6434973587264609955.correct : P6434973587264609955.Spec := by
  intro n
  simp only [A001316]

end A001316

/-! ## A001316.P10239883460161503017

`2^n-2*∑{#}[n, floor(C(n, #)/2)]`
-/

namespace A001316.P10239883460161503017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - 2 * (∑ k ∈ Finset.range (f1 n + 1), ⌊(Nat.choose n k : ℚ) / 2⌋)

end

end A001316.P10239883460161503017

namespace A001316

/-- `2^n-2*∑{#}[n, floor(C(n, #)/2)]` -/
def P10239883460161503017.Spec : Prop :=
  ∀ n, P10239883460161503017.a n = A001316 n

end A001316

/-! ## A001316.P960589998721805258

`n/2+1/2+1/2*∑{#}[n, -(-1)^C(n, #)]`
-/

namespace A001316.P960589998721805258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 + (1 : ℚ) / 2 + (1 : ℚ) / 2 * ((∑ k ∈ Finset.range (f1 n + 1), (-((-1) ^ Nat.choose n k)) : ℤ) : ℚ)

end

end A001316.P960589998721805258

namespace A001316

/-- `n/2+1/2+1/2*∑{#}[n, -(-1)^C(n, #)]` -/
def P960589998721805258.Spec : Prop :=
  ∀ n, P960589998721805258.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P3809780603310814434

`A061142(A005940(1+n))`
-/

namespace A001316.P3809780603310814434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061142 (A005940 (1 + n)).toNat

end

end A001316.P3809780603310814434

namespace A001316

/-- `A061142(A005940(1+n))` -/
def P3809780603310814434.Spec : Prop :=
  ∀ n, P3809780603310814434.a n = A001316 n

end A001316

/-! ## A001316.P5155400340385219618

`lcm(n!, 2^n)/n!`
-/

namespace A001316.P5155400340385219618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (Nat.factorial n) (2 ^ n) : ℚ) / (Nat.factorial n : ℚ)

end

end A001316.P5155400340385219618

namespace A001316

/-- `lcm(n!, 2^n)/n!` -/
def P5155400340385219618.Spec : Prop :=
  ∀ n, P5155400340385219618.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P13907985190481310932

`A000079(n)*A049606(n)/A000142(n)`
-/

namespace A001316.P13907985190481310932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n * A049606 n : ℚ) / (A000142 n : ℚ)

end

end A001316.P13907985190481310932

namespace A001316

/-- `A000079(n)*A049606(n)/A000142(n)` -/
def P13907985190481310932.Spec : Prop :=
  ∀ n, P13907985190481310932.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P13980080420821198217

`2*a(and(n, n-1))` with `a(0)=1`
-/

namespace A001316.P13980080420821198217
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

end

end A001316.P13980080420821198217

namespace A001316

/-- `2*a(and(n, n-1))` -/
def P13980080420821198217.Spec : Prop :=
  ∀ n, (P13980080420821198217.a n : ℤ) = A001316 n

end A001316

/-! ## A001316.P3571631172257337661

`2*lcm(n, a(n-1))/n` with `a(0)=1`
-/

namespace A001316.P3571631172257337661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * ((Int.lcm (n : ℤ) (SequenceMachineLib.roundAway (a (n - 1))) : ℚ) / (n : ℚ))

end

end A001316.P3571631172257337661

namespace A001316

/-- `2*lcm(n, a(n-1))/n` -/
def P3571631172257337661.Spec : Prop :=
  ∀ n, P3571631172257337661.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P4452704933114191816

`(n%2+1)*a(floor(n/2))` with `a(0)=1`
-/

namespace A001316.P4452704933114191816
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n % 2 + 1) * a ⌊(n : ℚ) / 2⌋.toNat

end

end A001316.P4452704933114191816

namespace A001316

/-- `(n%2+1)*a(floor(n/2))` -/
def P4452704933114191816.Spec : Prop :=
  ∀ n, (P4452704933114191816.a n : ℤ) = A001316 n

end A001316

/-! ## A001316.P11005610734040443763

`gcd(2, n+1)*a(floor(n/2))` with `a(0)=1`
-/

namespace A001316.P11005610734040443763
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd 2 (n + 1) * a ⌊(n : ℚ) / 2⌋.toNat

end

end A001316.P11005610734040443763

namespace A001316

/-- `gcd(2, n+1)*a(floor(n/2))` -/
def P11005610734040443763.Spec : Prop :=
  ∀ n, (P11005610734040443763.a n : ℤ) = A001316 n

end A001316

/-! ## A001316.P4193058430025583863

`2*a(n-gcd(n, a(n-1)))` with `a(0)=1`
-/

namespace A001316.P4193058430025583863
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - Nat.gcd n (a (n - 1)))

end

end A001316.P4193058430025583863

namespace A001316

/-- `2*a(n-gcd(n, a(n-1)))` -/
def P4193058430025583863.Spec : Prop :=
  ∀ n, (P4193058430025583863.a n : ℤ) = A001316 n

end A001316

/-! ## A001316.P6676596586394059581

`(a(n-1)+floor(a(n-1)))/gcd(a(n-1)+n, floor(a(n-1)))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A001316.P6676596586394059581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (a (n - 1) + (⌊a (n - 1)⌋ : ℚ)) / (Int.gcd (SequenceMachineLib.roundAway (a (n - 1) + (n : ℚ))) ⌊a (n - 1)⌋ : ℚ)

end

end A001316.P6676596586394059581

namespace A001316

/-- `(a(n-1)+floor(a(n-1)))/gcd(a(n-1)+n, floor(a(n-1)))` -/
def P6676596586394059581.Spec : Prop :=
  ∀ n, P6676596586394059581.a n = (A001316 n : ℚ)

end A001316

/-! ## A001316.P4877857914078792834

`sqrt(A102376(n))`
-/

namespace A001316.P4877857914078792834
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A102376 n : ℝ)

end

end A001316.P4877857914078792834

namespace A001316

/-- `sqrt(A102376(n))` -/
def P4877857914078792834.Spec : Prop :=
  ∀ n, P4877857914078792834.a n = (A001316 n : ℝ)

end A001316

/-! ## A001316.P18144409138810503838

`Δ[A006046(n)]`
-/

namespace A001316.P18144409138810503838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006046 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001316.P18144409138810503838

namespace A001316

/-- `Δ[A006046(n)]` -/
def P18144409138810503838.Spec : Prop :=
  ∀ n, P18144409138810503838.a n = A001316 n

end A001316

/-! ## A001316.P3015799410553833034

`A060632(2*n)`
-/

namespace A001316.P3015799410553833034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060632 (2 * n)

end

end A001316.P3015799410553833034

namespace A001316

/-- `A060632(2*n)` -/
def P3015799410553833034.Spec : Prop :=
  ∀ n, P3015799410553833034.a n = A001316 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3015799410553833034.correct : P3015799410553833034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001316] [A001316.P3015799410553833034.a, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a] [A060632, A060632.P4006644986864804916.a]

end A001316

/-! ## A001316.P14153930658750887794

`A117973(n)/2`
-/

namespace A001316.P14153930658750887794
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117973 n : ℚ) / 2

end

end A001316.P14153930658750887794

namespace A001316

/-- `A117973(n)/2` -/
def P14153930658750887794.Spec : Prop :=
  ∀ n, P14153930658750887794.a n = (A001316 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14153930658750887794.correct : P14153930658750887794.Spec := by
  intro n
  simp only [A001316, Nat.add_sub_cancel, A001316.P14153930658750887794.a, A001316.P6434973587264609955.f1, A001316.P6434973587264609955.a, A117973, A117973.P11230116199213534894.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001316

/-!
# A001317: Sierpiński's triangle (Pascal's triangle mod 2) converted to decimal.

The programs for A001317, the canonical program `A001317.P8261653114070389448` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001317 has offset 0).

The definition of A001317 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001317.P12326633988479653845

`A000225(n+1)-A219843(n)`
-/

namespace A001317.P12326633988479653845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) - A219843 n

end

end A001317.P12326633988479653845

namespace A001317

/-- `A000225(n+1)-A219843(n)` -/
def P12326633988479653845.Spec : Prop :=
  ∀ n, P12326633988479653845.a n = A001317 n

/-- Found by the tactic `unfold_references`. -/
theorem P12326633988479653845.correct : P12326633988479653845.Spec := by
  intro n
  simp only [A001317, Nat.add_sub_cancel, A001317.P12326633988479653845.a, A001317.P8261653114070389448.a, A000225, A000225.P6535533121115206393.a, A048724, A048724.P638821554898421701.a, A219843, A219843.P18379057056590791838.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001317

/-! ## A001317.P8261653114070389448

`A048724(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001317

/-- `A048724(a(n-1))` -/
def P8261653114070389448.Spec : Prop :=
  ∀ n, P8261653114070389448.a n = A001317 n

theorem P8261653114070389448.correct : P8261653114070389448.Spec := by
  intro n
  simp only [A001317]

end A001317

/-! ## A001317.P16711180703122904279

`A193231(A000079(n))`
-/

namespace A001317.P16711180703122904279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193231 (A000079 n).toNat

end

end A001317.P16711180703122904279

namespace A001317

/-- `A193231(A000079(n))` -/
def P16711180703122904279.Spec : Prop :=
  ∀ n, P16711180703122904279.a n = A001317 n

end A001317

/-! ## A001317.P2346812354545501786

`a(n-1)+2*a(and(n, n-1))` with `a(0)=1`
-/

namespace A001317.P2346812354545501786
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + 2 * a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

end

end A001317.P2346812354545501786

namespace A001317

/-- `a(n-1)+2*a(and(n, n-1))` -/
def P2346812354545501786.Spec : Prop :=
  ∀ n, (P2346812354545501786.a n : ℤ) = A001317 n

end A001317

/-! ## A001317.P12019410397750084878

`record[A133179(n)]`
-/

namespace A001317.P12019410397750084878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133179 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001317.P12019410397750084878

namespace A001317

/-- `record[A133179(n)]` -/
def P12019410397750084878.Spec : Prop :=
  ∀ n, P12019410397750084878.a n = A001317 n

end A001317

/-! ## A001317.P9426699346580270047

`A087745(2*n)`
-/

namespace A001317.P9426699346580270047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087745 (2 * n)

end

end A001317.P9426699346580270047

namespace A001317

/-- `A087745(2*n)` -/
def P9426699346580270047.Spec : Prop :=
  ∀ n, P9426699346580270047.a n = A001317 n

end A001317

/-! ## A001317.P14167550622497388814

`record[A366264(n+2)]`
-/

namespace A001317.P14167550622497388814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366264 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001317.P14167550622497388814

namespace A001317

/-- `record[A366264(n+2)]` -/
def P14167550622497388814.Spec : Prop :=
  ∀ n, P14167550622497388814.a n = A001317 n

end A001317

/-! ## A001317.P3908514442175930541

`A133179(A206332(n+1))`
-/

namespace A001317.P3908514442175930541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133179 (A206332 (n + 1)).toNat

end

end A001317.P3908514442175930541

namespace A001317

/-- `A133179(A206332(n+1))` -/
def P3908514442175930541.Spec : Prop :=
  ∀ n, P3908514442175930541.a n = A001317 n

end A001317

/-! ## A001317.P8953669327318072099

`A366264(A000040(n+1))`
-/

namespace A001317.P8953669327318072099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366264 (A000040 (n + 1)).toNat

end

end A001317.P8953669327318072099

namespace A001317

/-- `A366264(A000040(n+1))` -/
def P8953669327318072099.Spec : Prop :=
  ∀ n, P8953669327318072099.a n = A001317 n

end A001317

/-! ## A001317.P17668294307083616318

`xor(2*a(n-1), a(n-1))` with `a(0)=1`
-/

namespace A001317.P17668294307083616318
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (2 * a (n - 1)) (a (n - 1))

end

end A001317.P17668294307083616318

namespace A001317

/-- `xor(2*a(n-1), a(n-1))` -/
def P17668294307083616318.Spec : Prop :=
  ∀ n, (P17668294307083616318.a n : ℤ) = A001317 n

end A001317

/-! ## A001317.P2625795711575655898

`xor(lcm(2, a(n-1)), a(n-1))` with `a(0)=1`
-/

namespace A001317.P2625795711575655898
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (Nat.lcm 2 (a (n - 1))) (a (n - 1))

end

end A001317.P2625795711575655898

namespace A001317

/-- `xor(lcm(2, a(n-1)), a(n-1))` -/
def P2625795711575655898.Spec : Prop :=
  ∀ n, (P2625795711575655898.a n : ℤ) = A001317 n

end A001317

/-! ## A001317.P2486506147461375041

`xor(a(n-1)/log2(sqrt(2)), a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A001317.P2486506147461375041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  Int.xor (SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / Real.logb 2 (Real.sqrt (2 : ℝ)))) (a (n - 1))

end

end A001317.P2486506147461375041

namespace A001317

/-- `xor(a(n-1)/log2(sqrt(2)), a(n-1))` -/
def P2486506147461375041.Spec : Prop :=
  ∀ n, P2486506147461375041.a n = A001317 n

end A001317

/-! ## A001317.P16070361831733316107

`xor(floor(a(n-1)+a(n-1)+2/3), a(n-1))` with `a(0)=1`
-/

namespace A001317.P16070361831733316107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor ⌊(a (n - 1) : ℚ) + ((a (n - 1) : ℚ) + (2 : ℚ) / 3)⌋ (a (n - 1))

end

end A001317.P16070361831733316107

namespace A001317

/-- `xor(floor(a(n-1)+a(n-1)+2/3), a(n-1))` -/
def P16070361831733316107.Spec : Prop :=
  ∀ n, P16070361831733316107.a n = A001317 n

end A001317

/-! ## A001317.P3527237983938503479

`xor(a(n-1)+(a(n-1)^(1/3))^3, a(n-1))` with `a(0)=1`
-/

namespace A001317.P3527237983938503479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (SequenceMachineLib.roundAway ((a (n - 1) : ℝ) + ((a (n - 1) : ℝ) ^ ((1 : ℚ) / 3 : ℝ)) ^ 3)) (a (n - 1))

end

end A001317.P3527237983938503479

namespace A001317

/-- `xor(a(n-1)+(a(n-1)^(1/3))^3, a(n-1))` -/
def P3527237983938503479.Spec : Prop :=
  ∀ n, P3527237983938503479.a n = A001317 n

end A001317

/-! ## A001317.P1903382873244706550

`A126646(n)-A219843(n)`
-/

namespace A001317.P1903382873244706550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n - A219843 n

end

end A001317.P1903382873244706550

namespace A001317

/-- `A126646(n)-A219843(n)` -/
def P1903382873244706550.Spec : Prop :=
  ∀ n, P1903382873244706550.a n = A001317 n

/-- Found by the tactic `unfold_references`. -/
theorem P1903382873244706550.correct : P1903382873244706550.Spec := by
  intro n
  simp only [A001317, Nat.add_sub_cancel, A001317.P1903382873244706550.a, A001317.P8261653114070389448.a, A048724, A048724.P638821554898421701.a, A126646, A126646.P3746310572697910447.a, A219843, A219843.P18379057056590791838.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001317

/-! ## A001317.P13894179976503433745

`∪[A038183(n), A038192(n)]`
-/

namespace A001317.P13894179976503433745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038183 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038192 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001317.P13894179976503433745

namespace A001317

/-- `∪[A038183(n), A038192(n)]` -/
def P13894179976503433745.Spec : Prop :=
  ∀ n, (P13894179976503433745.a n : ℤ) = A001317 n

end A001317

/-! ## A001317.P3377217530447765912

`∑{#}[n, C(n, #)%2*2^#]`
-/

namespace A001317.P3377217530447765912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k % 2 * 2 ^ k

end

end A001317.P3377217530447765912

namespace A001317

/-- `∑{#}[n, C(n, #)%2*2^#]` -/
def P3377217530447765912.Spec : Prop :=
  ∀ n, (P3377217530447765912.a n : ℤ) = A001317 n

end A001317

/-! ## A001317.P1603876263137552543

`A100737(n)/A100735(n)`
-/

namespace A001317.P1603876263137552543
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100737 n : ℚ) / (A100735 n : ℚ)

end

end A001317.P1603876263137552543

namespace A001317

/-- `A100737(n)/A100735(n)` -/
def P1603876263137552543.Spec : Prop :=
  ∀ n, P1603876263137552543.a n = (A001317 n : ℚ)

end A001317

/-! ## A001317.P9365448840018800436

`A100735(2*n)/A100735(n)`
-/

namespace A001317.P9365448840018800436
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A100735 (2 * n) : ℚ) / (A100735 n : ℚ)

end

end A001317.P9365448840018800436

namespace A001317

/-- `A100735(2*n)/A100735(n)` -/
def P9365448840018800436.Spec : Prop :=
  ∀ n, P9365448840018800436.a n = (A001317 n : ℚ)

end A001317

/-! ## A001317.P3780449782214017081

`A117998(n)/2^n`
-/

namespace A001317.P3780449782214017081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117998 n : ℚ) / (2 ^ n : ℚ)

end

end A001317.P3780449782214017081

namespace A001317

/-- `A117998(n)/2^n` -/
def P3780449782214017081.Spec : Prop :=
  ∀ n, P3780449782214017081.a n = (A001317 n : ℚ)

end A001317

/-!
# A001318: Generalized pentagonal numbers: m*(3*m - 1)/2, m = 0, +-1, +-2, +-3, ....

The programs for A001318, the canonical program `A001318.P1703379608458692801` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001318 has offset 0).

The definition of A001318 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001318.P12912749854029865250

`ogf((x+x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A001318.P12912749854029865250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 1] [1, -1, -2, 2, 1, -1] n

end

end A001318.P12912749854029865250

namespace A001318

/-- `ogf((x+x^2+x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P12912749854029865250.Spec : Prop :=
  ∀ n, P12912749854029865250.a n = A001318 n

/-- Found by the tactic `generating_function`. -/
theorem P12912749854029865250.correct : P12912749854029865250.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001318, Nat.add_sub_cancel, A001318.P12912749854029865250.a, A001318.P1703379608458692801.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A001318

/-! ## A001318.P1703379608458692801

`2*a(n-2)-a(n-4)+3` with `a(0)=0, a(1)=1, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001318

/-- `2*a(n-2)-a(n-4)+3` -/
def P1703379608458692801.Spec : Prop :=
  ∀ n, P1703379608458692801.a n = A001318 n

theorem P1703379608458692801.correct : P1703379608458692801.Spec := by
  intro n
  simp only [A001318]

end A001318

/-! ## A001318.P2510829504364555615

`1/2*ceil(n/2)*ceil((3*n+1)/2)`
-/

namespace A001318.P2510829504364555615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (⌈(n : ℚ) / 2⌉ : ℚ) * (⌈(3 * n + 1 : ℚ) / 2⌉ : ℚ)

end

end A001318.P2510829504364555615

namespace A001318

/-- `1/2*ceil(n/2)*ceil((3*n+1)/2)` -/
def P2510829504364555615.Spec : Prop :=
  ∀ n, P2510829504364555615.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P13749032207061538387

`(3*n²+2*n+n%2*(2*n+1))/8`
-/

namespace A001318.P13749032207061538387
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n ^ 2 + 2 * n + n % 2 * (2 * n + 1) : ℕ) : ℚ) / 8

end

end A001318.P13749032207061538387

namespace A001318

/-- `(3*n²+2*n+n%2*(2*n+1))/8` -/
def P13749032207061538387.Spec : Prop :=
  ∀ n, P13749032207061538387.a n = (A001318 n : ℚ)

/-- Found by the tactic `keepers_merged`. -/
theorem P13749032207061538387.correct : P13749032207061538387.Spec := by
  sequence_tactic Tactics.keepers_merged [A001318] [A001318.P13749032207061538387.a, A001318.P1703379608458692801.a] []

end A001318

/-! ## A001318.P11748331210225946995

`(A007310(n+1)²-1)/24`
-/

namespace A001318.P11748331210225946995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007310 (n + 1) ^ 2 - 1 : ℚ) / 24

end

end A001318.P11748331210225946995

namespace A001318

/-- `(A007310(n+1)²-1)/24` -/
def P11748331210225946995.Spec : Prop :=
  ∀ n, P11748331210225946995.a n = (A001318 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11748331210225946995.correct : P11748331210225946995.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001318] [A001318.P11748331210225946995.a, A001318.P1703379608458692801.a] [A007310, A007310.P9946423629536973135.a]

end A001318

/-! ## A001318.P5989046834830626293

`A002378(n)-A085787(n)`
-/

namespace A001318.P5989046834830626293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n - A085787 n

end

end A001318.P5989046834830626293

namespace A001318

/-- `A002378(n)-A085787(n)` -/
def P5989046834830626293.Spec : Prop :=
  ∀ n, P5989046834830626293.a n = A001318 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5989046834830626293.correct : P5989046834830626293.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001318] [A001318.P5989046834830626293.a, A001318.P1703379608458692801.a] [A002378, A002378.P6342434596694243671.a, A085787, A085787.P15793213974452487297.a]

end A001318

/-! ## A001318.P107569990870540578

`(A008794(n+1)+A000217(n))/2`
-/

namespace A001318.P107569990870540578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008794 (n + 1) + A000217 n : ℚ) / 2

end

end A001318.P107569990870540578

namespace A001318

/-- `(A008794(n+1)+A000217(n))/2` -/
def P107569990870540578.Spec : Prop :=
  ∀ n, P107569990870540578.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P4708433559298834665

`∑{#}[floor((n+1)/2)-1, n-#]`
-/

namespace A001318.P4708433559298834665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / 2⌋ - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n : ℤ) - (k : ℤ))

end

end A001318.P4708433559298834665

namespace A001318

/-- `∑{#}[floor((n+1)/2)-1, n-#]` -/
def P4708433559298834665.Spec : Prop :=
  ∀ n, P4708433559298834665.a n = A001318 n

end A001318

/-! ## A001318.P12595729761762056391

`∑[gcd(n, ∑[n])]`
-/

namespace A001318.P12595729761762056391
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P12595729761762056391

namespace A001318

/-- `∑[gcd(n, ∑[n])]` -/
def P12595729761762056391.Spec : Prop :=
  ∀ n, (P12595729761762056391.a n : ℤ) = A001318 n

end A001318

/-! ## A001318.P3580841894720919901

`∑[lcm(2, n)/2]`
-/

namespace A001318.P3580841894720919901
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P3580841894720919901

namespace A001318

/-- `∑[lcm(2, n)/2]` -/
def P3580841894720919901.Spec : Prop :=
  ∀ n, P3580841894720919901.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P15651469036672467056

`∑[n/(2-n%2)]`
-/

namespace A001318.P15651469036672467056
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (2 - ((n % 2 : ℕ) : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P15651469036672467056

namespace A001318

/-- `∑[n/(2-n%2)]` -/
def P15651469036672467056.Spec : Prop :=
  ∀ n, P15651469036672467056.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P3621378845809565643

`∑[n/(2-and(1, n))]`
-/

namespace A001318.P3621378845809565643
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (2 - (Nat.land 1 n : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P3621378845809565643

namespace A001318

/-- `∑[n/(2-and(1, n))]` -/
def P3621378845809565643.Spec : Prop :=
  ∀ n, P3621378845809565643.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P2173133874479580269

`∑[-(n/or(n, -2))]`
-/

namespace A001318.P2173133874479580269
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((n : ℚ) / (Int.lor (n : ℤ) (-2) : ℚ))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P2173133874479580269

namespace A001318

/-- `∑[-(n/or(n, -2))]` -/
def P2173133874479580269.Spec : Prop :=
  ∀ n, P2173133874479580269.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P11115612393904773368

`∑[n/(and(1, n+1)+1)]`
-/

namespace A001318.P11115612393904773368
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Nat.land 1 (n + 1) + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P11115612393904773368

namespace A001318

/-- `∑[n/(and(1, n+1)+1)]` -/
def P11115612393904773368.Spec : Prop :=
  ∀ n, P11115612393904773368.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P14100872396087562199

`∑[n/(or(1, n)-(n-1))]`
-/

namespace A001318.P14100872396087562199
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / ((Nat.lor 1 n : ℤ) - ((n : ℤ) - 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P14100872396087562199

namespace A001318

/-- `∑[n/(or(1, n)-(n-1))]` -/
def P14100872396087562199.Spec : Prop :=
  ∀ n, P14100872396087562199.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P5055859200587426798

`∑[C(n, 2)/a(n-1)]` with `a(0)=0, a(1)=1`
-/

namespace A001318.P5055859200587426798
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  (Nat.choose n 2 : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P5055859200587426798

namespace A001318

/-- `∑[C(n, 2)/a(n-1)]` -/
def P5055859200587426798.Spec : Prop :=
  ∀ n, P5055859200587426798.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P9255007048760908314

`∑[n]-C(floor(n/2)+1, 2)`
-/

namespace A001318.P9255007048760908314
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose (⌊(n : ℚ) / 2⌋ + 1).toNat 2 : ℤ)

end

end A001318.P9255007048760908314

namespace A001318

/-- `∑[n]-C(floor(n/2)+1, 2)` -/
def P9255007048760908314.Spec : Prop :=
  ∀ n, P9255007048760908314.a n = A001318 n

end A001318

/-! ## A001318.P6781172673945657262

`∑[n/∏[1/a(n-1)]]` with `a(0)=2`
-/

namespace A001318.P6781172673945657262
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f2 =>
  1 / f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001318.P6781172673945657262

namespace A001318

/-- `∑[n/∏[1/a(n-1)]]` -/
def P6781172673945657262.Spec : Prop :=
  ∀ n, P6781172673945657262.a n = (A001318 n : ℚ)

end A001318

/-! ## A001318.P17808430531314761691

`A000217(n)-A000217(floor(n/2))`
-/

namespace A001318.P17808430531314761691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n - A000217 ⌊(n : ℚ) / 2⌋.toNat

end

end A001318.P17808430531314761691

namespace A001318

/-- `A000217(n)-A000217(floor(n/2))` -/
def P17808430531314761691.Spec : Prop :=
  ∀ n, P17808430531314761691.a n = A001318 n

end A001318

/-! ## A001318.P3006259076942527293

`A034828(n+1)-A034828(n)`
-/

namespace A001318.P3006259076942527293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034828 (n + 1) - A034828 n

end

end A001318.P3006259076942527293

namespace A001318

/-- `A034828(n+1)-A034828(n)` -/
def P3006259076942527293.Spec : Prop :=
  ∀ n, P3006259076942527293.a n = A001318 n

end A001318

/-!
# A001319: Number of (unordered) ways of making change for n cents using coins of 2, 5, 10, 20, 50 cents.

The programs for A001319, the canonical program `A001319.P149822166048016087` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001319 has offset 0).

The definition of A001319 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001319.P149822166048016087

`A000007(n)+Δ[A057537(A000194((1-n)²))]`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A001319

/-- `A000007(n)+Δ[A057537(A000194((1-n)²))]` -/
def P149822166048016087.Spec : Prop :=
  ∀ n, P149822166048016087.a n = A001319 n

theorem P149822166048016087.correct : P149822166048016087.Spec := by
  intro n
  simp only [A001319]

end A001319

/-!
# A001320: Number of self-complementary Boolean functions of n variables, up to equivalence under the group (C_2)^n of all 2^n complementations of variables.

The programs for A001320, the canonical program `A001320.P4049574862866626016` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001320 has offset 1).

The definition of A001320 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001320.P4049574862866626016

`2^2^n*(2^(n+1)-1)/2^(n+1)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001320

/-- `2^2^n*(2^(n+1)-1)/2^(n+1)` -/
def P4049574862866626016.Spec : Prop :=
  ∀ n, P4049574862866626016.a n = (A001320 (n + 1) : ℚ)

end A001320

/-! ## A001320.P16076802843892610871

`A023758(A006516(n)+n+2)`
-/

namespace A001320.P16076802843892610871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023758 (A006516 n + (n + 2 : ℤ)).toNat

end

end A001320.P16076802843892610871

namespace A001320

/-- `A023758(A006516(n)+n+2)` -/
def P16076802843892610871.Spec : Prop :=
  ∀ n, P16076802843892610871.a n = A001320 (n + 1)

end A001320

/-!
# A001326: Number of equivalence classes of n-valued Post functions of 2 variables under action of semi-direct product of symmetric group S_2 and complementing group D(2,n).

The programs for A001326, there is no canonical definition to state claims against.
-/

/-! ## A001326.P16168613736714008766

`A343097(A046092(n+2))`
-/

namespace A001326.P16168613736714008766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343097 (A046092 (n + 2)).toNat

end

end A001326.P16168613736714008766

/-!
# A001329: Number of nonisomorphic groupoids with n elements.

The programs for A001329, there is no canonical definition to state claims against.
-/

/-! ## A001329.P1706001692124285648

`A079183(A028310(n))+A001425(n)`
-/

namespace A001329.P1706001692124285648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079183 (A028310 n).toNat + A001425 n

end

end A001329.P1706001692124285648

/-! ## A001329.P4939628570529489854

`A079173(A028310(n))+A027851(n)`
-/

namespace A001329.P4939628570529489854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079173 (A028310 n).toNat + A027851 n

end

end A001329.P4939628570529489854

/-!
# A001332: a(n) = Bernoulli(2*n) * (2*n + 1)!.

The programs for A001332, there is no canonical definition to state claims against.
-/

/-! ## A001332.P6636784092748453942

`A129814(2*n)`
-/

namespace A001332.P6636784092748453942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129814 (2 * n)

end

end A001332.P6636784092748453942

/-! ## A001332.P5564093287644948104

`A129825(Δ[n²])`
-/

namespace A001332.P5564093287644948104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129825 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A001332.P5564093287644948104

/-! ## A001332.P2384496564149952850

`n!*A168136(n)`
-/

namespace A001332.P2384496564149952850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℤ) * A168136 n

end

end A001332.P2384496564149952850

/-! ## A001332.P17146306555467578185

`A048998(C(Δ[n²], 2))`
-/

namespace A001332.P17146306555467578185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048998 (Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 2)

end

end A001332.P17146306555467578185

/-! ## A001332.P15153448836904901721

`A080779(n*Δ[n²])`
-/

namespace A001332.P15153448836904901721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080779 ((n : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A001332.P15153448836904901721

/-!
# A001333: Pell-Lucas numbers: numerators of continued fraction convergents to sqrt(2).

The programs for A001333, the canonical program `A001333.P7655660048620087713` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001333 has offset 0).

The definition of A001333 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001333.P12829118462801325736

`ogf((1-x)/(1-2x-x^2))`
-/

namespace A001333.P12829118462801325736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1] [1, -2, -1] n

end

end A001333.P12829118462801325736

namespace A001333

/-- `ogf((1-x)/(1-2x-x^2))` -/
def P12829118462801325736.Spec : Prop :=
  ∀ n, P12829118462801325736.a n = A001333 n

/-- Found by the tactic `generating_function`. -/
theorem P12829118462801325736.correct : P12829118462801325736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001333, Nat.add_sub_cancel, A001333.P12829118462801325736.a, A001333.P7655660048620087713.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001333

/-! ## A001333.P7655660048620087713

`2*a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001333

/-- `2*a(n-1)+a(n-2)` -/
def P7655660048620087713.Spec : Prop :=
  ∀ n, (P7655660048620087713.a n : ℤ) = A001333 n

theorem P7655660048620087713.correct : P7655660048620087713.Spec := by
  intro n
  simp only [A001333]

end A001333

/-! ## A001333.P17384871083212477289

`a(n-1)+A052542(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A001333.P17384871083212477289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + A052542 (n - 1)

end

end A001333.P17384871083212477289

namespace A001333

/-- `a(n-1)+A052542(n-1)` -/
def P17384871083212477289.Spec : Prop :=
  ∀ n, P17384871083212477289.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17384871083212477289.correct : P17384871083212477289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P17384871083212477289.a, A001333.P7655660048620087713.a] [A052542, A052542.P15719751164566101536.a]

end A001333

/-! ## A001333.P6111364422265756676

`∑{#}[n, A122542(C(n+1, 2)+#)]`
-/

namespace A001333.P6111364422265756676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A122542 (Nat.choose (n + 1) 2 + k)

end

end A001333.P6111364422265756676

namespace A001333

/-- `∑{#}[n, A122542(C(n+1, 2)+#)]` -/
def P6111364422265756676.Spec : Prop :=
  ∀ n, P6111364422265756676.a n = A001333 n

end A001333

/-! ## A001333.P17914872139580672642

`∑{#}[n, A098158(C(n+1, 2)+#)*2^(n-#)]`
-/

namespace A001333.P17914872139580672642
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A098158 (Nat.choose (n + 1) 2 + k) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A001333.P17914872139580672642

namespace A001333

/-- `∑{#}[n, A098158(C(n+1, 2)+#)*2^(n-#)]` -/
def P17914872139580672642.Spec : Prop :=
  ∀ n, P17914872139580672642.a n = (A001333 n : ℚ)

end A001333

/-! ## A001333.P1206508144176161362

`lcm(2, a(n-1))+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001333.P1206508144176161362
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + a (n - 2)

end

end A001333.P1206508144176161362

namespace A001333

/-- `lcm(2, a(n-1))+a(n-2)` -/
def P1206508144176161362.Spec : Prop :=
  ∀ n, (P1206508144176161362.a n : ℤ) = A001333 n

end A001333

/-! ## A001333.P12793874231127298645

`∑{#}[floor(n/2), 2^#*C(n, 2*#)]`
-/

namespace A001333.P12793874231127298645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, 2 ^ k * Nat.choose n (2 * k)

end

end A001333.P12793874231127298645

namespace A001333

/-- `∑{#}[floor(n/2), 2^#*C(n, 2*#)]` -/
def P12793874231127298645.Spec : Prop :=
  ∀ n, (P12793874231127298645.a n : ℤ) = A001333 n

end A001333

/-! ## A001333.P8963628109718320606

`a(n-1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A001333.P8963628109718320606
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 2))

end

end A001333.P8963628109718320606

namespace A001333

/-- `a(n-1)+a(n-1)+a(n-2)` -/
def P8963628109718320606.Spec : Prop :=
  ∀ n, (P8963628109718320606.a n : ℤ) = A001333 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8963628109718320606.correct : P8963628109718320606.Spec := by
  intro n
  simp only [A001333, Nat.add_sub_cancel, A001333.P8963628109718320606.a, A001333.P7655660048620087713.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001333

/-! ## A001333.P18364903849486977208

`a(n-2)-a(n-1)/(1/2-1)` with `a(0)=1, a(1)=1`
-/

namespace A001333.P18364903849486977208
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A001333.P18364903849486977208

namespace A001333

/-- `a(n-2)-a(n-1)/(1/2-1)` -/
def P18364903849486977208.Spec : Prop :=
  ∀ n, P18364903849486977208.a n = (A001333 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P18364903849486977208.correct : P18364903849486977208.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001333] [A001333.P18364903849486977208.a, A001333.P7655660048620087713.a] []

end A001333

/-! ## A001333.P12039454707763563159

`abs(A123335(n))`
-/

namespace A001333.P12039454707763563159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A123335 n|

end

end A001333.P12039454707763563159

namespace A001333

/-- `abs(A123335(n))` -/
def P12039454707763563159.Spec : Prop :=
  ∀ n, P12039454707763563159.a n = A001333 n

end A001333

/-! ## A001333.P12412101964910402707

`A293004(n)+1`
-/

namespace A001333.P12412101964910402707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293004 n + 1

end

end A001333.P12412101964910402707

namespace A001333

/-- `A293004(n)+1` -/
def P12412101964910402707.Spec : Prop :=
  ∀ n, P12412101964910402707.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12412101964910402707.correct : P12412101964910402707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P12412101964910402707.a, A001333.P7655660048620087713.a] [A293004, A293004.P2859193245018456132.a]

end A001333

/-! ## A001333.P12154796423386196063

`A119016(2*n)`
-/

namespace A001333.P12154796423386196063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (2 * n)

end

end A001333.P12154796423386196063

namespace A001333

/-- `A119016(2*n)` -/
def P12154796423386196063.Spec : Prop :=
  ∀ n, P12154796423386196063.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12154796423386196063.correct : P12154796423386196063.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P12154796423386196063.a, A001333.P7655660048620087713.a] [A119016, A119016.P1320719277521536636.a]

end A001333

/-! ## A001333.P2019256577140179473

`or(1, A265278(n))`
-/

namespace A001333.P2019256577140179473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A265278 n)

end

end A001333.P2019256577140179473

namespace A001333

/-- `or(1, A265278(n))` -/
def P2019256577140179473.Spec : Prop :=
  ∀ n, P2019256577140179473.a n = A001333 n

end A001333

/-! ## A001333.P16439107436230892951

`A002965(Δ[n²])`
-/

namespace A001333.P16439107436230892951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A001333.P16439107436230892951

namespace A001333

/-- `A002965(Δ[n²])` -/
def P16439107436230892951.Spec : Prop :=
  ∀ n, P16439107436230892951.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16439107436230892951.correct : P16439107436230892951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P16439107436230892951.f1, A001333.P16439107436230892951.a, A001333.P7655660048620087713.a] [A002965, A002965.P15097078351005189053.a]

end A001333

/-! ## A001333.P516126885710956852

`2*A171842(n)-1`
-/

namespace A001333.P516126885710956852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A171842 n - 1

end

end A001333.P516126885710956852

namespace A001333

/-- `2*A171842(n)-1` -/
def P516126885710956852.Spec : Prop :=
  ∀ n, P516126885710956852.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P516126885710956852.correct : P516126885710956852.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P516126885710956852.a, A001333.P7655660048620087713.a] [A171842, A171842.P6024485262244088132.a]

end A001333

/-! ## A001333.P5321601976421955896

`A227972(3*n+1)`
-/

namespace A001333.P5321601976421955896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227972 (3 * n + 1)

end

end A001333.P5321601976421955896

namespace A001333

/-- `A227972(3*n+1)` -/
def P5321601976421955896.Spec : Prop :=
  ∀ n, P5321601976421955896.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5321601976421955896.correct : P5321601976421955896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P5321601976421955896.a, A001333.P7655660048620087713.a] [A227972, A227972.P12248958388698070839.a]

end A001333

/-! ## A001333.P7346808035470794866

`A249576(3*n+1)`
-/

namespace A001333.P7346808035470794866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (3 * n + 1)

end

end A001333.P7346808035470794866

namespace A001333

/-- `A249576(3*n+1)` -/
def P7346808035470794866.Spec : Prop :=
  ∀ n, P7346808035470794866.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7346808035470794866.correct : P7346808035470794866.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P7346808035470794866.a, A001333.P7655660048620087713.a] [A249576, A249576.P1518874828092032459.a]

end A001333

/-! ## A001333.P12340003821202730211

`abs(Δ[A215936(n+1)])`
-/

namespace A001333.P12340003821202730211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215936 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A001333.P12340003821202730211

namespace A001333

/-- `abs(Δ[A215936(n+1)])` -/
def P12340003821202730211.Spec : Prop :=
  ∀ n, P12340003821202730211.a n = A001333 n

end A001333

/-! ## A001333.P9504460926088569373

`A078057((n-1)%(n+1))`
-/

namespace A001333.P9504460926088569373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078057 (Int.tmod ((n : ℤ) - 1) (n + 1 : ℤ)).toNat

end

end A001333.P9504460926088569373

namespace A001333

/-- `A078057((n-1)%(n+1))` -/
def P9504460926088569373.Spec : Prop :=
  ∀ n, P9504460926088569373.a n = A001333 n

end A001333

/-! ## A001333.P13389924293331408055

`A163271(n)+a(n-1)` with `a(0)=1`
-/

namespace A001333.P13389924293331408055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A163271 n + a (n - 1)

end

end A001333.P13389924293331408055

namespace A001333

/-- `A163271(n)+a(n-1)` -/
def P13389924293331408055.Spec : Prop :=
  ∀ n, P13389924293331408055.a n = A001333 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13389924293331408055.correct : P13389924293331408055.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001333] [A001333.P13389924293331408055.a, A001333.P7655660048620087713.a] [A163271, A163271.P2867311970684229473.a]

end A001333

/-!
# A001334: Number of n-step self-avoiding walks on hexagonal [ =triangular ] lattice.

The programs for A001334, there is no canonical definition to state claims against.
-/

/-! ## A001334.P7508347646326643863

`A177238(n)-A001411(n)`
-/

namespace A001334.P7508347646326643863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177238 n - A001411 n

end

end A001334.P7508347646326643863

/-! ## A001334.P4547613487853691710

`A177238(n)-A046661(A028310(n))*A123932(n)`
-/

namespace A001334.P4547613487853691710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177238 n - A046661 (A028310 n).toNat * A123932 n

end

end A001334.P4547613487853691710

/-! ## A001334.P7792172337464566092

`A177238(n)-A040000(n)²*A046661(A028310(n))`
-/

namespace A001334.P7792172337464566092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177238 n - A040000 n ^ 2 * A046661 (A028310 n).toNat

end

end A001334.P7792172337464566092

/-! ## A001334.P2898855140378914234

`A177238(n)-A280560(n)²*A046661(A028310(n))`
-/

namespace A001334.P2898855140378914234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177238 n - A280560 n ^ 2 * A046661 (A028310 n).toNat

end

end A001334.P2898855140378914234

/-! ## A001334.P4037576644191405989

`A177238(n)-A046661(A123108(2*n))*A123932(n)`
-/

namespace A001334.P4037576644191405989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177238 n - A046661 (A123108 (2 * n)).toNat * A123932 n

end

end A001334.P4037576644191405989

/-!
# A001335: Number of n-step polygons on hexagonal lattice.

The programs for A001335, there is no canonical definition to state claims against.
-/

/-! ## A001335.P15858020610018508173

`A328081(round(sqrt(n)))*A337638(n)`
-/

namespace A001335.P15858020610018508173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328081 (SequenceMachineLib.roundAway (Real.sqrt (n : ℝ))).toNat * A337638 n

end

end A001335.P15858020610018508173

/-! ## A001335.P4869581438992467122

`A003418(n)*A319000(A008014(n))`
-/

namespace A001335.P4869581438992467122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003418 n * A319000 (A008014 n).toNat

end

end A001335.P4869581438992467122

/-! ## A001335.P4108010911959217784

`A178957(n)*A190427(A001692(n))`
-/

namespace A001335.P4108010911959217784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178957 n * A190427 (A001692 n).toNat

end

end A001335.P4108010911959217784

/-!
# A001336: Number of n-step self-avoiding walks on f.c.c. lattice.

The programs for A001336, there is no canonical definition to state claims against.
-/

/-! ## A001336.P7649340657315763265

`A040000(n)*A213453(n+1)`
-/

namespace A001336.P7649340657315763265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A213453 (n + 1)

end

end A001336.P7649340657315763265

/-! ## A001336.P1606486631599052227

`A108248(n)*A213453(n+1)`
-/

namespace A001336.P1606486631599052227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108248 n * A213453 (n + 1)

end

end A001336.P1606486631599052227

/-! ## A001336.P8755602168369728344

`lcm(A123932(n), A213453(n+1))`
-/

namespace A001336.P8755602168369728344
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A123932 n) (A213453 (n + 1))

end

end A001336.P8755602168369728344

/-! ## A001336.P10531429140895540389

`A087104(n+2)*A213453(n+1)`
-/

namespace A001336.P10531429140895540389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087104 (n + 2) * A213453 (n + 1)

end

end A001336.P10531429140895540389

/-!
# A001337: Number of n-step polygons on f.c.c. lattice.

The programs for A001337, there is no canonical definition to state claims against.
-/

/-! ## A001337.P1778336228724577532

`12*A173474(A002293(n))`
-/

namespace A001337.P1778336228724577532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  12 * A173474 (A002293 n).toNat

end

end A001337.P1778336228724577532

/-!
# A001338: -1 + Sum (k-1)! C(n,k), k = 1..n for n > 0, a(0) = 1.

The programs for A001338, there is no canonical definition to state claims against.
-/

/-! ## A001338.P12016926509888332792

`abs(∑[(n-1)*a(n-1)+1])` with `a(0)=-1`
-/

namespace A001338.P12016926509888332792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  ((n : ℤ) - 1) * f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A001338.P12016926509888332792

/-! ## A001338.P13351126670505924131

`abs(∑[1-(1-n)*a(n-1)])` with `a(0)=-1`
-/

namespace A001338.P13351126670505924131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  1 - (1 - (n : ℤ)) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A001338.P13351126670505924131

/-! ## A001338.P15457784814347222118

`∑[1+(n-1)*a(n-1)]` with `a(0)=1, a(1)=-1, a(2)=2`
-/

namespace A001338.P15457784814347222118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 2] fun n f1 =>
  1 + ((n : ℤ) - 1) * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001338.P15457784814347222118

/-! ## A001338.P13499189165878276756

`∑[lcm(1-a(n-1), n-1)+n]` with `a(0)=1, a(1)=-1, a(2)=2`
-/

namespace A001338.P13499189165878276756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 2] fun n f1 =>
  (Int.lcm (1 - f1 (n - 1)) ((n : ℤ) - 1) + n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001338.P13499189165878276756

/-! ## A001338.P14985444626534321744

`n*a(n-1)-(n-1)*a(n-2)+1` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A001338.P14985444626534321744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  (n : ℤ) * a (n - 1) - ((n : ℤ) - 1) * a (n - 2) + 1

end

end A001338.P14985444626534321744

/-! ## A001338.P16592938751222783982

`1-(n*(a(n-2)-a(n-1))-a(n-2))` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A001338.P16592938751222783982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n a =>
  1 - ((n : ℤ) * (a (n - 2) - a (n - 1)) - a (n - 2))

end

end A001338.P16592938751222783982

/-! ## A001338.P12710275451894557524

`abs(1-A002104(n))`
-/

namespace A001338.P12710275451894557524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A002104 n|

end

end A001338.P12710275451894557524

/-! ## A001338.P16599981461530455828

`A134824(n+1)+A002104(n)`
-/

namespace A001338.P16599981461530455828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134824 (n + 1) + A002104 n

end

end A001338.P16599981461530455828

/-! ## A001338.P8927256186490998451

`A000038(n)+A002104(n)-1`
-/

namespace A001338.P8927256186490998451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (A002104 n - 1)

end

end A001338.P8927256186490998451

/-!
# A001339: a(n) = Sum_{k=0..n} (k+1)! binomial(n,k).

The programs for A001339, the canonical program `A001339.P12050820502108330609` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001339 has offset 0).

The definition of A001339 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (#+1)!*C(n, #)]` (program `A001339.P12050820502108330609`, by `A001339.P12050820502108330609.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001339.P12050820502108330609

`∑{#}[n, (#+1)!*C(n, #)]`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001339

/-- `∑{#}[n, (#+1)!*C(n, #)]` -/
def P12050820502108330609.Spec : Prop :=
  ∀ n, (P12050820502108330609.a n : ℤ) = A001339 n

theorem P12050820502108330609.correct : P12050820502108330609.Spec := by
  intro n
  simp only [A001339]

end A001339

/-! ## A001339.P17921181115433538982

`∑{#}[n, A046716(C(n+1, 2)+#)*2^(n-#)]`
-/

namespace A001339.P17921181115433538982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A046716 (Nat.choose (n + 1) 2 + k) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A001339.P17921181115433538982

namespace A001339

/-- `∑{#}[n, A046716(C(n+1, 2)+#)*2^(n-#)]` -/
def P17921181115433538982.Spec : Prop :=
  ∀ n, P17921181115433538982.a n = (A001339 n : ℚ)

end A001339

/-! ## A001339.P17415424981437092374

`floor(Δ[e*n!])+1`
-/

namespace A001339.P17415424981437092374
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋ + 1

end

end A001339.P17415424981437092374

namespace A001339

/-- `floor(Δ[e*n!])+1` -/
def P17415424981437092374.Spec : Prop :=
  ∀ n, P17415424981437092374.a n = A001339 n

end A001339

/-! ## A001339.P15598329389998924285

`or(1, floor(Δ[e*n!]))`
-/

namespace A001339.P15598329389998924285
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊f1 (n + 1) - f1 n⌋

end

end A001339.P15598329389998924285

namespace A001339

/-- `or(1, floor(Δ[e*n!]))` -/
def P15598329389998924285.Spec : Prop :=
  ∀ n, P15598329389998924285.a n = A001339 n

end A001339

/-! ## A001339.P16066998650039989252

`xor(1, floor(Δ[e*n!]))`
-/

namespace A001339.P16066998650039989252
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ⌊f1 (n + 1) - f1 n⌋

end

end A001339.P16066998650039989252

namespace A001339

/-- `xor(1, floor(Δ[e*n!]))` -/
def P16066998650039989252.Spec : Prop :=
  ∀ n, P16066998650039989252.a n = A001339 n

end A001339

/-! ## A001339.P3358309994284359021

`Δ[∑{#}[n, n!/#!]]`
-/

namespace A001339.P3358309994284359021
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001339.P3358309994284359021

namespace A001339

/-- `Δ[∑{#}[n, n!/#!]]` -/
def P3358309994284359021.Spec : Prop :=
  ∀ n, P3358309994284359021.a n = (A001339 n : ℚ)

end A001339

/-! ## A001339.P9257025644854855637

`n!*∑[∑[1/n!]]`
-/

namespace A001339.P9257025644854855637
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001339.P9257025644854855637

namespace A001339

/-- `n!*∑[∑[1/n!]]` -/
def P9257025644854855637.Spec : Prop :=
  ∀ n, P9257025644854855637.a n = (A001339 n : ℚ)

end A001339

/-! ## A001339.P2601778093543304499

`Δ[n*(a(n-1)+1)]` with `a(0)=0`
-/

namespace A001339.P2601778093543304499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  n * (f1 (n - 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A001339.P2601778093543304499

namespace A001339

/-- `Δ[n*(a(n-1)+1)]` -/
def P2601778093543304499.Spec : Prop :=
  ∀ n, P2601778093543304499.a n = A001339 n

end A001339

/-! ## A001339.P16959465732753271703

`Δ[lcm(n, a(n-1))+n]` with `a(0)=0`
-/

namespace A001339.P16959465732753271703
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  Nat.lcm n (f1 (n - 1)) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A001339.P16959465732753271703

namespace A001339

/-- `Δ[lcm(n, a(n-1))+n]` -/
def P16959465732753271703.Spec : Prop :=
  ∀ n, P16959465732753271703.a n = A001339 n

end A001339

/-! ## A001339.P1473343430044470289

`-Δ[n*(a(n-1)-1)]` with `a(0)=0`
-/

namespace A001339.P1473343430044470289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) * (f1 (n - 1) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A001339.P1473343430044470289

namespace A001339

/-- `-Δ[n*(a(n-1)-1)]` -/
def P1473343430044470289.Spec : Prop :=
  ∀ n, P1473343430044470289.a n = A001339 n

end A001339

/-!
# A001340: E.g.f.: 2*exp(x)/(1-x)^3.

The programs for A001340, the canonical program `A001340.P16599940652130265904` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001340 has offset 0).

The definition of A001340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001340.P16599940652130265904

`2*A082030(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001340

/-- `2*A082030(n)` -/
def P16599940652130265904.Spec : Prop :=
  ∀ n, P16599940652130265904.a n = A001340 n

theorem P16599940652130265904.correct : P16599940652130265904.Spec := by
  intro n
  simp only [A001340]

end A001340

/-! ## A001340.P14202544543730909279

`floor(Δ[Δ[e*n!]])`
-/

namespace A001340.P14202544543730909279
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f1 (n + 1) - f1 n⌋

end

end A001340.P14202544543730909279

namespace A001340

/-- `floor(Δ[Δ[e*n!]])` -/
def P14202544543730909279.Spec : Prop :=
  ∀ n, P14202544543730909279.a n = A001340 n

end A001340

/-! ## A001340.P7550987825007212107

`Δ[Δ[∑{#}[n, n!/#!]]]`
-/

namespace A001340.P7550987825007212107
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001340.P7550987825007212107

namespace A001340

/-- `Δ[Δ[∑{#}[n, n!/#!]]]` -/
def P7550987825007212107.Spec : Prop :=
  ∀ n, P7550987825007212107.a n = (A001340 n : ℚ)

end A001340

/-! ## A001340.P1769243284171609792

`Δ[n!*∑[∑[1/n!]]]`
-/

namespace A001340.P1769243284171609792
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (Nat.factorial n : ℚ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n : ℚ) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001340.P1769243284171609792

namespace A001340

/-- `Δ[n!*∑[∑[1/n!]]]` -/
def P1769243284171609792.Spec : Prop :=
  ∀ n, P1769243284171609792.a n = (A001340 n : ℚ)

end A001340

/-! ## A001340.P5574117166239597039

`∑{#}[n, C(n, #)*(#+2)!]`
-/

namespace A001340.P5574117166239597039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial (k + 2)

end

end A001340.P5574117166239597039

namespace A001340

/-- `∑{#}[n, C(n, #)*(#+2)!]` -/
def P5574117166239597039.Spec : Prop :=
  ∀ n, (P5574117166239597039.a n : ℤ) = A001340 n

end A001340

/-! ## A001340.P10073463866181596836

`Δ[Δ[∑{#}[n, C(n, #)*#!]]]`
-/

namespace A001340.P10073463866181596836
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f3 n + 1), Nat.choose n k * Nat.factorial k

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001340.P10073463866181596836

namespace A001340

/-- `Δ[Δ[∑{#}[n, C(n, #)*#!]]]` -/
def P10073463866181596836.Spec : Prop :=
  ∀ n, P10073463866181596836.a n = A001340 n

end A001340

/-! ## A001340.P15863139468998980265

`Δ[Δ[n*(a(n-1)+1)]]` with `a(0)=0`
-/

namespace A001340.P15863139468998980265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  n * (f2 (n - 1) + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001340.P15863139468998980265

namespace A001340

/-- `Δ[Δ[n*(a(n-1)+1)]]` -/
def P15863139468998980265.Spec : Prop :=
  ∀ n, P15863139468998980265.a n = A001340 n

end A001340

/-! ## A001340.P15304923227075666806

`Δ[Δ[lcm(n, a(n-1))+n]]` with `a(0)=0`
-/

namespace A001340.P15304923227075666806
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  Nat.lcm n (f2 (n - 1)) + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001340.P15304923227075666806

namespace A001340

/-- `Δ[Δ[lcm(n, a(n-1))+n]]` -/
def P15304923227075666806.Spec : Prop :=
  ∀ n, P15304923227075666806.a n = A001340 n

end A001340

/-! ## A001340.P12718534285706156792

`Δ[Δ[n*a(n-1)-(n-2)]]` with `a(0)=2`
-/

namespace A001340.P12718534285706156792
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  (n : ℤ) * f2 (n - 1) - ((n : ℤ) - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001340.P12718534285706156792

namespace A001340

/-- `Δ[Δ[n*a(n-1)-(n-2)]]` -/
def P12718534285706156792.Spec : Prop :=
  ∀ n, P12718534285706156792.a n = A001340 n

end A001340

/-! ## A001340.P9848513278385454634

`∏[n+3-(n-1)/a(n-1)]` with `a(0)=2`
-/

namespace A001340.P9848513278385454634
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f1 =>
  (n + 3 : ℚ) - ((n : ℤ) - 1 : ℚ) / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A001340.P9848513278385454634

namespace A001340

/-- `∏[n+3-(n-1)/a(n-1)]` -/
def P9848513278385454634.Spec : Prop :=
  ∀ n, P9848513278385454634.a n = (A001340 n : ℚ)

end A001340

/-!
# A001341: Expansion of e.g.f. 6*exp(x)/(1-x)^4.

The programs for A001341, the canonical program `A001341.P10495814968844526569` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001341 has offset 0).

The definition of A001341 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001341.P10495814968844526569

`ceil(n!*(n^3+3*n²+5*n+2)*e)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001341

/-- `ceil(n!*(n^3+3*n²+5*n+2)*e)` -/
def P10495814968844526569.Spec : Prop :=
  ∀ n, P10495814968844526569.a n = A001341 n

theorem P10495814968844526569.correct : P10495814968844526569.Spec := by
  intro n
  simp only [A001341]

end A001341

/-! ## A001341.P10459431464872568827

`6*A095000(n)`
-/

namespace A001341.P10459431464872568827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A095000 n

end

end A001341.P10459431464872568827

namespace A001341

/-- `6*A095000(n)` -/
def P10459431464872568827.Spec : Prop :=
  ∀ n, P10459431464872568827.a n = A001341 n

end A001341

/-! ## A001341.P6097939090095847595

`Δ[Δ[floor(Δ[e*n!])]]`
-/

namespace A001341.P6097939090095847595
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊f3 (n + 1) - f3 n⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P6097939090095847595

namespace A001341

/-- `Δ[Δ[floor(Δ[e*n!])]]` -/
def P6097939090095847595.Spec : Prop :=
  ∀ n, P6097939090095847595.a n = A001341 n

end A001341

/-! ## A001341.P2591362516338395861

`∑{#}[n, C(n, #)*(#+3)!]`
-/

namespace A001341.P2591362516338395861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial (k + 3)

end

end A001341.P2591362516338395861

namespace A001341

/-- `∑{#}[n, C(n, #)*(#+3)!]` -/
def P2591362516338395861.Spec : Prop :=
  ∀ n, (P2591362516338395861.a n : ℤ) = A001341 n

end A001341

/-! ## A001341.P5424906422501041035

`Δ[Δ[Δ[∑{#}[n, n!/#!]]]]`
-/

namespace A001341.P5424906422501041035
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f4 n + 1), (Nat.factorial n : ℚ) / (Nat.factorial k : ℚ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P5424906422501041035

namespace A001341

/-- `Δ[Δ[Δ[∑{#}[n, n!/#!]]]]` -/
def P5424906422501041035.Spec : Prop :=
  ∀ n, P5424906422501041035.a n = (A001341 n : ℚ)

end A001341

/-! ## A001341.P3278838886057318717

`Δ[Δ[Δ[n*(a(n-1)+1)]]]` with `a(0)=0`
-/

namespace A001341.P3278838886057318717
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f3 =>
  n * (f3 (n - 1) + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P3278838886057318717

namespace A001341

/-- `Δ[Δ[Δ[n*(a(n-1)+1)]]]` -/
def P3278838886057318717.Spec : Prop :=
  ∀ n, P3278838886057318717.a n = A001341 n

end A001341

/-! ## A001341.P6537983243595842823

`Δ[A001340(n)]`
-/

namespace A001341.P6537983243595842823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001340 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P6537983243595842823

namespace A001341

/-- `Δ[A001340(n)]` -/
def P6537983243595842823.Spec : Prop :=
  ∀ n, P6537983243595842823.a n = A001341 n

end A001341

/-! ## A001341.P14812988043920156610

`Δ[Δ[A001339(n)]]`
-/

namespace A001341.P14812988043920156610
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001339 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P14812988043920156610

namespace A001341

/-- `Δ[Δ[A001339(n)]]` -/
def P14812988043920156610.Spec : Prop :=
  ∀ n, P14812988043920156610.a n = A001341 n

end A001341

/-! ## A001341.P4560113499574145049

`Δ[2*A082030(n)]`
-/

namespace A001341.P4560113499574145049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082030 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P4560113499574145049

namespace A001341

/-- `Δ[2*A082030(n)]` -/
def P4560113499574145049.Spec : Prop :=
  ∀ n, P4560113499574145049.a n = A001341 n

end A001341

/-! ## A001341.P6230055583330479854

`Δ[Δ[Δ[A000522(n)]]]`
-/

namespace A001341.P6230055583330479854
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000522 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001341.P6230055583330479854

namespace A001341

/-- `Δ[Δ[Δ[A000522(n)]]]` -/
def P6230055583330479854.Spec : Prop :=
  ∀ n, P6230055583330479854.a n = A001341 n

end A001341

/-!
# A001342: E.g.f.: 24*exp(x)/(1-x)^5.

The programs for A001342, the canonical program `A001342.P12426315628778309873` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001342 has offset 0).

The definition of A001342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001342.P2363750415410775645

`∑{#}[n, C(n, #)*(#+4)!]`
-/

namespace A001342.P2363750415410775645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose n k * Nat.factorial (k + 4)

end

end A001342.P2363750415410775645

namespace A001342

/-- `∑{#}[n, C(n, #)*(#+4)!]` -/
def P2363750415410775645.Spec : Prop :=
  ∀ n, (P2363750415410775645.a n : ℤ) = A001342 n

end A001342

/-! ## A001342.P12426315628778309873

`floor(n!*(n^4+6*n^3+17*n²+20*n+9)*e)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001342

/-- `floor(n!*(n^4+6*n^3+17*n²+20*n+9)*e)` -/
def P12426315628778309873.Spec : Prop :=
  ∀ n, P12426315628778309873.a n = A001342 n

theorem P12426315628778309873.correct : P12426315628778309873.Spec := by
  intro n
  simp only [A001342]

end A001342

/-! ## A001342.P2136706694141184607

`Δ[Δ[∏[n+3-(n-1)/a(n-1)]]]` with `a(0)=2`
-/

namespace A001342.P2136706694141184607
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.rec [2] fun n f3 =>
  (n + 3 : ℚ) - ((n : ℤ) - 1 : ℚ) / f3 (n - 1)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001342.P2136706694141184607

namespace A001342

/-- `Δ[Δ[∏[n+3-(n-1)/a(n-1)]]]` -/
def P2136706694141184607.Spec : Prop :=
  ∀ n, P2136706694141184607.a n = (A001342 n : ℚ)

end A001342

/-! ## A001342.P9715148610298880095

`Δ[A001341(n)]`
-/

namespace A001342.P9715148610298880095
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001341 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001342.P9715148610298880095

namespace A001342

/-- `Δ[A001341(n)]` -/
def P9715148610298880095.Spec : Prop :=
  ∀ n, P9715148610298880095.a n = A001342 n

end A001342

/-! ## A001342.P1594278330218038696

`Δ[Δ[A001340(n)]]`
-/

namespace A001342.P1594278330218038696
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001340 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001342.P1594278330218038696

namespace A001342

/-- `Δ[Δ[A001340(n)]]` -/
def P1594278330218038696.Spec : Prop :=
  ∀ n, P1594278330218038696.a n = A001342 n

end A001342

/-! ## A001342.P10616534392277067912

`Δ[6*A095000(n)]`
-/

namespace A001342.P10616534392277067912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  6 * A095000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001342.P10616534392277067912

namespace A001342

/-- `Δ[6*A095000(n)]` -/
def P10616534392277067912.Spec : Prop :=
  ∀ n, P10616534392277067912.a n = A001342 n

end A001342

/-! ## A001342.P17406821354903949148

`round(e*A001688(n))`
-/

namespace A001342.P17406821354903949148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.exp 1 * (A001688 n : ℝ))

end

end A001342.P17406821354903949148

namespace A001342

/-- `round(e*A001688(n))` -/
def P17406821354903949148.Spec : Prop :=
  ∀ n, P17406821354903949148.a n = A001342 n

end A001342

/-! ## A001342.P5356035645888048009

`Δ[Δ[Δ[A001339(n)]]]`
-/

namespace A001342.P5356035645888048009
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001339 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001342.P5356035645888048009

namespace A001342

/-- `Δ[Δ[Δ[A001339(n)]]]` -/
def P5356035645888048009.Spec : Prop :=
  ∀ n, P5356035645888048009.a n = A001342 n

end A001342

/-! ## A001342.P7120060374287296643

`Δ[Δ[2*A082030(n)]]`
-/

namespace A001342.P7120060374287296643
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082030 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001342.P7120060374287296643

namespace A001342

/-- `Δ[Δ[2*A082030(n)]]` -/
def P7120060374287296643.Spec : Prop :=
  ∀ n, P7120060374287296643.a n = A001342 n

end A001342

/-! ## A001342.P6597761066615072485

`A001341(n+1)-A001341(n)`
-/

namespace A001342.P6597761066615072485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001341 (n + 1) - A001341 n

end

end A001342.P6597761066615072485

namespace A001342

/-- `A001341(n+1)-A001341(n)` -/
def P6597761066615072485.Spec : Prop :=
  ∀ n, P6597761066615072485.a n = A001342 n

end A001342

/-!
# A001343: Number of (unordered) ways of making change for n cents using coins of 5, 10, 20, 50, 100 cents.

The programs for A001343, the canonical program `A001343.P10963800703982998926` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001343 has offset 0).

The definition of A001343 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4545 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001343.P10963800703982998926

`A001300(floor(n/2))*A079998(n)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A001343

/-- `A001300(floor(n/2))*A079998(n)` -/
def P10963800703982998926.Spec : Prop :=
  ∀ n, P10963800703982998926.a n = A001343 n

theorem P10963800703982998926.correct : P10963800703982998926.Spec := by
  intro n
  simp only [A001343]

end A001343

/-! ## A001343.P10609622673974974290

`A000064(A059995(n))*A079998(n)`
-/

namespace A001343.P10609622673974974290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000064 (A059995 n).toNat * A079998 n

end

end A001343.P10609622673974974290

namespace A001343

/-- `A000064(A059995(n))*A079998(n)` -/
def P10609622673974974290.Spec : Prop :=
  ∀ n, P10609622673974974290.a n = A001343 n

end A001343

/-! ## A001343.P14671907352279813315

`A001300(A028242(n))%(A079998(n)*A159554(n+1)+1)`
-/

namespace A001343.P14671907352279813315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001300 (A028242 n).toNat) (A079998 n * A159554 (n + 1) + 1)

end

end A001343.P14671907352279813315

namespace A001343

/-- `A001300(A028242(n))%(A079998(n)*A159554(n+1)+1)` -/
def P14671907352279813315.Spec : Prop :=
  ∀ n, P14671907352279813315.a n = A001343 n

end A001343

/-! ## A001343.P12558609237074643737

`A167439(A046775(n))`
-/

namespace A001343.P12558609237074643737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167439 (A046775 n).toNat

end

end A001343.P12558609237074643737

namespace A001343

/-- `A167439(A046775(n))` -/
def P12558609237074643737.Spec : Prop :=
  ∀ n, P12558609237074643737.a n = A001343 n

end A001343

/-! ## A001343.P12404568612066483285

`A064568(n+1)%A109009(n)`
-/

namespace A001343.P12404568612066483285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A064568 (n + 1)) (A109009 n)

end

end A001343.P12404568612066483285

namespace A001343

/-- `A064568(n+1)%A109009(n)` -/
def P12404568612066483285.Spec : Prop :=
  ∀ n, P12404568612066483285.a n = A001343 n

end A001343

/-!
# A001344: a(n) = Sum_{k=0..2} (n+k)! * C(2,k).

The programs for A001344, there is no canonical definition to state claims against.
-/

/-! ## A001344.P16492401140819187302

`(n+1)!+(2*n+1)*abs(1-n)!`
-/

namespace A001344.P16492401140819187302
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1) + (2 * n + 1) * Nat.factorial |1 - (n : ℤ)|.toNat

end

end A001344.P16492401140819187302

/-! ## A001344.P16164429530468411939

`A076571(∑[1+n]+2)`
-/

namespace A001344.P16164429530468411939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076571 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A001344.P16164429530468411939

/-! ## A001344.P3755341213726584565

`(n+1)*a(n-1)-2*A001048(n-1)` with `a(0)=2, a(1)=5`
-/

namespace A001344.P3755341213726584565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n a =>
  (n + 1 : ℤ) * a (n - 1) - 2 * A001048 (n - 1)

end

end A001344.P3755341213726584565

/-! ## A001344.P12059680481122854623

`A143122(A055998(n))+A000142(n)`
-/

namespace A001344.P12059680481122854623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143122 (A055998 n).toNat + A000142 n

end

end A001344.P12059680481122854623

/-! ## A001344.P18030823689869389522

`A180013(A133263(n))+A059171(n+2)`
-/

namespace A001344.P18030823689869389522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180013 (A133263 n).toNat + A059171 (n + 2)

end

end A001344.P18030823689869389522

/-!
# A001348: Mersenne numbers: 2^p - 1, where p is prime.

The programs for A001348, the canonical program `A001348.P1877427726897930232` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001348 has offset 1).

The definition of A001348 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001348.P8670671317754175176

`2^A000040(n+1)-1`
-/

namespace A001348.P8670671317754175176
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A000040 (n + 1) : ℤ) - 1

end

end A001348.P8670671317754175176

namespace A001348

/-- `2^A000040(n+1)-1` -/
def P8670671317754175176.Spec : Prop :=
  ∀ n, P8670671317754175176.a n = (A001348 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8670671317754175176.correct : P8670671317754175176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001348] [A001348.P8670671317754175176.a, A001348.P1877427726897930232.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000225, A000225.P6535533121115206393.a]

end A001348

/-! ## A001348.P1877427726897930232

`A000225(A000040(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001348

/-- `A000225(A000040(n+1))` -/
def P1877427726897930232.Spec : Prop :=
  ∀ n, P1877427726897930232.a n = A001348 (n + 1)

theorem P1877427726897930232.correct : P1877427726897930232.Spec := by
  intro n
  simp only [A001348, Nat.add_sub_cancel]

end A001348

/-! ## A001348.P2027195277005980043

`2^p?[comp[n²]]-1`
-/

namespace A001348.P2027195277005980043
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 1

end

end A001348.P2027195277005980043

namespace A001348

/-- `2^p?[comp[n²]]-1` -/
def P2027195277005980043.Spec : Prop :=
  ∀ n, P2027195277005980043.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P823787025888326105

`record[2^∑{p}[n+2, #]-1]`
-/

namespace A001348.P823787025888326105
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (∑ p ∈ Nat.primeFactors (f2 n), p) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001348.P823787025888326105

namespace A001348

/-- `record[2^∑{p}[n+2, #]-1]` -/
def P823787025888326105.Spec : Prop :=
  ∀ n, P823787025888326105.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P14072884285414728836

`record[∏{p}[n+2, 2^#-1]]`
-/

namespace A001348.P14072884285414728836
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((2 ^ p : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001348.P14072884285414728836

namespace A001348

/-- `record[∏{p}[n+2, 2^#-1]]` -/
def P14072884285414728836.Spec : Prop :=
  ∀ n, P14072884285414728836.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P17731558009873284610

`record[∑{p}[n-2, 2^#-1]]`
-/

namespace A001348.P17731558009873284610
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, ((2 ^ p : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001348.P17731558009873284610

namespace A001348

/-- `record[∑{p}[n-2, 2^#-1]]` -/
def P17731558009873284610.Spec : Prop :=
  ∀ n, P17731558009873284610.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P8835728542231143026

`Δ[A076793(n)]-1`
-/

namespace A001348.P8835728542231143026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A001348.P8835728542231143026

namespace A001348

/-- `Δ[A076793(n)]-1` -/
def P8835728542231143026.Spec : Prop :=
  ∀ n, P8835728542231143026.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P5348526474361757431

`Δ[A320877(n)]-1`
-/

namespace A001348.P5348526474361757431
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320877 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A001348.P5348526474361757431

namespace A001348

/-- `Δ[A320877(n)]-1` -/
def P5348526474361757431.Spec : Prop :=
  ∀ n, P5348526474361757431.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P13052949449117388579

`record[A063670(n+1)]`
-/

namespace A001348.P13052949449117388579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063670 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001348.P13052949449117388579

namespace A001348

/-- `record[A063670(n+1)]` -/
def P13052949449117388579.Spec : Prop :=
  ∀ n, P13052949449117388579.a n = A001348 (n + 1)

end A001348

/-! ## A001348.P4964390300306653538

`record[A019320(n+2)]`
-/

namespace A001348.P4964390300306653538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019320 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001348.P4964390300306653538

namespace A001348

/-- `record[A019320(n+2)]` -/
def P4964390300306653538.Spec : Prop :=
  ∀ n, P4964390300306653538.a n = A001348 (n + 1)

end A001348

/-!
# A001349: Number of simple connected graphs on n unlabeled nodes.

The programs for A001349, there is no canonical definition to state claims against.
-/

/-! ## A001349.P5054388140887099044

`A304311(∑[n])`
-/

namespace A001349.P5054388140887099044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304311 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001349.P5054388140887099044

/-! ## A001349.P4292417759426381859

`A201922(1+C(n, 2))`
-/

namespace A001349.P4292417759426381859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201922 (1 + Nat.choose n 2)

end

end A001349.P4292417759426381859

/-! ## A001349.P5021299016424708880

`A157051(n)+A005142(n)`
-/

namespace A001349.P5021299016424708880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157051 n + A005142 n

end

end A001349.P5021299016424708880

/-! ## A001349.P7362386223275131713

`A000088(n)-A000719(n)`
-/

namespace A001349.P7362386223275131713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000088 n - A000719 n

end

end A001349.P7362386223275131713

/-! ## A001349.P18336752756415621057

`A275165(n)-A274934(n)`
-/

namespace A001349.P18336752756415621057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275165 n - A274934 n

end

end A001349.P18336752756415621057

/-!
# A001350: Associated Mersenne numbers.

The programs for A001350, the canonical program `A001350.P9806914175357381787` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001350 has offset 0).

The definition of A001350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001350.P13137967183095898025

`ogf((x+x^3)/(1-x-2x^2+x^3+x^4))`
-/

namespace A001350.P13137967183095898025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, 1] [1, -1, -2, 1, 1] n

end

end A001350.P13137967183095898025

namespace A001350

/-- `ogf((x+x^3)/(1-x-2x^2+x^3+x^4))` -/
def P13137967183095898025.Spec : Prop :=
  ∀ n, P13137967183095898025.a n = A001350 n

/-- Found by the tactic `generating_function`. -/
theorem P13137967183095898025.correct : P13137967183095898025.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001350, Nat.add_sub_cancel, A001350.P13137967183095898025.a, A001350.P9806914175357381787.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A001350

/-! ## A001350.P9806914175357381787

`a(n-1)+a(n-2)+1-(-1)^n` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001350

/-- `a(n-1)+a(n-2)+1-(-1)^n` -/
def P9806914175357381787.Spec : Prop :=
  ∀ n, P9806914175357381787.a n = A001350 n

theorem P9806914175357381787.correct : P9806914175357381787.Spec := by
  intro n
  simp only [A001350]

end A001350

/-! ## A001350.P1248635347961924575

`∑{d}[n, A031367(#)]`
-/

namespace A001350.P1248635347961924575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A031367 d

end

end A001350.P1248635347961924575

namespace A001350

/-- `∑{d}[n, A031367(#)]` -/
def P1248635347961924575.Spec : Prop :=
  ∀ n, P1248635347961924575.a n = A001350 n

end A001350

/-! ## A001350.P13371028271798237784

`∑{d}[n, #*A060280(#)]`
-/

namespace A001350.P13371028271798237784
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A060280 d

end

end A001350.P13371028271798237784

namespace A001350

/-- `∑{d}[n, #*A060280(#)]` -/
def P13371028271798237784.Spec : Prop :=
  ∀ n, P13371028271798237784.a n = A001350 n

end A001350

/-! ## A001350.P11952598961831945718

`A000032(n)-1-(-1)^n`
-/

namespace A001350.P11952598961831945718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - 1 - (-1) ^ n

end

end A001350.P11952598961831945718

namespace A001350

/-- `A000032(n)-1-(-1)^n` -/
def P11952598961831945718.Spec : Prop :=
  ∀ n, P11952598961831945718.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11952598961831945718.correct : P11952598961831945718.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P11952598961831945718.a, A001350.P9806914175357381787.a] [A000032, A000032.P8352177345629330861.a]

end A001350

/-! ## A001350.P15184748276474802758

`a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=4`
-/

namespace A001350.P15184748276474802758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 4] fun n a =>
  a (n - 1) + 2 * a (n - 2) - a (n - 3) - a (n - 4)

end

end A001350.P15184748276474802758

namespace A001350

/-- `a(n-1)+2*a(n-2)-a(n-3)-a(n-4)` -/
def P15184748276474802758.Spec : Prop :=
  ∀ n, P15184748276474802758.a n = A001350 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15184748276474802758.correct : P15184748276474802758.Spec := by
  sequence_tactic Tactics.keepers_merged [A001350] [A001350.P15184748276474802758.a, A001350.P9806914175357381787.a] []

end A001350

/-! ## A001350.P10357664664342784054

`2*A074331(n)-A000045(n)`
-/

namespace A001350.P10357664664342784054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A074331 n - A000045 n

end

end A001350.P10357664664342784054

namespace A001350

/-- `2*A074331(n)-A000045(n)` -/
def P10357664664342784054.Spec : Prop :=
  ∀ n, P10357664664342784054.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10357664664342784054.correct : P10357664664342784054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P10357664664342784054.a, A001350.P9806914175357381787.a] [A000045, A000045.P11838749114346432762.a, A074331, A074331.P15331780069514350859.a]

end A001350

/-! ## A001350.P13400898879354923827

`sqrt(A152152(n))`
-/

namespace A001350.P13400898879354923827
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A152152 n : ℝ)

end

end A001350.P13400898879354923827

namespace A001350

/-- `sqrt(A152152(n))` -/
def P13400898879354923827.Spec : Prop :=
  ∀ n, P13400898879354923827.a n = (A001350 n : ℝ)

end A001350

/-! ## A001350.P8497808712479585601

`a(n-3)+2*(a(n-2)+1)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A001350.P8497808712479585601
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 3) + 2 * (a (n - 2) + 1)

end

end A001350.P8497808712479585601

namespace A001350

/-- `a(n-3)+2*(a(n-2)+1)` -/
def P8497808712479585601.Spec : Prop :=
  ∀ n, (P8497808712479585601.a n : ℤ) = A001350 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8497808712479585601.correct : P8497808712479585601.Spec := by
  sequence_tactic Tactics.keepers_merged [A001350] [A001350.P8497808712479585601.a, A001350.P9806914175357381787.a] []

end A001350

/-! ## A001350.P2933460607934326970

`a(n-2)+2+a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A001350.P2933460607934326970
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  a (n - 2) + 2 + (a (n - 2) + a (n - 3))

end

end A001350.P2933460607934326970

namespace A001350

/-- `a(n-2)+2+a(n-2)+a(n-3)` -/
def P2933460607934326970.Spec : Prop :=
  ∀ n, (P2933460607934326970.a n : ℤ) = A001350 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2933460607934326970.correct : P2933460607934326970.Spec := by
  sequence_tactic Tactics.keepers_merged [A001350] [A001350.P2933460607934326970.a, A001350.P9806914175357381787.a] []

end A001350

/-! ## A001350.P14143969392107027518

`A098600(n)-1`
-/

namespace A001350.P14143969392107027518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098600 n - 1

end

end A001350.P14143969392107027518

namespace A001350

/-- `A098600(n)-1` -/
def P14143969392107027518.Spec : Prop :=
  ∀ n, P14143969392107027518.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14143969392107027518.correct : P14143969392107027518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P14143969392107027518.a, A001350.P9806914175357381787.a] [A098600, A098600.P9313807844199052119.a]

end A001350

/-! ## A001350.P4058753861629997817

`A020878(n)-2`
-/

namespace A001350.P4058753861629997817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020878 n - 2

end

end A001350.P4058753861629997817

namespace A001350

/-- `A020878(n)-2` -/
def P4058753861629997817.Spec : Prop :=
  ∀ n, P4058753861629997817.a n = A001350 n

/-- Found by the tactic `unfold_references`. -/
theorem P4058753861629997817.correct : P4058753861629997817.Spec := by
  intro n
  simp only [A001350, Nat.add_sub_cancel, A001350.P4058753861629997817.a, A001350.P9806914175357381787.a, A020878, A020878.P2717610554730428774.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001350

/-! ## A001350.P14332765354339185399

`abs(A355021(n))-1`
-/

namespace A001350.P14332765354339185399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A355021 n| - 1

end

end A001350.P14332765354339185399

namespace A001350

/-- `abs(A355021(n))-1` -/
def P14332765354339185399.Spec : Prop :=
  ∀ n, P14332765354339185399.a n = A001350 n

end A001350

/-! ## A001350.P2685229859174893699

`A181716(n+1)-1`
-/

namespace A001350.P2685229859174893699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181716 (n + 1) - 1

end

end A001350.P2685229859174893699

namespace A001350

/-- `A181716(n+1)-1` -/
def P2685229859174893699.Spec : Prop :=
  ∀ n, P2685229859174893699.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2685229859174893699.correct : P2685229859174893699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P2685229859174893699.a, A001350.P9806914175357381787.a] [A181716, A181716.P17974223439602299086.a]

end A001350

/-! ## A001350.P4589046133923922596

`A000032(n)-and(2, gcd(2, n))`
-/

namespace A001350.P4589046133923922596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n - (Nat.land 2 (Nat.gcd 2 n) : ℤ)

end

end A001350.P4589046133923922596

namespace A001350

/-- `A000032(n)-and(2, gcd(2, n))` -/
def P4589046133923922596.Spec : Prop :=
  ∀ n, P4589046133923922596.a n = A001350 n

end A001350

/-! ## A001350.P3936681560069785223

`A000032(n-1)+a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A001350.P3936681560069785223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  A000032 (n - 1) + a (n - 2)

end

end A001350.P3936681560069785223

namespace A001350

/-- `A000032(n-1)+a(n-2)` -/
def P3936681560069785223.Spec : Prop :=
  ∀ n, P3936681560069785223.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3936681560069785223.correct : P3936681560069785223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P3936681560069785223.a, A001350.P9806914175357381787.a] [A000032, A000032.P8352177345629330861.a]

end A001350

/-! ## A001350.P1179478280864131272

`A014217(n)-A059841(n)`
-/

namespace A001350.P1179478280864131272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014217 n - A059841 n

end

end A001350.P1179478280864131272

namespace A001350

/-- `A014217(n)-A059841(n)` -/
def P1179478280864131272.Spec : Prop :=
  ∀ n, P1179478280864131272.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1179478280864131272.correct : P1179478280864131272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P1179478280864131272.a, A001350.P9806914175357381787.a] [A014217, A014217.P8659512784406286938.a, A059841, A059841.P7264174615531153985.a]

end A001350

/-! ## A001350.P9969931319507051956

`A000211(n)-A105397(n)`
-/

namespace A001350.P9969931319507051956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000211 n - A105397 n

end

end A001350.P9969931319507051956

namespace A001350

/-- `A000211(n)-A105397(n)` -/
def P9969931319507051956.Spec : Prop :=
  ∀ n, P9969931319507051956.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9969931319507051956.correct : P9969931319507051956.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P9969931319507051956.a, A001350.P9806914175357381787.a] [A000211, A000211.P1894842817277107205.a, A105397, A105397.P12786109591907576801.a]

end A001350

/-! ## A001350.P685649568913235549

`A001612(n)-A176040(n)`
-/

namespace A001350.P685649568913235549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001612 n - A176040 n

end

end A001350.P685649568913235549

namespace A001350

/-- `A001612(n)-A176040(n)` -/
def P685649568913235549.Spec : Prop :=
  ∀ n, P685649568913235549.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P685649568913235549.correct : P685649568913235549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P685649568913235549.a, A001350.P9806914175357381787.a] [A001612, A001612.P7920110830441227794.a, A176040, A176040.P15364412585203840205.a]

end A001350

/-! ## A001350.P12591927385940326090

`A169986(n)-A040001(n)`
-/

namespace A001350.P12591927385940326090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169986 n - A040001 n

end

end A001350.P12591927385940326090

namespace A001350

/-- `A169986(n)-A040001(n)` -/
def P12591927385940326090.Spec : Prop :=
  ∀ n, P12591927385940326090.a n = A001350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12591927385940326090.correct : P12591927385940326090.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001350] [A001350.P12591927385940326090.a, A001350.P9806914175357381787.a] [A040001, A040001.P3736219326973752799.a, A169986, A169986.P10622536737824008834.a]

end A001350

/-!
# A001351: Associated Mersenne numbers.

The programs for A001351, the canonical program `A001351.P8568811544619452365` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001351 has offset 0).

The definition of A001351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001351.P8568811544619452365

`a(n-1)-a(n-2)+3*a(n-3)-a(n-4)+a(n-5)-a(n-6)` with `a(0)=0, a(1)=1, a(2)=3, a(3)=1, a(4)=3, a(5)=11`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001351

/-- `a(n-1)-a(n-2)+3*a(n-3)-a(n-4)+a(n-5)-a(n-6)` -/
def P8568811544619452365.Spec : Prop :=
  ∀ n, P8568811544619452365.a n = A001351 n

theorem P8568811544619452365.correct : P8568811544619452365.Spec := by
  intro n
  simp only [A001351]

end A001351

/-!
# A001352: a(0) = 1, a(1) = 6, a(2) = 24; for n>=3, a(n) = 4a(n-1) - a(n-2).

The programs for A001352, the canonical program `A001352.P2806436871008791660` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001352 has offset 0).

The definition of A001352 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)` (program `A001352.P2806436871008791660`, by `A001352.P2806436871008791660.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001352.P13788490720800038302

`ogf((1+2x+x^2)/(1-4x+x^2))`
-/

namespace A001352.P13788490720800038302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 1] [1, -4, 1] n

end

end A001352.P13788490720800038302

namespace A001352

/-- `ogf((1+2x+x^2)/(1-4x+x^2))` -/
def P13788490720800038302.Spec : Prop :=
  ∀ n, P13788490720800038302.a n = A001352 n

/-- Found by the tactic `generating_function`. -/
theorem P13788490720800038302.correct : P13788490720800038302.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001352, Nat.add_sub_cancel, A001352.P13788490720800038302.a, A001352.P2806436871008791660.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001352

/-! ## A001352.P2806436871008791660

`4*a(n-1)-a(n-2)` with `a(0)=1, a(1)=6, a(2)=24`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001352

/-- `4*a(n-1)-a(n-2)` -/
def P2806436871008791660.Spec : Prop :=
  ∀ n, P2806436871008791660.a n = A001352 n

theorem P2806436871008791660.correct : P2806436871008791660.Spec := by
  intro n
  simp only [A001352]

end A001352

/-! ## A001352.P15650432676070217012

`record[lcm(6, a(n-1))-a(n-2)]` with `a(0)=1, a(1)=6`
-/

namespace A001352.P15650432676070217012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n f1 =>
  (Int.lcm 6 (f1 (n - 1)) : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001352.P15650432676070217012

namespace A001352

/-- `record[lcm(6, a(n-1))-a(n-2)]` -/
def P15650432676070217012.Spec : Prop :=
  ∀ n, P15650432676070217012.a n = A001352 n

end A001352

/-! ## A001352.P15681570470739963036

`record[Δ[A077238(n)]]`
-/

namespace A001352.P15681570470739963036
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077238 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001352.P15681570470739963036

namespace A001352

/-- `record[Δ[A077238(n)]]` -/
def P15681570470739963036.Spec : Prop :=
  ∀ n, P15681570470739963036.a n = A001352 n

end A001352

/-! ## A001352.P15738278718243852731

`abs(∑[∑[A294372(n)]])`
-/

namespace A001352.P15738278718243852731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294372 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A001352.P15738278718243852731

namespace A001352

/-- `abs(∑[∑[A294372(n)]])` -/
def P15738278718243852731.Spec : Prop :=
  ∀ n, P15738278718243852731.a n = A001352 n

end A001352

/-! ## A001352.P975527138541879564

`A234272(n)-A052530(n)`
-/

namespace A001352.P975527138541879564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234272 n - A052530 n

end

end A001352.P975527138541879564

namespace A001352

/-- `A234272(n)-A052530(n)` -/
def P975527138541879564.Spec : Prop :=
  ∀ n, P975527138541879564.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P975527138541879564.correct : P975527138541879564.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P975527138541879564.a, A001352.P2806436871008791660.a] [A052530, A052530.P4486985900610601816.a, A234272, A234272.P6511088581616772627.a]

end A001352

/-! ## A001352.P12366735277539438614

`A000007(n)+2*A005320(n)`
-/

namespace A001352.P12366735277539438614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + 2 * A005320 n

end

end A001352.P12366735277539438614

namespace A001352

/-- `A000007(n)+2*A005320(n)` -/
def P12366735277539438614.Spec : Prop :=
  ∀ n, P12366735277539438614.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12366735277539438614.correct : P12366735277539438614.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P12366735277539438614.a, A001352.P2806436871008791660.a] [A000007, A000007.P6599383543502402472.a, A005320, A005320.P13982231631067851633.a]

end A001352

/-! ## A001352.P8961143942811602829

`A234272(n)+2*A106707(n)`
-/

namespace A001352.P8961143942811602829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234272 n + 2 * A106707 n

end

end A001352.P8961143942811602829

namespace A001352

/-- `A234272(n)+2*A106707(n)` -/
def P8961143942811602829.Spec : Prop :=
  ∀ n, P8961143942811602829.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8961143942811602829.correct : P8961143942811602829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P8961143942811602829.a, A001352.P2806436871008791660.a] [A106707, A106707.P467990136795639028.a, A234272, A234272.P6511088581616772627.a, A001353, A001353.P13512861713370832559.a]

end A001352

/-! ## A001352.P16357227304551482623

`A234272(n)-2*A001353(n)`
-/

namespace A001352.P16357227304551482623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234272 n - 2 * A001353 n

end

end A001352.P16357227304551482623

namespace A001352

/-- `A234272(n)-2*A001353(n)` -/
def P16357227304551482623.Spec : Prop :=
  ∀ n, P16357227304551482623.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16357227304551482623.correct : P16357227304551482623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P16357227304551482623.a, A001352.P2806436871008791660.a] [A001353, A001353.P13512861713370832559.a, A234272, A234272.P6511088581616772627.a]

end A001352

/-! ## A001352.P17904794531554101493

`A234272(n)-A048788(2*n)`
-/

namespace A001352.P17904794531554101493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234272 n - A048788 (2 * n)

end

end A001352.P17904794531554101493

namespace A001352

/-- `A234272(n)-A048788(2*n)` -/
def P17904794531554101493.Spec : Prop :=
  ∀ n, P17904794531554101493.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17904794531554101493.correct : P17904794531554101493.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P17904794531554101493.a, A001352.P2806436871008791660.a] [A048788, A048788.P6090502968987335348.a, A234272, A234272.P6511088581616772627.a]

end A001352

/-! ## A001352.P136768079368739941

`record[A077238(n+1)-A077238(n)]`
-/

namespace A001352.P136768079368739941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077238 (n + 1) - A077238 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001352.P136768079368739941

namespace A001352

/-- `record[A077238(n+1)-A077238(n)]` -/
def P136768079368739941.Spec : Prop :=
  ∀ n, P136768079368739941.a n = A001352 n

end A001352

/-! ## A001352.P10735926726053458263

`A143642(A008486(n))+A005320(n)`
-/

namespace A001352.P10735926726053458263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143642 (A008486 n).toNat + A005320 n

end

end A001352.P10735926726053458263

namespace A001352

/-- `A143642(A008486(n))+A005320(n)` -/
def P10735926726053458263.Spec : Prop :=
  ∀ n, P10735926726053458263.a n = A001352 n

end A001352

/-! ## A001352.P3806278155479072883

`A106707(n)+A234272(n)-A001353(n)`
-/

namespace A001352.P3806278155479072883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106707 n + (A234272 n - A001353 n)

end

end A001352.P3806278155479072883

namespace A001352

/-- `A106707(n)+A234272(n)-A001353(n)` -/
def P3806278155479072883.Spec : Prop :=
  ∀ n, P3806278155479072883.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3806278155479072883.correct : P3806278155479072883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P3806278155479072883.a, A001352.P2806436871008791660.a] [A001353, A001353.P13512861713370832559.a, A106707, A106707.P467990136795639028.a, A234272, A234272.P6511088581616772627.a]

end A001352

/-! ## A001352.P4437290281675748767

`A001834(n)+A001834(n)%A001075(n)`
-/

namespace A001352.P4437290281675748767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n + Int.tmod (A001834 n) (A001075 n)

end

end A001352.P4437290281675748767

namespace A001352

/-- `A001834(n)+A001834(n)%A001075(n)` -/
def P4437290281675748767.Spec : Prop :=
  ∀ n, P4437290281675748767.a n = A001352 n

end A001352

/-! ## A001352.P6664630735102389545

`(6*A001353(n))^A001222(A008578(n+1))`
-/

namespace A001352.P6664630735102389545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (6 * A001353 n : ℚ) ^ (A001222 (A008578 (n + 1)).toNat : ℤ)

end

end A001352.P6664630735102389545

namespace A001352

/-- `(6*A001353(n))^A001222(A008578(n+1))` -/
def P6664630735102389545.Spec : Prop :=
  ∀ n, P6664630735102389545.a n = (A001352 n : ℚ)

end A001352

/-! ## A001352.P7599113480567417087

`Δ[A040000(n)+A003500(n)]-A003500(n)`
-/

namespace A001352.P7599113480567417087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A003500 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A003500 n

end

end A001352.P7599113480567417087

namespace A001352

/-- `Δ[A040000(n)+A003500(n)]-A003500(n)` -/
def P7599113480567417087.Spec : Prop :=
  ∀ n, P7599113480567417087.a n = A001352 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7599113480567417087.correct : P7599113480567417087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001352] [A001352.P7599113480567417087.f1, A001352.P7599113480567417087.a, A001352.P2806436871008791660.a] [A003500, A003500.P8204487719202750174.a, A040000, A040000.P13981935369101830614.a]

end A001352

/-!
# A001353: a(n) = 4*a(n-1) - a(n-2) with a(0) = 0, a(1) = 1.

The programs for A001353, the canonical program `A001353.P13512861713370832559` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001353 has offset 0).

The definition of A001353 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)` (program `A001353.P13512861713370832559`, by `A001353.P13512861713370832559.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A001353.P13214195231861655449

`ogf(x/(1-4x+x^2))`
-/

namespace A001353.P13214195231861655449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -4, 1] n

end

end A001353.P13214195231861655449

namespace A001353

/-- `ogf(x/(1-4x+x^2))` -/
def P13214195231861655449.Spec : Prop :=
  ∀ n, P13214195231861655449.a n = A001353 n

/-- Found by the tactic `generating_function`. -/
theorem P13214195231861655449.correct : P13214195231861655449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001353, Nat.add_sub_cancel, A001353.P13214195231861655449.a, A001353.P13512861713370832559.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001353

/-! ## A001353.P13512861713370832559

`4*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001353

/-- `4*a(n-1)-a(n-2)` -/
def P13512861713370832559.Spec : Prop :=
  ∀ n, P13512861713370832559.a n = A001353 n

theorem P13512861713370832559.correct : P13512861713370832559.Spec := by
  intro n
  simp only [A001353]

end A001353

/-! ## A001353.P1927558697070410710

`∑{#}[n-1, C(n+#, 2*#+1)*2^#]`
-/

namespace A001353.P1927558697070410710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, Nat.choose (n + k) (2 * k + 1) * 2 ^ k

end

end A001353.P1927558697070410710

namespace A001353

/-- `∑{#}[n-1, C(n+#, 2*#+1)*2^#]` -/
def P1927558697070410710.Spec : Prop :=
  ∀ n, (P1927558697070410710.a n : ℤ) = A001353 n

end A001353

/-! ## A001353.P11730478945450823117

`-A106707(n)`
-/

namespace A001353.P11730478945450823117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A106707 n

end

end A001353.P11730478945450823117

namespace A001353

/-- `-A106707(n)` -/
def P11730478945450823117.Spec : Prop :=
  ∀ n, P11730478945450823117.a n = A001353 n

/-- Found by the tactic `unfold_references`. -/
theorem P11730478945450823117.correct : P11730478945450823117.Spec := by
  intro n
  simp only [A001353, Nat.add_sub_cancel, A001353.P11730478945450823117.a, A001353.P13512861713370832559.a, A106707, A106707.P467990136795639028.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001353

/-! ## A001353.P1458639128789753587

`((2+sqrt(3))^n-(2-sqrt(3))^n)/(2*sqrt(3))`
-/

namespace A001353.P1458639128789753587
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((2 + Real.sqrt (3 : ℝ)) ^ n - (2 - Real.sqrt (3 : ℝ)) ^ n) / (2 * Real.sqrt (3 : ℝ))

end

end A001353.P1458639128789753587

namespace A001353

/-- `((2+sqrt(3))^n-(2-sqrt(3))^n)/(2*sqrt(3))` -/
def P1458639128789753587.Spec : Prop :=
  ∀ n, P1458639128789753587.a n = (A001353 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P1458639128789753587.correct : P1458639128789753587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A001353, Nat.add_sub_cancel, A001353.P1458639128789753587.a, A001353.P13512861713370832559.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A001353, Nat.add_sub_cancel, A001353.P1458639128789753587.a, A001353.P13512861713370832559.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A001353

/-! ## A001353.P4303469656190661344

`sqrt(A098301(n))`
-/

namespace A001353.P4303469656190661344
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A098301 n : ℝ)

end

end A001353.P4303469656190661344

namespace A001353

/-- `sqrt(A098301(n))` -/
def P4303469656190661344.Spec : Prop :=
  ∀ n, P4303469656190661344.a n = (A001353 n : ℝ)

end A001353

/-! ## A001353.P11071157066540211596

`sqrt((A001075(n)²-1)/3)`
-/

namespace A001353.P11071157066540211596
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A001075 n ^ 2 - 1 : ℚ) / 3 : ℝ)

end

end A001353.P11071157066540211596

namespace A001353

/-- `sqrt((A001075(n)²-1)/3)` -/
def P11071157066540211596.Spec : Prop :=
  ∀ n, P11071157066540211596.a n = (A001353 n : ℝ)

end A001353

/-! ## A001353.P14412804206703422652

`ceil((sqrt(3)+2)*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A001353.P14412804206703422652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  ⌈(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌉

end

end A001353.P14412804206703422652

namespace A001353

/-- `ceil((sqrt(3)+2)*a(n-1))` -/
def P14412804206703422652.Spec : Prop :=
  ∀ n, P14412804206703422652.a n = A001353 n

end A001353

/-! ## A001353.P5870635050964053879

`round((sqrt(3)+2)*a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A001353.P5870635050964053879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  SequenceMachineLib.roundAway ((Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ))

end

end A001353.P5870635050964053879

namespace A001353

/-- `round((sqrt(3)+2)*a(n-1))` -/
def P5870635050964053879.Spec : Prop :=
  ∀ n, P5870635050964053879.a n = A001353 n

end A001353

/-! ## A001353.P1124199664982979007

`-round(a(n-1)/(sqrt(3)-2))` with `a(0)=0, a(1)=1`
-/

namespace A001353.P1124199664982979007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  -SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (Real.sqrt (3 : ℝ) - 2))

end

end A001353.P1124199664982979007

namespace A001353

/-- `-round(a(n-1)/(sqrt(3)-2))` -/
def P1124199664982979007.Spec : Prop :=
  ∀ n, P1124199664982979007.a n = A001353 n

end A001353

/-! ## A001353.P16340362288535077640

`a(n-1)/(1/2)²-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A001353.P16340362288535077640
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - a (n - 2)

end

end A001353.P16340362288535077640

namespace A001353

/-- `a(n-1)/(1/2)²-a(n-2)` -/
def P16340362288535077640.Spec : Prop :=
  ∀ n, P16340362288535077640.a n = (A001353 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16340362288535077640.correct : P16340362288535077640.Spec := by
  sequence_tactic Tactics.offset_window_closers [A001353] [A001353.P16340362288535077640.a, A001353.P13512861713370832559.a] []

end A001353

/-! ## A001353.P3245201882243479823

`a(n-1)+a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A001353.P3245201882243479823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2))))

end

end A001353.P3245201882243479823

namespace A001353

/-- `a(n-1)+a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P3245201882243479823.Spec : Prop :=
  ∀ n, P3245201882243479823.a n = A001353 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3245201882243479823.correct : P3245201882243479823.Spec := by
  intro n
  simp only [A001353, Nat.add_sub_cancel, A001353.P3245201882243479823.a, A001353.P13512861713370832559.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001353

/-! ## A001353.P4691275543391478035

`a(n-1)-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` with `a(0)=0, a(1)=1`
-/

namespace A001353.P4691275543391478035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1) - a (n - 1))

end

end A001353.P4691275543391478035

namespace A001353

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1)-a(n-1))` -/
def P4691275543391478035.Spec : Prop :=
  ∀ n, P4691275543391478035.a n = A001353 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4691275543391478035.correct : P4691275543391478035.Spec := by
  intro n
  simp only [A001353, Nat.add_sub_cancel, A001353.P4691275543391478035.a, A001353.P13512861713370832559.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A001353

/-! ## A001353.P7887618222252730018

`abs(A106707(n))`
-/

namespace A001353.P7887618222252730018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A106707 n|

end

end A001353.P7887618222252730018

namespace A001353

/-- `abs(A106707(n))` -/
def P7887618222252730018.Spec : Prop :=
  ∀ n, P7887618222252730018.a n = A001353 n

end A001353

/-! ## A001353.P7895574949242223619

`Δ[A101879(n)]`
-/

namespace A001353.P7895574949242223619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101879 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A001353.P7895574949242223619

namespace A001353

/-- `Δ[A101879(n)]` -/
def P7895574949242223619.Spec : Prop :=
  ∀ n, P7895574949242223619.a n = A001353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7895574949242223619.correct : P7895574949242223619.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001353] [A001353.P7895574949242223619.f1, A001353.P7895574949242223619.a, A001353.P13512861713370832559.a] [A101879, A101879.P8864909696960729645.a]

end A001353

/-! ## A001353.P12257223413926633258

`A072110(n)-1`
-/

namespace A001353.P12257223413926633258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072110 n - 1

end

end A001353.P12257223413926633258

namespace A001353

/-- `A072110(n)-1` -/
def P12257223413926633258.Spec : Prop :=
  ∀ n, P12257223413926633258.a n = A001353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12257223413926633258.correct : P12257223413926633258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001353] [A001353.P12257223413926633258.a, A001353.P13512861713370832559.a] [A072110, A072110.P11874822658663533086.a]

end A001353

/-! ## A001353.P14245580962239011027

`A002530(2*n)`
-/

namespace A001353.P14245580962239011027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002530 (2 * n)

end

end A001353.P14245580962239011027

namespace A001353

/-- `A002530(2*n)` -/
def P14245580962239011027.Spec : Prop :=
  ∀ n, P14245580962239011027.a n = A001353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14245580962239011027.correct : P14245580962239011027.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001353] [A001353.P14245580962239011027.a, A001353.P13512861713370832559.a] [A002530, A002530.P2191391178083288675.a]

end A001353

/-! ## A001353.P18080141420281423753

`A249578(3*n)`
-/

namespace A001353.P18080141420281423753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249578 (3 * n)

end

end A001353.P18080141420281423753

namespace A001353

/-- `A249578(3*n)` -/
def P18080141420281423753.Spec : Prop :=
  ∀ n, P18080141420281423753.a n = A001353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18080141420281423753.correct : P18080141420281423753.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001353] [A001353.P18080141420281423753.a, A001353.P13512861713370832559.a] [A249578, A249578.P17689307767235872708.a]

end A001353

/-! ## A001353.P14135963281448852290

`∑[A001835(n)]-1`
-/

namespace A001353.P14135963281448852290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A001353.P14135963281448852290

namespace A001353

/-- `∑[A001835(n)]-1` -/
def P14135963281448852290.Spec : Prop :=
  ∀ n, P14135963281448852290.a n = A001353 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14135963281448852290.correct : P14135963281448852290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001353] [A001353.P14135963281448852290.f1, A001353.P14135963281448852290.a, A001353.P13512861713370832559.a] [A001835, A001835.P17952656133348368422.a]

end A001353

/-! ## A001353.P12327897997233633301

`A071954(n)/2-1`
-/

namespace A001353.P12327897997233633301
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071954 n : ℚ) / 2 - 1

end

end A001353.P12327897997233633301

namespace A001353

/-- `A071954(n)/2-1` -/
def P12327897997233633301.Spec : Prop :=
  ∀ n, P12327897997233633301.a n = (A001353 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12327897997233633301.correct : P12327897997233633301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001353] [A001353.P12327897997233633301.a, A001353.P13512861713370832559.a] [A071954, A071954.P12586908185354218137.a]

end A001353

/-!
# A001354: Coordination sequence for hyperbolic tessellation 3^7 (from triangle group (2,3,7)).

The programs for A001354, the canonical program `A001354.P1126506820623691267` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001354 has offset 0).

The definition of A001354 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001354.P1126506820623691267

`ogf((1+4x+x^2)/(1-3x+x^2))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001354

/-- `ogf((1+4x+x^2)/(1-3x+x^2))` -/
def P1126506820623691267.Spec : Prop :=
  ∀ n, P1126506820623691267.a n = A001354 n

theorem P1126506820623691267.correct : P1126506820623691267.Spec := by
  intro n
  simp only [A001354]

end A001354

/-! ## A001354.P17472519123629745476

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=-7, a(2)=0`
-/

namespace A001354.P17472519123629745476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -7, 0] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001354.P17472519123629745476

namespace A001354

/-- `record[a(n-2)-a(n-1)]` -/
def P17472519123629745476.Spec : Prop :=
  ∀ n, P17472519123629745476.a n = A001354 n

end A001354

/-! ## A001354.P4710988232052386028

`record[(7*A212804(n))^and(1, n)]`
-/

namespace A001354.P4710988232052386028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 * A212804 n) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001354.P4710988232052386028

namespace A001354

/-- `record[(7*A212804(n))^and(1, n)]` -/
def P4710988232052386028.Spec : Prop :=
  ∀ n, P4710988232052386028.a n = A001354 n

end A001354

/-! ## A001354.P1890221699751361465

`ceil(abs(7*A001906(n)-2/3))`
-/

namespace A001354.P1890221699751361465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|(7 * A001906 n : ℚ) - (2 : ℚ) / 3|⌉

end

end A001354.P1890221699751361465

namespace A001354

/-- `ceil(abs(7*A001906(n)-2/3))` -/
def P1890221699751361465.Spec : Prop :=
  ∀ n, P1890221699751361465.a n = A001354 n

end A001354

/-! ## A001354.P4810284162363116665

`floor(acot(n))+7*A000045(2*n)`
-/

namespace A001354.P4810284162363116665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊SequenceMachineLib.acot (n : ℝ)⌋ + 7 * A000045 (2 * n)

end

end A001354.P4810284162363116665

namespace A001354

/-- `floor(acot(n))+7*A000045(2*n)` -/
def P4810284162363116665.Spec : Prop :=
  ∀ n, P4810284162363116665.a n = A001354 n

end A001354

/-! ## A001354.P9464430518749278069

`A099857(n)+A001906(n)`
-/

namespace A001354.P9464430518749278069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099857 n + A001906 n

end

end A001354.P9464430518749278069

namespace A001354

/-- `A099857(n)+A001906(n)` -/
def P9464430518749278069.Spec : Prop :=
  ∀ n, P9464430518749278069.a n = A001354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9464430518749278069.correct : P9464430518749278069.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001354, Nat.add_sub_cancel, A001354.P9464430518749278069.a, A001354.P1126506820623691267.a, A001906, A001906.P15149022156944616941.a, A099857, A099857.P11834770020361606966.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 4, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 3, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A001354

/-! ## A001354.P15653788155860211503

`A099857(n)+Δ[A032908(n)]`
-/

namespace A001354.P15653788155860211503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099857 n + (f1 (n + 1) - f1 n)

end

end A001354.P15653788155860211503

namespace A001354

/-- `A099857(n)+Δ[A032908(n)]` -/
def P15653788155860211503.Spec : Prop :=
  ∀ n, P15653788155860211503.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15653788155860211503.correct : P15653788155860211503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P15653788155860211503.f1, A001354.P15653788155860211503.a, A001354.P1126506820623691267.a] [A032908, A032908.P15819255478356776617.a, A099857, A099857.P11834770020361606966.a]

end A001354

/-! ## A001354.P8081936098851448016

`record[gcd(A022090(n), A270010(n))]`
-/

namespace A001354.P8081936098851448016
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022090 n) (A270010 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001354.P8081936098851448016

namespace A001354

/-- `record[gcd(A022090(n), A270010(n))]` -/
def P8081936098851448016.Spec : Prop :=
  ∀ n, (P8081936098851448016.a n : ℤ) = A001354 n

end A001354

/-! ## A001354.P4891785923179629132

`A054888(n)+2*A001906(n)`
-/

namespace A001354.P4891785923179629132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054888 n + 2 * A001906 n

end

end A001354.P4891785923179629132

namespace A001354

/-- `A054888(n)+2*A001906(n)` -/
def P4891785923179629132.Spec : Prop :=
  ∀ n, P4891785923179629132.a n = A001354 n

end A001354

/-! ## A001354.P9035366175494883934

`A099857(n)+A000045(2*n)`
-/

namespace A001354.P9035366175494883934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099857 n + A000045 (2 * n)

end

end A001354.P9035366175494883934

namespace A001354

/-- `A099857(n)+A000045(2*n)` -/
def P9035366175494883934.Spec : Prop :=
  ∀ n, P9035366175494883934.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9035366175494883934.correct : P9035366175494883934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P9035366175494883934.a, A001354.P1126506820623691267.a] [A000045, A000045.P11838749114346432762.a, A099857, A099857.P11834770020361606966.a]

end A001354

/-! ## A001354.P15647859982514817896

`A099857(n)+A005013(2*n)`
-/

namespace A001354.P15647859982514817896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099857 n + A005013 (2 * n)

end

end A001354.P15647859982514817896

namespace A001354

/-- `A099857(n)+A005013(2*n)` -/
def P15647859982514817896.Spec : Prop :=
  ∀ n, P15647859982514817896.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15647859982514817896.correct : P15647859982514817896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P15647859982514817896.a, A001354.P1126506820623691267.a] [A005013, A005013.P6578864195411083068.a, A099857, A099857.P11834770020361606966.a]

end A001354

/-! ## A001354.P15473506742581024474

`A088305(n)+6*A001906(n)`
-/

namespace A001354.P15473506742581024474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n + 6 * A001906 n

end

end A001354.P15473506742581024474

namespace A001354

/-- `A088305(n)+6*A001906(n)` -/
def P15473506742581024474.Spec : Prop :=
  ∀ n, P15473506742581024474.a n = A001354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15473506742581024474.correct : P15473506742581024474.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001354, Nat.add_sub_cancel, A001354.P15473506742581024474.a, A001354.P1126506820623691267.a, A001906, A001906.P15149022156944616941.a, A088305, A088305.P15158109030213123408.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 4, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A001354

/-! ## A001354.P13749758725882006135

`A201157(n+1)+A111282(n+1)`
-/

namespace A001354.P13749758725882006135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201157 (n + 1) + A111282 (n + 1)

end

end A001354.P13749758725882006135

namespace A001354

/-- `A201157(n+1)+A111282(n+1)` -/
def P13749758725882006135.Spec : Prop :=
  ∀ n, P13749758725882006135.a n = A001354 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13749758725882006135.correct : P13749758725882006135.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001354, Nat.add_sub_cancel, A001354.P13749758725882006135.a, A001354.P1126506820623691267.a, A111282, A111282.P8020910357550751149.a, A201157, A201157.P16464963827805204860.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 4, 1] [1, -3, 1] [1] [1, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A001354

/-! ## A001354.P9908412374697345015

`A212804(2*n+1)+A099857(n)`
-/

namespace A001354.P9908412374697345015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 * n + 1) + A099857 n

end

end A001354.P9908412374697345015

namespace A001354

/-- `A212804(2*n+1)+A099857(n)` -/
def P9908412374697345015.Spec : Prop :=
  ∀ n, P9908412374697345015.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9908412374697345015.correct : P9908412374697345015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P9908412374697345015.a, A001354.P1126506820623691267.a] [A099857, A099857.P11834770020361606966.a, A212804, A212804.P11720252403142705008.a]

end A001354

/-! ## A001354.P4811562444377726368

`A097135(2*n)+A022087(2*n)`
-/

namespace A001354.P4811562444377726368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 (2 * n) + A022087 (2 * n)

end

end A001354.P4811562444377726368

namespace A001354

/-- `A097135(2*n)+A022087(2*n)` -/
def P4811562444377726368.Spec : Prop :=
  ∀ n, P4811562444377726368.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4811562444377726368.correct : P4811562444377726368.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P4811562444377726368.a, A001354.P1126506820623691267.a] [A022087, A022087.P15759272974687768527.a, A097135, A097135.P5878186799918296249.a, A000045, A000045.P11838749114346432762.a]

end A001354

/-! ## A001354.P10146273311066407266

`A270010(2*n)+A022090(2*n)`
-/

namespace A001354.P10146273311066407266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270010 (2 * n) + A022090 (2 * n)

end

end A001354.P10146273311066407266

namespace A001354

/-- `A270010(2*n)+A022090(2*n)` -/
def P10146273311066407266.Spec : Prop :=
  ∀ n, P10146273311066407266.a n = A001354 n

end A001354

/-! ## A001354.P4875464791021842409

`A203976(2*n)+A163733(2*(n+1))`
-/

namespace A001354.P4875464791021842409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203976 (2 * n) + A163733 (2 * (n + 1))

end

end A001354.P4875464791021842409

namespace A001354

/-- `A203976(2*n)+A163733(2*(n+1))` -/
def P4875464791021842409.Spec : Prop :=
  ∀ n, P4875464791021842409.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4875464791021842409.correct : P4875464791021842409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P4875464791021842409.a, A001354.P1126506820623691267.a] [A163733, A163733.P10566443872996321996.a, A203976, A203976.P1281983472835691840.a]

end A001354

/-! ## A001354.P15293692857393324487

`A097135(2*n)+2*A062114(2*n)`
-/

namespace A001354.P15293692857393324487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097135 (2 * n) + 2 * A062114 (2 * n)

end

end A001354.P15293692857393324487

namespace A001354

/-- `A097135(2*n)+2*A062114(2*n)` -/
def P15293692857393324487.Spec : Prop :=
  ∀ n, P15293692857393324487.a n = A001354 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15293692857393324487.correct : P15293692857393324487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001354] [A001354.P15293692857393324487.a, A001354.P1126506820623691267.a] [A062114, A062114.P6297935527570528798.a, A097135, A097135.P5878186799918296249.a]

end A001354

/-! ## A001354.P5067355391975006125

`A103609(A008574(n))+A099857(n)`
-/

namespace A001354.P5067355391975006125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A008574 n).toNat + A099857 n

end

end A001354.P5067355391975006125

namespace A001354

/-- `A103609(A008574(n))+A099857(n)` -/
def P5067355391975006125.Spec : Prop :=
  ∀ n, P5067355391975006125.a n = A001354 n

end A001354

/-! ## A001354.P8527660559066565169

`A103609(A016813(n))+A099857(n)`
-/

namespace A001354.P8527660559066565169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A016813 n).toNat + A099857 n

end

end A001354.P8527660559066565169

namespace A001354

/-- `A103609(A016813(n))+A099857(n)` -/
def P8527660559066565169.Spec : Prop :=
  ∀ n, P8527660559066565169.a n = A001354 n

end A001354

/-!
# A001355: Mix digits of Pi and e.

The programs for A001355, there is no canonical definition to state claims against.
-/

/-! ## A001355.P17729270152648284690

`A078424(∑[gcd(2, n)]-1)`
-/

namespace A001355.P17729270152648284690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078424 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A001355.P17729270152648284690

/-! ## A001355.P8798512651774687350

`A073212(A004526(n))-A104691(n+1)`
-/

namespace A001355.P8798512651774687350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073212 (A004526 n).toNat - A104691 (n + 1)

end

end A001355.P8798512651774687350

/-! ## A001355.P3028147091605433464

`A104691(xor(1, n)+1)`
-/

namespace A001355.P3028147091605433464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104691 (Nat.xor 1 n + 1)

end

end A001355.P3028147091605433464

/-!
# A001356: Dates at fortnightly intervals from Jan 01 in the Julian calendar.

The programs for A001356, there is no canonical definition to state claims against.
-/

/-! ## A001356.P6393165206121948632

`and(1, A063396(n+1))*A008686(2*n+1)`
-/

namespace A001356.P6393165206121948632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A063396 (n + 1)) * A008686 (2 * n + 1)

end

end A001356.P6393165206121948632

/-!
# A001357: Powers of 2 written in base 9.

The programs for A001357, there is no canonical definition to state claims against.
-/

/-! ## A001357.P14193199588189926216

`A007095(2^n)`
-/

namespace A001357.P14193199588189926216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (2 ^ n)

end

end A001357.P14193199588189926216

/-! ## A001357.P1028086928262126380

`A037479(2^n)`
-/

namespace A001357.P1028086928262126380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037479 (2 ^ n)

end

end A001357.P1028086928262126380

/-! ## A001357.P13508694489519923373

`A052382(2^n)`
-/

namespace A001357.P13508694489519923373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (2 ^ n)

end

end A001357.P13508694489519923373

/-! ## A001357.P3482271870784752904

`A052421(2^n)+1`
-/

namespace A001357.P3482271870784752904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052421 (2 ^ n) + 1

end

end A001357.P3482271870784752904

/-!
# A001358: Semiprimes (or biprimes): products of two primes.

The programs for A001358, the canonical program `A001358.P632087320844056370` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001358 has offset 1).

The definition of A001358 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088707, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A001358.P632087320844056370

`A088707(n+1)-1`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A001358

/-- `A088707(n+1)-1` -/
def P632087320844056370.Spec : Prop :=
  ∀ n, P632087320844056370.a n = A001358 (n + 1)

theorem P632087320844056370.correct : P632087320844056370.Spec := by
  intro n
  simp only [A001358, Nat.add_sub_cancel]

end A001358

/-! ## A001358.P16954911955839138021

`sqrt(A074985(1+n))`
-/

namespace A001358.P16954911955839138021
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A074985 (1 + n) : ℝ)

end

end A001358.P16954911955839138021

namespace A001358

/-- `sqrt(A074985(1+n))` -/
def P16954911955839138021.Spec : Prop :=
  ∀ n, P16954911955839138021.a n = (A001358 (n + 1) : ℝ)

end A001358

/-! ## A001358.P16105990084591506136

`A186621(1+n)+1`
-/

namespace A001358.P16105990084591506136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186621 (1 + n) + 1

end

end A001358.P16105990084591506136

namespace A001358

/-- `A186621(1+n)+1` -/
def P16105990084591506136.Spec : Prop :=
  ∀ n, P16105990084591506136.a n = A001358 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16105990084591506136.correct : P16105990084591506136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001358] [A001358.P16105990084591506136.a, A001358.P632087320844056370.a] [A088707, A088707.P7291141647877559993.a, A186621, A186621.P5089299060388261365.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, A056811, A056811.P3378557342044572151.a, A072613, A072613.P9908731566658722715.f2, A072613.P9908731566658722715.f1, A072613.P9908731566658722715.a]

end A001358

/-! ## A001358.P870859668787785455

`A075818(n+1)/2`
-/

namespace A001358.P870859668787785455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A075818 (n + 1) : ℚ) / 2

end

end A001358.P870859668787785455

namespace A001358

/-- `A075818(n+1)/2` -/
def P870859668787785455.Spec : Prop :=
  ∀ n, P870859668787785455.a n = (A001358 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P870859668787785455.correct : P870859668787785455.Spec := by
  intro n
  simp only [A001358, Nat.add_sub_cancel, A001358.P870859668787785455.a, A001358.P632087320844056370.a, A075818, A075818.P6886237212657486754.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, A056811, A056811.P3378557342044572151.a, A072613, A072613.P9908731566658722715.f2, A072613.P9908731566658722715.f1, A072613.P9908731566658722715.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001358

/-! ## A001358.P14276423792110382078

`fp[A072000(n+1)]+1`
-/

namespace A001358.P14276423792110382078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072000 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A001358.P14276423792110382078

namespace A001358

/-- `fp[A072000(n+1)]+1` -/
def P14276423792110382078.Spec : Prop :=
  ∀ n, (P14276423792110382078.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P13098257546548915317

`lt[0, A064911(n+1)]+1`
-/

namespace A001358.P13098257546548915317
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064911 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A001358.P13098257546548915317

namespace A001358

/-- `lt[0, A064911(n+1)]+1` -/
def P13098257546548915317.Spec : Prop :=
  ∀ n, (P13098257546548915317.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P15770872447837015159

`eq[2, A001222(n+1)]+1`
-/

namespace A001358.P15770872447837015159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001358.P15770872447837015159

namespace A001358

/-- `eq[2, A001222(n+1)]+1` -/
def P15770872447837015159.Spec : Prop :=
  ∀ n, (P15770872447837015159.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P7171960539939060279

`eq[2, A008481(n+1)]+1`
-/

namespace A001358.P7171960539939060279
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008481 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001358.P7171960539939060279

namespace A001358

/-- `eq[2, A008481(n+1)]+1` -/
def P7171960539939060279.Spec : Prop :=
  ∀ n, (P7171960539939060279.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P2079177856845046022

`eq[2, A033273(n+1)]+1`
-/

namespace A001358.P2079177856845046022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033273 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001358.P2079177856845046022

namespace A001358

/-- `eq[2, A033273(n+1)]+1` -/
def P2079177856845046022.Spec : Prop :=
  ∀ n, (P2079177856845046022.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P17631251855199181531

`eq[2, A050379(n+1)]+1`
-/

namespace A001358.P17631251855199181531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050379 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001358.P17631251855199181531

namespace A001358

/-- `eq[2, A050379(n+1)]+1` -/
def P17631251855199181531.Spec : Prop :=
  ∀ n, (P17631251855199181531.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P17122284967012233891

`eq[2, A342085(n+1)]+1`
-/

namespace A001358.P17122284967012233891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342085 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A001358.P17122284967012233891

namespace A001358

/-- `eq[2, A342085(n+1)]+1` -/
def P17122284967012233891.Spec : Prop :=
  ∀ n, (P17122284967012233891.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P8258762178056053439

`A175708(n+1)+1+n`
-/

namespace A001358.P8258762178056053439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175708 (n + 1) + 1 + (n : ℤ)

end

end A001358.P8258762178056053439

namespace A001358

/-- `A175708(n+1)+1+n` -/
def P8258762178056053439.Spec : Prop :=
  ∀ n, P8258762178056053439.a n = A001358 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P8258762178056053439.correct : P8258762178056053439.Spec := by
  intro n
  simp only [A001358, Nat.add_sub_cancel, A001358.P8258762178056053439.a, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A175708, A175708.P9200072279870982.a, A000027, A000027.P10331202704469894836.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, A056811, A056811.P3378557342044572151.a, A072613, A072613.P9908731566658722715.f2, A072613.P9908731566658722715.f1, A072613.P9908731566658722715.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001358

/-! ## A001358.P5027735081031153321

`A100493(n+1)-(n+1)`
-/

namespace A001358.P5027735081031153321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100493 (n + 1) - (n + 1 : ℤ)

end

end A001358.P5027735081031153321

namespace A001358

/-- `A100493(n+1)-(n+1)` -/
def P5027735081031153321.Spec : Prop :=
  ∀ n, P5027735081031153321.a n = A001358 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5027735081031153321.correct : P5027735081031153321.Spec := by
  intro n
  simp only [A001358, Nat.add_sub_cancel, A001358.P5027735081031153321.a, A001358.P632087320844056370.a, A088707, A088707.P7291141647877559993.a, A100493, A100493.P3342029395979233194.f1, A100493.P3342029395979233194.a, A072000, A072000.P3706059858088101648.a, A056811, A056811.P3378557342044572151.a, A072613, A072613.P9908731566658722715.f2, A072613.P9908731566658722715.f1, A072613.P9908731566658722715.a, A000196, A000196.P15434771586934192083.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001358

/-! ## A001358.P6733745627091609156

`A065516(n)+a(n-1)` with `a(0)=4`
-/

namespace A001358.P6733745627091609156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A065516 n + a (n - 1)

end

end A001358.P6733745627091609156

namespace A001358

/-- `A065516(n)+a(n-1)` -/
def P6733745627091609156.Spec : Prop :=
  ∀ n, P6733745627091609156.a n = A001358 (n + 1)

end A001358

/-! ## A001358.P8547266871295191198

`A118717(n)-a(n-1)` with `a(0)=4`
-/

namespace A001358.P8547266871295191198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A118717 n - a (n - 1)

end

end A001358.P8547266871295191198

namespace A001358

/-- `A118717(n)-a(n-1)` -/
def P8547266871295191198.Spec : Prop :=
  ∀ n, P8547266871295191198.a n = A001358 (n + 1)

end A001358

/-! ## A001358.P5382745371144265508

`eq[n, n-a(A001222(n))]` with `a(0)=1, a(1)=2`
-/

namespace A001358.P5382745371144265508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f2 =>
  (n : ℤ) - f2 (A001222 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A001358.P5382745371144265508

namespace A001358

/-- `eq[n, n-a(A001222(n))]` -/
def P5382745371144265508.Spec : Prop :=
  ∀ n, (P5382745371144265508.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P14624795144052884375

`filter[A344180(n), A064911(#)]`
-/

namespace A001358.P14624795144052884375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344180 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A001358.P14624795144052884375

namespace A001358

/-- `filter[A344180(n), A064911(#)]` -/
def P14624795144052884375.Spec : Prop :=
  ∀ n, P14624795144052884375.a n = A001358 (n + 1)

end A001358

/-! ## A001358.P521746778264395664

`∪[A099980(n), A099981(n)]`
-/

namespace A001358.P521746778264395664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099980 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099981 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001358.P521746778264395664

namespace A001358

/-- `∪[A099980(n), A099981(n)]` -/
def P521746778264395664.Spec : Prop :=
  ∀ n, (P521746778264395664.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P12614375381458527930

`∪[A006881(n+1), A033476(n)]`
-/

namespace A001358.P12614375381458527930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006881 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033476 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001358.P12614375381458527930

namespace A001358

/-- `∪[A006881(n+1), A033476(n)]` -/
def P12614375381458527930.Spec : Prop :=
  ∀ n, (P12614375381458527930.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P14400367087259882712

`∪[A089995(n+1), A033476(n)]`
-/

namespace A001358.P14400367087259882712
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089995 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033476 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A001358.P14400367087259882712

namespace A001358

/-- `∪[A089995(n+1), A033476(n)]` -/
def P14400367087259882712.Spec : Prop :=
  ∀ n, (P14400367087259882712.a n : ℤ) = A001358 (n + 1)

end A001358

/-! ## A001358.P15441967029015460634

`eq[2, ∑{e}[n+2, #]]+2`
-/

namespace A001358.P15441967029015460634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A001358.P15441967029015460634

namespace A001358

/-- `eq[2, ∑{e}[n+2, #]]+2` -/
def P15441967029015460634.Spec : Prop :=
  ∀ n, (P15441967029015460634.a n : ℤ) = A001358 (n + 1)

end A001358

/-!
# A001359: Lesser of twin primes.

The programs for A001359, the canonical program `A001359.P8865495035699438537` is in `Seq.B010.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001359 has offset 1).

The definition of A001359 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A077800, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A001359.P8865495035699438537

`A077800(2*n+1)`

The canonical program, it is in `Seq.B010.C000`.
-/

namespace A001359

/-- `A077800(2*n+1)` -/
def P8865495035699438537.Spec : Prop :=
  ∀ n, P8865495035699438537.a n = A001359 (n + 1)

theorem P8865495035699438537.correct : P8865495035699438537.Spec := by
  intro n
  simp only [A001359, Nat.add_sub_cancel]

end A001359

/-! ## A001359.P5091900008136736953

`A000040(A029707(n+1))`
-/

namespace A001359.P5091900008136736953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A029707 (n + 1)).toNat

end

end A001359.P5091900008136736953

namespace A001359

/-- `A000040(A029707(n+1))` -/
def P5091900008136736953.Spec : Prop :=
  ∀ n, P5091900008136736953.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P5361211192707744503

`A144834(1+n)+1`
-/

namespace A001359.P5361211192707744503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144834 (1 + n) + 1

end

end A001359.P5361211192707744503

namespace A001359

/-- `A144834(1+n)+1` -/
def P5361211192707744503.Spec : Prop :=
  ∀ n, P5361211192707744503.a n = A001359 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5361211192707744503.correct : P5361211192707744503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001359] [A001359.P5361211192707744503.a, A001359.P8865495035699438537.a] [A077800, A077800.P16009445446139691322.a, A144834, A144834.P8121320371945032170.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a]

end A001359

/-! ## A001359.P4441923474384279399

`A014574(1+n)-1`
-/

namespace A001359.P4441923474384279399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (1 + n) - 1

end

end A001359.P4441923474384279399

namespace A001359

/-- `A014574(1+n)-1` -/
def P4441923474384279399.Spec : Prop :=
  ∀ n, P4441923474384279399.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P5429482330893405519

`A006512(n+1)-2`
-/

namespace A001359.P5429482330893405519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1) - 2

end

end A001359.P5429482330893405519

namespace A001359

/-- `A006512(n+1)-2` -/
def P5429482330893405519.Spec : Prop :=
  ∀ n, P5429482330893405519.a n = A001359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5429482330893405519.correct : P5429482330893405519.Spec := by
  intro n
  simp only [A001359, Nat.add_sub_cancel, A001359.P5429482330893405519.a, A001359.P8865495035699438537.a, A006512, A006512.P8157243218962949380.a, A077800, A077800.P16009445446139691322.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001359

/-! ## A001359.P8620806606557200127

`A108605(n+1)/2`
-/

namespace A001359.P8620806606557200127
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A108605 (n + 1) : ℚ) / 2

end

end A001359.P8620806606557200127

namespace A001359

/-- `A108605(n+1)/2` -/
def P8620806606557200127.Spec : Prop :=
  ∀ n, P8620806606557200127.a n = (A001359 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8620806606557200127.correct : P8620806606557200127.Spec := by
  intro n
  simp only [A001359, Nat.add_sub_cancel, A001359.P8620806606557200127.a, A001359.P8865495035699438537.a, A077800, A077800.P16009445446139691322.a, A108605, A108605.P8129486271106036592.a, A096281, A096281.P9870488552655544131.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A001359

/-! ## A001359.P7317660375341321212

`or(1, A111166(n+1))`
-/

namespace A001359.P7317660375341321212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A111166 (n + 1))

end

end A001359.P7317660375341321212

namespace A001359

/-- `or(1, A111166(n+1))` -/
def P7317660375341321212.Spec : Prop :=
  ∀ n, P7317660375341321212.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P14103970900438442633

`floor(sqrt(A037074(n+1)))`
-/

namespace A001359.P14103970900438442633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A037074 (n + 1))

end

end A001359.P14103970900438442633

namespace A001359

/-- `floor(sqrt(A037074(n+1)))` -/
def P14103970900438442633.Spec : Prop :=
  ∀ n, P14103970900438442633.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P18263000136230379299

`floor(sqrt(A120875(n+1)))`
-/

namespace A001359.P18263000136230379299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A120875 (n + 1))

end

end A001359.P18263000136230379299

namespace A001359

/-- `floor(sqrt(A120875(n+1)))` -/
def P18263000136230379299.Spec : Prop :=
  ∀ n, P18263000136230379299.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P12728894855332238419

`sqrt(A075369(n+1))-1`
-/

namespace A001359.P12728894855332238419
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A075369 (n + 1) : ℝ) - 1

end

end A001359.P12728894855332238419

namespace A001359

/-- `sqrt(A075369(n+1))-1` -/
def P12728894855332238419.Spec : Prop :=
  ∀ n, P12728894855332238419.a n = (A001359 (n + 1) : ℝ)

end A001359

/-! ## A001359.P14169690339370959550

`2*A040040(n+1)-1`
-/

namespace A001359.P14169690339370959550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A040040 (n + 1) - 1

end

end A001359.P14169690339370959550

namespace A001359

/-- `2*A040040(n+1)-1` -/
def P14169690339370959550.Spec : Prop :=
  ∀ n, P14169690339370959550.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P17989335716532235242

`A054735(n+1)/2-1`
-/

namespace A001359.P17989335716532235242
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054735 (n + 1) : ℚ) / 2 - 1

end

end A001359.P17989335716532235242

namespace A001359

/-- `A054735(n+1)/2-1` -/
def P17989335716532235242.Spec : Prop :=
  ∀ n, P17989335716532235242.a n = (A001359 (n + 1) : ℚ)

end A001359

/-! ## A001359.P14240540149553117723

`A053319(n)+a(n-1)` with `a(0)=3`
-/

namespace A001359.P14240540149553117723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A053319 n + a (n - 1)

end

end A001359.P14240540149553117723

namespace A001359

/-- `A053319(n)+a(n-1)` -/
def P14240540149553117723.Spec : Prop :=
  ∀ n, P14240540149553117723.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P3608533656354618435

`A111166(n+1)+A000007(n)`
-/

namespace A001359.P3608533656354618435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111166 (n + 1) + A000007 n

end

end A001359.P3608533656354618435

namespace A001359

/-- `A111166(n+1)+A000007(n)` -/
def P3608533656354618435.Spec : Prop :=
  ∀ n, P3608533656354618435.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P15416328251902501341

`A107309(n)%A006512(n+1)`
-/

namespace A001359.P15416328251902501341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A107309 n) (A006512 (n + 1))

end

end A001359.P15416328251902501341

namespace A001359

/-- `A107309(n)%A006512(n+1)` -/
def P15416328251902501341.Spec : Prop :=
  ∀ n, P15416328251902501341.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P6714966365382852332

`A088175(n+1)+A084290(n+1)`
-/

namespace A001359.P6714966365382852332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088175 (n + 1) + A084290 (n + 1)

end

end A001359.P6714966365382852332

namespace A001359

/-- `A088175(n+1)+A084290(n+1)` -/
def P6714966365382852332.Spec : Prop :=
  ∀ n, P6714966365382852332.a n = A001359 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6714966365382852332.correct : P6714966365382852332.Spec := by
  intro n
  simp only [A001359, Nat.add_sub_cancel, A001359.P6714966365382852332.a, A001359.P8865495035699438537.a, A077800, A077800.P16009445446139691322.a, A084290, A084290.P2513378409261515287.a, A088175, A088175.P12781284401154350566.a, A096281, A096281.P9870488552655544131.a, A151799, A151799.P1836476777957611455.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008619, A008619.P16053834178911111118.a, A014574, A014574.P4587706211531852143.a, A129297, A129297.P6596998359982084627.f1, A129297.P6596998359982084627.f2, A129297.P6596998359982084627.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A001359

/-! ## A001359.P2558078263684274169

`A169643(n+1)+A029707(n+1)`
-/

namespace A001359.P2558078263684274169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169643 (n + 1) + A029707 (n + 1)

end

end A001359.P2558078263684274169

namespace A001359

/-- `A169643(n+1)+A029707(n+1)` -/
def P2558078263684274169.Spec : Prop :=
  ∀ n, P2558078263684274169.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P8367013853171507494

`A167132(n+1)+A135284(n+1)`
-/

namespace A001359.P8367013853171507494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167132 (n + 1) + A135284 (n + 1)

end

end A001359.P8367013853171507494

namespace A001359

/-- `A167132(n+1)+A135284(n+1)` -/
def P8367013853171507494.Spec : Prop :=
  ∀ n, P8367013853171507494.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P9201001701920629168

`A037074(n+1)/A006512(n+1)`
-/

namespace A001359.P9201001701920629168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A037074 (n + 1) : ℚ) / (A006512 (n + 1) : ℚ)

end

end A001359.P9201001701920629168

namespace A001359

/-- `A037074(n+1)/A006512(n+1)` -/
def P9201001701920629168.Spec : Prop :=
  ∀ n, P9201001701920629168.a n = (A001359 (n + 1) : ℚ)

end A001359

/-! ## A001359.P8814546774898710138

`A037074(n+1)%A014574(n+1)`
-/

namespace A001359.P8814546774898710138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A037074 (n + 1)) (A014574 (n + 1))

end

end A001359.P8814546774898710138

namespace A001359

/-- `A037074(n+1)%A014574(n+1)` -/
def P8814546774898710138.Spec : Prop :=
  ∀ n, P8814546774898710138.a n = A001359 (n + 1)

end A001359

/-! ## A001359.P16948611548781919504

`p?[p?[2*n+1]-2]`
-/

namespace A001359.P16948611548781919504
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A001359.P16948611548781919504

namespace A001359

/-- `p?[p?[2*n+1]-2]` -/
def P16948611548781919504.Spec : Prop :=
  ∀ n, P16948611548781919504.a n = A001359 (n + 1)

end A001359

/-!
# A001360: Crystal ball sequence for hyperbolic tessellation 3^7 (from triangle group (2,3,7)).

The programs for A001360, the canonical program `A001360.P6996103815826809280` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001360 has offset 0).

The definition of A001360 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001360.P6996103815826809280

`4*a(n-1)-4*a(n-2)+a(n-3)` with `a(0)=1, a(1)=8, a(2)=29`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001360

/-- `4*a(n-1)-4*a(n-2)+a(n-3)` -/
def P6996103815826809280.Spec : Prop :=
  ∀ n, P6996103815826809280.a n = A001360 n

theorem P6996103815826809280.correct : P6996103815826809280.Spec := by
  intro n
  simp only [A001360]

end A001360

/-! ## A001360.P2311942395589470275

`∑[ogf((1+4x+x^2)/(1-3x+x^2))]`
-/

namespace A001360.P2311942395589470275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 1] [1, -3, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001360.P2311942395589470275

namespace A001360

/-- `∑[ogf((1+4x+x^2)/(1-3x+x^2))]` -/
def P2311942395589470275.Spec : Prop :=
  ∀ n, P2311942395589470275.a n = A001360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2311942395589470275.correct : P2311942395589470275.Spec := by
  sequence_tactic Tactics.keepers_merged [A001360] [A001360.P2311942395589470275.f1, A001360.P2311942395589470275.a, A001360.P6996103815826809280.a] []

end A001360

/-! ## A001360.P7251499140904631024

`ogf((1+4x+x^2)/(1-4x+4x^2-x^3))`
-/

namespace A001360.P7251499140904631024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 1] [1, -4, 4, -1] n

end

end A001360.P7251499140904631024

namespace A001360

/-- `ogf((1+4x+x^2)/(1-4x+4x^2-x^3))` -/
def P7251499140904631024.Spec : Prop :=
  ∀ n, P7251499140904631024.a n = A001360 n

/-- Found by the tactic `generating_function`. -/
theorem P7251499140904631024.correct : P7251499140904631024.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A001360, Nat.add_sub_cancel, A001360.P7251499140904631024.a, A001360.P6996103815826809280.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A001360

/-! ## A001360.P7593477300428280976

`record[a(n-2)-(a(n-1)+6)]` with `a(0)=1, a(1)=1`
-/

namespace A001360.P7593477300428280976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - (f1 (n - 1) + 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001360.P7593477300428280976

namespace A001360

/-- `record[a(n-2)-(a(n-1)+6)]` -/
def P7593477300428280976.Spec : Prop :=
  ∀ n, P7593477300428280976.a n = A001360 n

end A001360

/-! ## A001360.P8205500358633111167

`record[a(n-2)-6-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A001360.P8205500358633111167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) - 6 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001360.P8205500358633111167

namespace A001360

/-- `record[a(n-2)-6-a(n-1)]` -/
def P8205500358633111167.Spec : Prop :=
  ∀ n, P8205500358633111167.a n = A001360 n

end A001360

/-! ## A001360.P14550978485273552164

`3*(a(n-1)+2)-a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A001360.P14550978485273552164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  3 * (a (n - 1) + 2) - a (n - 2)

end

end A001360.P14550978485273552164

namespace A001360

/-- `3*(a(n-1)+2)-a(n-2)` -/
def P14550978485273552164.Spec : Prop :=
  ∀ n, P14550978485273552164.a n = A001360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14550978485273552164.correct : P14550978485273552164.Spec := by
  sequence_tactic Tactics.keepers_merged [A001360] [A001360.P14550978485273552164.a, A001360.P6996103815826809280.a] []

end A001360

/-! ## A001360.P5704852685683563045

`3*a(n-1)-(a(n-2)-6)` with `a(0)=1, a(1)=8`
-/

namespace A001360.P5704852685683563045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  3 * a (n - 1) - (a (n - 2) - 6)

end

end A001360.P5704852685683563045

namespace A001360

/-- `3*a(n-1)-(a(n-2)-6)` -/
def P5704852685683563045.Spec : Prop :=
  ∀ n, P5704852685683563045.a n = A001360 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5704852685683563045.correct : P5704852685683563045.Spec := by
  sequence_tactic Tactics.keepers_merged [A001360] [A001360.P5704852685683563045.a, A001360.P6996103815826809280.a] []

end A001360

/-! ## A001360.P6714780970200194266

`∑[A001354(n)]`
-/

namespace A001360.P6714780970200194266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001354 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001360.P6714780970200194266

namespace A001360

/-- `∑[A001354(n)]` -/
def P6714780970200194266.Spec : Prop :=
  ∀ n, P6714780970200194266.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6714780970200194266.correct : P6714780970200194266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P6714780970200194266.f1, A001360.P6714780970200194266.a, A001360.P6996103815826809280.a] [A001354, A001354.P1126506820623691267.a]

end A001360

/-! ## A001360.P3036182500763619117

`∑[A022090(2*n)]+1`
-/

namespace A001360.P3036182500763619117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022090 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A001360.P3036182500763619117

namespace A001360

/-- `∑[A022090(2*n)]+1` -/
def P3036182500763619117.Spec : Prop :=
  ∀ n, P3036182500763619117.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3036182500763619117.correct : P3036182500763619117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P3036182500763619117.f1, A001360.P3036182500763619117.a, A001360.P6996103815826809280.a] [A022090, A022090.P11598192138682998904.a, A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P9462266082916524462

`A022090(2*n+1)-6`
-/

namespace A001360.P9462266082916524462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022090 (2 * n + 1) - 6

end

end A001360.P9462266082916524462

namespace A001360

/-- `A022090(2*n+1)-6` -/
def P9462266082916524462.Spec : Prop :=
  ∀ n, P9462266082916524462.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9462266082916524462.correct : P9462266082916524462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P9462266082916524462.a, A001360.P6996103815826809280.a] [A022090, A022090.P11598192138682998904.a, A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P15699186461283518032

`∑[7*A000045(2*n)]+1`
-/

namespace A001360.P15699186461283518032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A001360.P15699186461283518032

namespace A001360

/-- `∑[7*A000045(2*n)]+1` -/
def P15699186461283518032.Spec : Prop :=
  ∀ n, P15699186461283518032.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15699186461283518032.correct : P15699186461283518032.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P15699186461283518032.f1, A001360.P15699186461283518032.a, A001360.P6996103815826809280.a] [A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P10929524748659021138

`7*(A001519(n+1)-1)+1`
-/

namespace A001360.P10929524748659021138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * (A001519 (n + 1) - 1) + 1

end

end A001360.P10929524748659021138

namespace A001360

/-- `7*(A001519(n+1)-1)+1` -/
def P10929524748659021138.Spec : Prop :=
  ∀ n, P10929524748659021138.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10929524748659021138.correct : P10929524748659021138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P10929524748659021138.a, A001360.P6996103815826809280.a] [A001519, A001519.P3024448327137573148.a]

end A001360

/-! ## A001360.P15502930739658113350

`7*A000071(2*n+1)+1`
-/

namespace A001360.P15502930739658113350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A000071 (2 * n + 1) + 1

end

end A001360.P15502930739658113350

namespace A001360

/-- `7*A000071(2*n+1)+1` -/
def P15502930739658113350.Spec : Prop :=
  ∀ n, P15502930739658113350.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15502930739658113350.correct : P15502930739658113350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P15502930739658113350.a, A001360.P6996103815826809280.a] [A000071, A000071.P17543778731970887199.a, A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P12014749548407958430

`7*A000045(2*n+1)-6`
-/

namespace A001360.P12014749548407958430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A000045 (2 * n + 1) - 6

end

end A001360.P12014749548407958430

namespace A001360

/-- `7*A000045(2*n+1)-6` -/
def P12014749548407958430.Spec : Prop :=
  ∀ n, P12014749548407958430.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12014749548407958430.correct : P12014749548407958430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P12014749548407958430.a, A001360.P6996103815826809280.a] [A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P10519557884708805117

`A131326(2*n)+A131328(2*n)-1`
-/

namespace A001360.P10519557884708805117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131326 (2 * n) + (A131328 (2 * n) - 1)

end

end A001360.P10519557884708805117

namespace A001360

/-- `A131326(2*n)+A131328(2*n)-1` -/
def P10519557884708805117.Spec : Prop :=
  ∀ n, P10519557884708805117.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10519557884708805117.correct : P10519557884708805117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P10519557884708805117.a, A001360.P6996103815826809280.a] [A131326, A131326.P16360698779778793450.a, A131328, A131328.P755612913182361280.a]

end A001360

/-! ## A001360.P10037294565326318970

`A111721(2*n+1)-A187892(2*n)`
-/

namespace A001360.P10037294565326318970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111721 (2 * n + 1) - A187892 (2 * n)

end

end A001360.P10037294565326318970

namespace A001360

/-- `A111721(2*n+1)-A187892(2*n)` -/
def P10037294565326318970.Spec : Prop :=
  ∀ n, P10037294565326318970.a n = A001360 n

end A001360

/-! ## A001360.P7076321205342953757

`A111721(2*n)-A355020(2*n+1)`
-/

namespace A001360.P7076321205342953757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111721 (2 * n) - A355020 (2 * n + 1)

end

end A001360.P7076321205342953757

namespace A001360

/-- `A111721(2*n)-A355020(2*n+1)` -/
def P7076321205342953757.Spec : Prop :=
  ∀ n, P7076321205342953757.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7076321205342953757.correct : P7076321205342953757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P7076321205342953757.a, A001360.P6996103815826809280.a] [A111721, A111721.P8996990318149202434.a, A355020, A355020.P11655395210472108157.a, A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P11844444384894393969

`A000032(2*n)+A182415(2*n)-2`
-/

namespace A001360.P11844444384894393969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n) + (A182415 (2 * n) - 2)

end

end A001360.P11844444384894393969

namespace A001360

/-- `A000032(2*n)+A182415(2*n)-2` -/
def P11844444384894393969.Spec : Prop :=
  ∀ n, P11844444384894393969.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11844444384894393969.correct : P11844444384894393969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P11844444384894393969.a, A001360.P6996103815826809280.a] [A000032, A000032.P8352177345629330861.a, A182415, A182415.P17969464901256259987.a]

end A001360

/-! ## A001360.P12970955725401032467

`A022091(2*n+1)-A187179(2*n+1)`
-/

namespace A001360.P12970955725401032467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022091 (2 * n + 1) - A187179 (2 * n + 1)

end

end A001360.P12970955725401032467

namespace A001360

/-- `A022091(2*n+1)-A187179(2*n+1)` -/
def P12970955725401032467.Spec : Prop :=
  ∀ n, P12970955725401032467.a n = A001360 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12970955725401032467.correct : P12970955725401032467.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001360] [A001360.P12970955725401032467.a, A001360.P6996103815826809280.a] [A022091, A022091.P8466803900234881799.a, A187179, A187179.P8637583078986797248.a, A000045, A000045.P11838749114346432762.a]

end A001360

/-! ## A001360.P5550163309157849481

`A111721(2*n)+A019274(2*n+1)/2`
-/

namespace A001360.P5550163309157849481
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111721 (2 * n) : ℚ) + (A019274 (2 * n + 1) : ℚ) / 2

end

end A001360.P5550163309157849481

namespace A001360

/-- `A111721(2*n)+A019274(2*n+1)/2` -/
def P5550163309157849481.Spec : Prop :=
  ∀ n, P5550163309157849481.a n = (A001360 n : ℚ)

end A001360

/-!
# A001362: Number of ways of making change for n cents using coins of 1, 2, 4, 10 cents.

The programs for A001362, the canonical program `A001362.P13019333385858466504` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001362 has offset 0).

The definition of A001362 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001362.P13019333385858466504

`ogf(1/(1-x-x^2+x^3-x^4+x^5+x^6-x^7-x^10+x^11+x^12-x^13+x^14-x^15-x^16+x^17))`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001362

/-- `ogf(1/(1-x-x^2+x^3-x^4+x^5+x^6-x^7-x^10+x^11+x^12-x^13+x^14-x^15-x^16+x^17))` -/
def P13019333385858466504.Spec : Prop :=
  ∀ n, P13019333385858466504.a n = A001362 n

theorem P13019333385858466504.correct : P13019333385858466504.Spec := by
  intro n
  simp only [A001362]

end A001362

/-! ## A001362.P10475360964592361477

`A029013(or(1, n))`
-/

namespace A001362.P10475360964592361477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029013 (Nat.lor 1 n)

end

end A001362.P10475360964592361477

namespace A001362

/-- `A029013(or(1, n))` -/
def P10475360964592361477.Spec : Prop :=
  ∀ n, P10475360964592361477.a n = A001362 n

end A001362

/-! ## A001362.P13223363084705303633

`A001304(floor(n/2))`
-/

namespace A001362.P13223363084705303633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001304 ⌊(n : ℚ) / 2⌋.toNat

end

end A001362.P13223363084705303633

namespace A001362

/-- `A001304(floor(n/2))` -/
def P13223363084705303633.Spec : Prop :=
  ∀ n, P13223363084705303633.a n = A001362 n

end A001362

/-! ## A001362.P5790064510714717143

`A029146(A168233(n+2))`
-/

namespace A001362.P5790064510714717143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029146 (A168233 (n + 2)).toNat

end

end A001362.P5790064510714717143

namespace A001362

/-- `A029146(A168233(n+2))` -/
def P5790064510714717143.Spec : Prop :=
  ∀ n, P5790064510714717143.a n = A001362 n

end A001362

/-! ## A001362.P5972449585875301219

`A001299(5*floor(n/2))`
-/

namespace A001362.P5972449585875301219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001299 (5 * ⌊(n : ℚ) / 2⌋).toNat

end

end A001362.P5972449585875301219

namespace A001362

/-- `A001299(5*floor(n/2))` -/
def P5972449585875301219.Spec : Prop :=
  ∀ n, P5972449585875301219.a n = A001362 n

end A001362

/-! ## A001362.P1351157321097649697

`A029304(3*n)`
-/

namespace A001362.P1351157321097649697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029304 (3 * n)

end

end A001362.P1351157321097649697

namespace A001362

/-- `A029304(3*n)` -/
def P1351157321097649697.Spec : Prop :=
  ∀ n, P1351157321097649697.a n = A001362 n

end A001362

/-! ## A001362.P5310461004168116645

`A029354(A168286(n+2))`
-/

namespace A001362.P5310461004168116645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029354 (A168286 (n + 2)).toNat

end

end A001362.P5310461004168116645

namespace A001362

/-- `A029354(A168286(n+2))` -/
def P5310461004168116645.Spec : Prop :=
  ∀ n, P5310461004168116645.a n = A001362 n

end A001362

/-!
# A001363: Primes in ternary.

The programs for A001363, the canonical program `A001363.P2082699172038580249` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001363 has offset 1).

The definition of A001363 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001363.P2082699172038580249

`A007089(A000040(n+1))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001363

/-- `A007089(A000040(n+1))` -/
def P2082699172038580249.Spec : Prop :=
  ∀ n, P2082699172038580249.a n = A001363 (n + 1)

theorem P2082699172038580249.correct : P2082699172038580249.Spec := by
  intro n
  simp only [A001363, Nat.add_sub_cancel]

end A001363

/-! ## A001363.P15515117234609608574

`A007089(Δ[A007504(n)])`
-/

namespace A001363.P15515117234609608574
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007089 (f1 (n + 1) - f1 n).toNat

end

end A001363.P15515117234609608574

namespace A001363

/-- `A007089(Δ[A007504(n)])` -/
def P15515117234609608574.Spec : Prop :=
  ∀ n, P15515117234609608574.a n = A001363 (n + 1)

end A001363

/-!
# A001365: Expansion of 1/(1-x)^2/(1-x^2)/(1-x^6)/(1-x^12)/(1-x^24)/(1-x^48)/(1-x^60).

The programs for A001365, there is no canonical definition to state claims against.
-/

/-! ## A001365.P8994675893203433289

`∑[A278163(A114900(floor(n/2)))]`
-/

namespace A001365.P8994675893203433289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278163 (A114900 ⌊(n : ℚ) / 2⌋.toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001365.P8994675893203433289

/-!
# A001367: Solution to f(2) = 1, f(n) = sqrt(n) f(sqrt(n)) + n at values n = 2^2^i.

The programs for A001367, the canonical program `A001367.P5853590061337142348` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001367 has offset 0).

The definition of A001367 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001367.P5853590061337142348

`2^(2^n-1)*(2*n+1)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001367

/-- `2^(2^n-1)*(2*n+1)` -/
def P5853590061337142348.Spec : Prop :=
  ∀ n, P5853590061337142348.a n = (A001367 n : ℚ)

end A001367

/-! ## A001367.P14019139740331529207

`lcm(2^(2^n-1), Δ[n²])`
-/

namespace A001367.P14019139740331529207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((2 ^ n : ℤ) - 1 : ℤ))) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A001367.P14019139740331529207

namespace A001367

/-- `lcm(2^(2^n-1), Δ[n²])` -/
def P14019139740331529207.Spec : Prop :=
  ∀ n, (P14019139740331529207.a n : ℤ) = A001367 n

end A001367

/-! ## A001367.P6853570039007235652

`(2*n+1)*∏[a(n-1)²]` with `a(0)=1, a(1)=2`
-/

namespace A001367.P6853570039007235652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + 1) * (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A001367.P6853570039007235652

namespace A001367

/-- `(2*n+1)*∏[a(n-1)²]` -/
def P6853570039007235652.Spec : Prop :=
  ∀ n, (P6853570039007235652.a n : ℤ) = A001367 n

end A001367

/-! ## A001367.P4450629270753072683

`Δ[n²]*A001146(n)/2`
-/

namespace A001367.P4450629270753072683
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) * A001146 n : ℚ) / 2

end

end A001367.P4450629270753072683

namespace A001367

/-- `Δ[n²]*A001146(n)/2` -/
def P4450629270753072683.Spec : Prop :=
  ∀ n, P4450629270753072683.a n = (A001367 n : ℚ)

end A001367

/-!
# A001370: Sum of digits of 2^n.

The programs for A001370, the canonical program `A001370.P17131759642291135112` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001370 has offset 0).

The definition of A001370 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001370.P17131759642291135112

`A007953(2^n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001370

/-- `A007953(2^n)` -/
def P17131759642291135112.Spec : Prop :=
  ∀ n, P17131759642291135112.a n = A001370 n

theorem P17131759642291135112.correct : P17131759642291135112.Spec := by
  intro n
  simp only [A001370]

end A001370

/-! ## A001370.P6271469897220207437

`A066001(n)-A354618(n)`
-/

namespace A001370.P6271469897220207437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066001 n - A354618 n

end

end A001370.P6271469897220207437

namespace A001370

/-- `A066001(n)-A354618(n)` -/
def P6271469897220207437.Spec : Prop :=
  ∀ n, P6271469897220207437.a n = A001370 n

end A001370

/-! ## A001370.P11066437627186409208

`∑{digits}[A028909(n), #]`
-/

namespace A001370.P11066437627186409208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028909 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A001370.P11066437627186409208

namespace A001370

/-- `∑{digits}[A028909(n), #]` -/
def P11066437627186409208.Spec : Prop :=
  ∀ n, (P11066437627186409208.a n : ℤ) = A001370 n

end A001370

/-! ## A001370.P4658199710203934533

`∑{digits}[2^n, #]`
-/

namespace A001370.P4658199710203934533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x).sum

end

end A001370.P4658199710203934533

namespace A001370

/-- `∑{digits}[2^n, #]` -/
def P4658199710203934533.Spec : Prop :=
  ∀ n, (P4658199710203934533.a n : ℤ) = A001370 n

end A001370

/-! ## A001370.P5273061283097206046

`∑{digits}[A000225(n), #]+1`
-/

namespace A001370.P5273061283097206046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum + 1

end

end A001370.P5273061283097206046

namespace A001370

/-- `∑{digits}[A000225(n), #]+1` -/
def P5273061283097206046.Spec : Prop :=
  ∀ n, (P5273061283097206046.a n : ℤ) = A001370 n

end A001370

/-! ## A001370.P16669261528901988155

`A023443(∑{digits}[A000051(n), #])`
-/

namespace A001370.P16669261528901988155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A001370.P16669261528901988155

namespace A001370

/-- `A023443(∑{digits}[A000051(n), #])` -/
def P16669261528901988155.Spec : Prop :=
  ∀ n, P16669261528901988155.a n = A001370 n

end A001370

/-! ## A001370.P674845604446940873

`log2(∏{digits}[2^n, 2^#])`
-/

namespace A001370.P674845604446940873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => 2 ^ x).prod : ℕ) : ℝ)

end

end A001370.P674845604446940873

namespace A001370

/-- `log2(∏{digits}[2^n, 2^#])` -/
def P674845604446940873.Spec : Prop :=
  ∀ n, P674845604446940873.a n = (A001370 n : ℝ)

end A001370

/-!
# A001371: Number of n-bead necklaces with beads of 2 colors and primitive period n, when turning over is allowed.

The programs for A001371, there is no canonical definition to state claims against.
-/

/-! ## A001371.P13383717581279159430

`∑{d}[n+1, A054160(#-1)]`
-/

namespace A001371.P13383717581279159430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A054160 (d - 1)

end

end A001371.P13383717581279159430

/-! ## A001371.P6900920413849630338

`A000029(n)-A115119(n)`
-/

namespace A001371.P6900920413849630338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000029 n - A115119 n

end

end A001371.P6900920413849630338

/-! ## A001371.P16919601317861914318

`∑{d}[n+1, A008683(#)*A054158((n+1)/#-1)]`
-/

namespace A001371.P16919601317861914318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A054158 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ) - 1)).toNat

end

end A001371.P16919601317861914318

/-! ## A001371.P5486110934356297098

`A000029(n)+A057428(n)*A115119(n)`
-/

namespace A001371.P5486110934356297098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000029 n + A057428 n * A115119 n

end

end A001371.P5486110934356297098

/-! ## A001371.P11762067278600618173

`A029744(n+1)+A059076(n)-A115119(n)`
-/

namespace A001371.P11762067278600618173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 1) + (A059076 n - A115119 n)

end

end A001371.P11762067278600618173

/-! ## A001371.P2130826005488338268

`A000031(n)-(A115119(n)+A059076(n))`
-/

namespace A001371.P2130826005488338268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000031 n - (A115119 n + A059076 n)

end

end A001371.P2130826005488338268

/-! ## A001371.P955429433460228118

`∑{#}[n, (-1)^(n-#)*C(n, #)*A054195(#)]`
-/

namespace A001371.P955429433460228118
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A054195 k : ℚ)

end

end A001371.P955429433460228118

/-! ## A001371.P15287080709262049330

`A276550(∑[1-char[1]+n])`
-/

namespace A001371.P15287080709262049330
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276550 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A001371.P15287080709262049330

/-!
# A001372: Number of unlabeled mappings (or mapping patterns) from n points to themselves; number of unlabeled endofunctions.

The programs for A001372, there is no canonical definition to state claims against.
-/

/-! ## A001372.P5103217077411365830

`∑[A381123(n)]`
-/

namespace A001372.P5103217077411365830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381123 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001372.P5103217077411365830

/-! ## A001372.P13636847839879591669

`A126285(n)-A127911(n)`
-/

namespace A001372.P13636847839879591669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126285 n - A127911 n

end

end A001372.P13636847839879591669

/-! ## A001372.P9963222647350171167

`A126285(n)+A057428(n)*A127911(n)`
-/

namespace A001372.P9963222647350171167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126285 n + A057428 n * A127911 n

end

end A001372.P9963222647350171167

/-! ## A001372.P1259831787127237057

`A399663(∑[n]+n)`
-/

namespace A001372.P1259831787127237057
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399663 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A001372.P1259831787127237057

/-! ## A001372.P2278798738795832628

`A399664(n+∑[n])`
-/

namespace A001372.P2278798738795832628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399664 (n + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001372.P2278798738795832628

/-! ## A001372.P8005594842889690090

`A254529(n)/n!`
-/

namespace A001372.P8005594842889690090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254529 n : ℚ) / (Nat.factorial n : ℚ)

end

end A001372.P8005594842889690090

/-! ## A001372.P5342293973830056038

`A254529(n)/A000142(n)`
-/

namespace A001372.P5342293973830056038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254529 n : ℚ) / (A000142 n : ℚ)

end

end A001372.P5342293973830056038

/-! ## A001372.P1750731930377907808

`A254529(n)/A130850(A000217(n))`
-/

namespace A001372.P1750731930377907808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A254529 n : ℚ) / (A130850 (A000217 n).toNat : ℚ)

end

end A001372.P1750731930377907808

/-!
# A001373: Number of functional digraphs (digraphs of functions on n nodes where every node has outdegree 1 and loops of length 1 are forbidden).

The programs for A001373, there is no canonical definition to state claims against.
-/

/-! ## A001373.P7482324070371885899

`A001372(n)-A217896(n)%A217896(n+1)`
-/

namespace A001373.P7482324070371885899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001372 n - Int.tmod (A217896 n) (A217896 (n + 1))

end

end A001373.P7482324070371885899

/-! ## A001373.P18045296384024755848

`A001372(n)-A217896(n)%A127120(n)`
-/

namespace A001373.P18045296384024755848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001372 n - Int.tmod (A217896 n) (A127120 n)

end

end A001373.P18045296384024755848

/-! ## A001373.P17748653829248253014

`A259471(A000124(n))-A217896(n)`
-/

namespace A001373.P17748653829248253014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259471 (A000124 n).toNat - A217896 n

end

end A001373.P17748653829248253014

/-! ## A001373.P618086289078590229

`A362899(∑[n+2]-1)`
-/

namespace A001373.P618086289078590229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362899 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A001373.P618086289078590229

/-! ## A001373.P4683075328596650622

`A001372(n)-A217896(A055645(n))`
-/

namespace A001373.P4683075328596650622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001372 n - A217896 (A055645 n).toNat

end

end A001373.P4683075328596650622

/-!
# A001374: Number of relational systems on n nodes. Also number of directed 3-multigraphs with loops on n nodes.

The programs for A001374, there is no canonical definition to state claims against.
-/

/-! ## A001374.P4634027485290782120

`A003086(2*n+3)`
-/

namespace A001374.P4634027485290782120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003086 (2 * n + 3)

end

end A001374.P4634027485290782120

/-!
# A001381: Weight distribution of binary [ 48,24,12 ] quadratic residue code.

The programs for A001381, there is no canonical definition to state claims against.
-/

/-! ## A001381.P5375630835790752112

`A028384(A131098(n+1))+A028384(A008586(n))`
-/

namespace A001381.P5375630835790752112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028384 (A131098 (n + 1)).toNat + A028384 (A008586 n).toNat

end

end A001381.P5375630835790752112

/-! ## A001381.P12969745362616544610

`A028384(A008586(n))+A028384(A004280(2*n+1))`
-/

namespace A001381.P12969745362616544610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028384 (A008586 n).toNat + A028384 (A004280 (2 * n + 1)).toNat

end

end A001381.P12969745362616544610

/-! ## A001381.P2978174386253742404

`A028385(n)+A028384(abs(1-4*n))`
-/

namespace A001381.P2978174386253742404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028385 n + A028384 |1 - (4 * n : ℤ)|.toNat

end

end A001381.P2978174386253742404

/-!
# A001382: Weight distribution of ternary [ 24,12,9 ] quadratic residue code (also of Pless symmetry code).

The programs for A001382, there is no canonical definition to state claims against.
-/

/-! ## A001382.P5736546138311140107

`gcd(A105547(3*n+1), A105547(A061037(n+2)))`
-/

namespace A001382.P5736546138311140107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A105547 (3 * n + 1)) (A105547 (A061037 (n + 2)).toNat)

end

end A001382.P5736546138311140107

/-!
# A001383: Number of n-node rooted trees of height at most 3.

The programs for A001383, there is no canonical definition to state claims against.
-/

/-! ## A001383.P5320535773590041597

`A001384(n)-A000299(round(acot(n)+n))`
-/

namespace A001383.P5320535773590041597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n - A000299 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A001383.P5320535773590041597

/-! ## A001383.P11153844901941963500

`A001384(n)-A000299(A028310(n))`
-/

namespace A001383.P11153844901941963500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n - A000299 (A028310 n).toNat

end

end A001383.P11153844901941963500

/-! ## A001383.P11221057017921425657

`A001384(n)-A000299(A233583(n+1))`
-/

namespace A001383.P11221057017921425657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n - A000299 (A233583 (n + 1)).toNat

end

end A001383.P11221057017921425657

/-! ## A001383.P6845805149554521460

`A001384(n)+A000299(A028310(n))*A057428(n)`
-/

namespace A001383.P6845805149554521460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n + A000299 (A028310 n).toNat * A057428 n

end

end A001383.P6845805149554521460

/-! ## A001383.P16422714730516604528

`A001384(n)-A036643(A062399(n))`
-/

namespace A001383.P16422714730516604528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n - A036643 (A062399 n).toNat

end

end A001383.P16422714730516604528

/-!
# A001384: Number of n-node trees of height at most 4.

The programs for A001384, there is no canonical definition to state claims against.
-/

/-! ## A001384.P16454032561721437515

`A001383(n)+A000299(A028310(n))`
-/

namespace A001384.P16454032561721437515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001383 n + A000299 (A028310 n).toNat

end

end A001384.P16454032561721437515

/-! ## A001384.P6317171734642074027

`A001383(n)+A000299(A233583(n+1))`
-/

namespace A001384.P6317171734642074027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001383 n + A000299 (A233583 (n + 1)).toNat

end

end A001384.P6317171734642074027

/-! ## A001384.P17964063961273623729

`A001383(n)+A000299(A000007(n)+n)`
-/

namespace A001384.P17964063961273623729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001383 n + A000299 (A000007 n + (n : ℤ)).toNat

end

end A001384.P17964063961273623729

/-! ## A001384.P7169765055929224542

`A001385(n)-A000342(A028310(n))`
-/

namespace A001384.P7169765055929224542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001385 n - A000342 (A028310 n).toNat

end

end A001384.P7169765055929224542

/-! ## A001384.P9472912717446990747

`A001385(n)-A000342(A233583(n+1))`
-/

namespace A001384.P9472912717446990747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001385 n - A000342 (A233583 (n + 1)).toNat

end

end A001384.P9472912717446990747

/-! ## A001384.P14908742548230091315

`A001385(n)-A000342(A000007(n)+n)`
-/

namespace A001384.P14908742548230091315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001385 n - A000342 (A000007 n + (n : ℤ)).toNat

end

end A001384.P14908742548230091315

/-!
# A001385: Number of n-node trees of height at most 5.

The programs for A001385, there is no canonical definition to state claims against.
-/

/-! ## A001385.P2402140426717515483

`A001384(n)+A000342(floor(acot(n)+n))`
-/

namespace A001385.P2402140426717515483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n + A000342 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

end

end A001385.P2402140426717515483

/-! ## A001385.P15822098358120373247

`A001384(n)+A000342(A028310(n))`
-/

namespace A001385.P15822098358120373247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n + A000342 (A028310 n).toNat

end

end A001385.P15822098358120373247

/-! ## A001385.P12959712473534707554

`A001384(n)+A000342(A233583(n+1))`
-/

namespace A001385.P12959712473534707554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001384 n + A000342 (A233583 (n + 1)).toNat

end

end A001385.P12959712473534707554

/-! ## A001385.P13825839933768358253

`A034823(n)-A000393(A028310(n))`
-/

namespace A001385.P13825839933768358253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034823 n - A000393 (A028310 n).toNat

end

end A001385.P13825839933768358253

/-! ## A001385.P12986502087341605878

`A034823(n)-A000393(A233583(n+1))`
-/

namespace A001385.P12986502087341605878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034823 n - A000393 (A233583 (n + 1)).toNat

end

end A001385.P12986502087341605878

/-!
# A001386: Coordination sequence for 4-dimensional I-centered tetragonal orthogonal lattice.

The programs for A001386, the canonical program `A001386.P3145657325654465222` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001386 has offset 0).

The definition of A001386 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A001386.P3145657325654465222

`A035471(n)+4*n`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001386

/-- `A035471(n)+4*n` -/
def P3145657325654465222.Spec : Prop :=
  ∀ n, P3145657325654465222.a n = A001386 n

theorem P3145657325654465222.correct : P3145657325654465222.Spec := by
  intro n
  simp only [A001386]

end A001386

/-! ## A001386.P938857139884726695

`ceil(A007900(n)/3)+4*n`
-/

namespace A001386.P938857139884726695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A007900 n : ℚ) / 3⌉ + (4 * n : ℤ)

end

end A001386.P938857139884726695

namespace A001386

/-- `ceil(A007900(n)/3)+4*n` -/
def P938857139884726695.Spec : Prop :=
  ∀ n, P938857139884726695.a n = A001386 n

end A001386

/-! ## A001386.P9251676246261181024

`A152100(n)-(8*n²-6*n)`
-/

namespace A001386.P9251676246261181024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152100 n - ((8 * n ^ 2 : ℤ) - (6 * n : ℤ))

end

end A001386.P9251676246261181024

namespace A001386

/-- `A152100(n)-(8*n²-6*n)` -/
def P9251676246261181024.Spec : Prop :=
  ∀ n, P9251676246261181024.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9251676246261181024.correct : P9251676246261181024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P9251676246261181024.a, A001386.P3145657325654465222.a] [A035471, A035471.P11443095032712327449.a, A152100, A152100.P13212621274012771880.a]

end A001386

/-! ## A001386.P9683767660657935083

`A033547(n)+A008531(n)`
-/

namespace A001386.P9683767660657935083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033547 n + A008531 n

end

end A001386.P9683767660657935083

namespace A001386

/-- `A033547(n)+A008531(n)` -/
def P9683767660657935083.Spec : Prop :=
  ∀ n, P9683767660657935083.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9683767660657935083.correct : P9683767660657935083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P9683767660657935083.a, A001386.P3145657325654465222.a] [A008531, A008531.P6720789752039949472.a, A033547, A033547.P17955662495528661415.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-! ## A001386.P10021177787117824624

`A035597(n)+A008532(n)`
-/

namespace A001386.P10021177787117824624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035597 n + A008532 n

end

end A001386.P10021177787117824624

namespace A001386

/-- `A035597(n)+A008532(n)` -/
def P10021177787117824624.Spec : Prop :=
  ∀ n, P10021177787117824624.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10021177787117824624.correct : P10021177787117824624.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P10021177787117824624.a, A001386.P3145657325654465222.a] [A008532, A008532.P7941238656224235068.a, A035471, A035471.P11443095032712327449.a, A035597, A035597.P2877365526569650475.a]

end A001386

/-! ## A001386.P7784846704215074415

`A008529(n)-A035597(n)`
-/

namespace A001386.P7784846704215074415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008529 n - A035597 n

end

end A001386.P7784846704215074415

namespace A001386

/-- `A008529(n)-A035597(n)` -/
def P7784846704215074415.Spec : Prop :=
  ∀ n, P7784846704215074415.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7784846704215074415.correct : P7784846704215074415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P7784846704215074415.a, A001386.P3145657325654465222.a] [A008529, A008529.P1862183649986564800.a, A035471, A035471.P11443095032712327449.a, A035597, A035597.P2877365526569650475.a]

end A001386

/-! ## A001386.P16433106523443577436

`A019560(n)-A144965(n)`
-/

namespace A001386.P16433106523443577436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019560 n - A144965 n

end

end A001386.P16433106523443577436

namespace A001386

/-- `A019560(n)-A144965(n)` -/
def P16433106523443577436.Spec : Prop :=
  ∀ n, P16433106523443577436.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16433106523443577436.correct : P16433106523443577436.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P16433106523443577436.a, A001386.P3145657325654465222.a] [A019560, A019560.P6308997098226011224.a, A035471, A035471.P11443095032712327449.a, A144965, A144965.P16257968433978150562.a, A008412, A008412.P13878766666542366952.a, A005899, A005899.P4162979677913820766.a]

end A001386

/-! ## A001386.P9018703705187301935

`A008531(n)+2*A004006(n)`
-/

namespace A001386.P9018703705187301935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008531 n + 2 * A004006 n

end

end A001386.P9018703705187301935

namespace A001386

/-- `A008531(n)+2*A004006(n)` -/
def P9018703705187301935.Spec : Prop :=
  ∀ n, P9018703705187301935.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9018703705187301935.correct : P9018703705187301935.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P9018703705187301935.a, A001386.P3145657325654465222.a] [A004006, A004006.P3732720668660365450.a, A008531, A008531.P6720789752039949472.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-! ## A001386.P346839526701630942

`A008412(n)+2*A035597(n)`
-/

namespace A001386.P346839526701630942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008412 n + 2 * A035597 n

end

end A001386.P346839526701630942

namespace A001386

/-- `A008412(n)+2*A035597(n)` -/
def P346839526701630942.Spec : Prop :=
  ∀ n, P346839526701630942.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P346839526701630942.correct : P346839526701630942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P346839526701630942.a, A001386.P3145657325654465222.a] [A008412, A008412.P13878766666542366952.a, A035471, A035471.P11443095032712327449.a, A035597, A035597.P2877365526569650475.a, A005899, A005899.P4162979677913820766.a]

end A001386

/-! ## A001386.P5145884207210503561

`2*A008532(n)-A008412(n)`
-/

namespace A001386.P5145884207210503561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008532 n - A008412 n

end

end A001386.P5145884207210503561

namespace A001386

/-- `2*A008532(n)-A008412(n)` -/
def P5145884207210503561.Spec : Prop :=
  ∀ n, P5145884207210503561.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5145884207210503561.correct : P5145884207210503561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P5145884207210503561.a, A001386.P3145657325654465222.a] [A008412, A008412.P13878766666542366952.a, A008532, A008532.P7941238656224235068.a, A035471, A035471.P11443095032712327449.a, A005899, A005899.P4162979677913820766.a]

end A001386

/-! ## A001386.P6583009396047801187

`2*A008412(n)-A008574(n)`
-/

namespace A001386.P6583009396047801187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008412 n - A008574 n

end

end A001386.P6583009396047801187

namespace A001386

/-- `2*A008412(n)-A008574(n)` -/
def P6583009396047801187.Spec : Prop :=
  ∀ n, P6583009396047801187.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6583009396047801187.correct : P6583009396047801187.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P6583009396047801187.a, A001386.P3145657325654465222.a] [A008412, A008412.P13878766666542366952.a, A008574, A008574.P1300280032690682112.a, A035471, A035471.P11443095032712327449.a, A005899, A005899.P4162979677913820766.a]

end A001386

/-! ## A001386.P18884808325078699

`(A008532(n)+A008529(n))/2`
-/

namespace A001386.P18884808325078699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008532 n + A008529 n : ℚ) / 2

end

end A001386.P18884808325078699

namespace A001386

/-- `(A008532(n)+A008529(n))/2` -/
def P18884808325078699.Spec : Prop :=
  ∀ n, P18884808325078699.a n = (A001386 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18884808325078699.correct : P18884808325078699.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P18884808325078699.a, A001386.P3145657325654465222.a] [A008529, A008529.P1862183649986564800.a, A008532, A008532.P7941238656224235068.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-! ## A001386.P12594065274591330671

`∑[2*A008527(n)]-A008527(n)`
-/

namespace A001386.P12594065274591330671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008527 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A008527 n

end

end A001386.P12594065274591330671

namespace A001386

/-- `∑[2*A008527(n)]-A008527(n)` -/
def P12594065274591330671.Spec : Prop :=
  ∀ n, P12594065274591330671.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12594065274591330671.correct : P12594065274591330671.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P12594065274591330671.f1, A001386.P12594065274591330671.a, A001386.P3145657325654465222.a] [A008527, A008527.P465163722049944829.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-! ## A001386.P5982432240549334852

`A130824(A004273(n))+∑[A113127(n)²]`
-/

namespace A001386.P5982432240549334852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113127 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130824 (A004273 n).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001386.P5982432240549334852

namespace A001386

/-- `A130824(A004273(n))+∑[A113127(n)²]` -/
def P5982432240549334852.Spec : Prop :=
  ∀ n, P5982432240549334852.a n = A001386 n

end A001386

/-! ## A001386.P1903585860343206697

`A006071(2*n+1)-(8*n²-6*n)`
-/

namespace A001386.P1903585860343206697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006071 (2 * n + 1) - ((8 * n ^ 2 : ℤ) - (6 * n : ℤ))

end

end A001386.P1903585860343206697

namespace A001386

/-- `A006071(2*n+1)-(8*n²-6*n)` -/
def P1903585860343206697.Spec : Prop :=
  ∀ n, P1903585860343206697.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1903585860343206697.correct : P1903585860343206697.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P1903585860343206697.a, A001386.P3145657325654465222.a] [A006071, A006071.P736388771912850176.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-! ## A001386.P17506464971650708415

`A008458(n)+A005900(2*n)`
-/

namespace A001386.P17506464971650708415
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n + A005900 (2 * n)

end

end A001386.P17506464971650708415

namespace A001386

/-- `A008458(n)+A005900(2*n)` -/
def P17506464971650708415.Spec : Prop :=
  ∀ n, P17506464971650708415.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17506464971650708415.correct : P17506464971650708415.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P17506464971650708415.a, A001386.P3145657325654465222.a] [A005900, A005900.P11090799480023705185.a, A008458, A008458.P7339383310184415644.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-! ## A001386.P6823941481638395985

`A008412(n)+A006527(2*n)`
-/

namespace A001386.P6823941481638395985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008412 n + A006527 (2 * n)

end

end A001386.P6823941481638395985

namespace A001386

/-- `A008412(n)+A006527(2*n)` -/
def P6823941481638395985.Spec : Prop :=
  ∀ n, P6823941481638395985.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6823941481638395985.correct : P6823941481638395985.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P6823941481638395985.a, A001386.P3145657325654465222.a] [A006527, A006527.P9716304181650537426.a, A008412, A008412.P13878766666542366952.a, A035471, A035471.P11443095032712327449.a, A005899, A005899.P4162979677913820766.a]

end A001386

/-! ## A001386.P5981997835063140978

`record[A115046(n)-A115046(n+1)]`
-/

namespace A001386.P5981997835063140978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115046 n - A115046 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001386.P5981997835063140978

namespace A001386

/-- `record[A115046(n)-A115046(n+1)]` -/
def P5981997835063140978.Spec : Prop :=
  ∀ n, P5981997835063140978.a n = A001386 n

end A001386

/-! ## A001386.P2060917234188543781

`A115046(2*n)-A115046(2*n+1)`
-/

namespace A001386.P2060917234188543781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115046 (2 * n) - A115046 (2 * n + 1)

end

end A001386.P2060917234188543781

namespace A001386

/-- `A115046(2*n)-A115046(2*n+1)` -/
def P2060917234188543781.Spec : Prop :=
  ∀ n, P2060917234188543781.a n = A001386 n

end A001386

/-! ## A001386.P14678712614251470760

`A004277(2*n)+2*A006527(2*n)`
-/

namespace A001386.P14678712614251470760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (2 * n) + 2 * A006527 (2 * n)

end

end A001386.P14678712614251470760

namespace A001386

/-- `A004277(2*n)+2*A006527(2*n)` -/
def P14678712614251470760.Spec : Prop :=
  ∀ n, P14678712614251470760.a n = A001386 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14678712614251470760.correct : P14678712614251470760.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A001386] [A001386.P14678712614251470760.a, A001386.P3145657325654465222.a] [A004277, A004277.P16884561295845951342.a, A006527, A006527.P9716304181650537426.a, A035471, A035471.P11443095032712327449.a]

end A001386

/-!
# A001387: Binary "look and say" sequence.

The programs for A001387, there is no canonical definition to state claims against.
-/

/-! ## A001387.P4270464907345031242

`A007088(A049190(n+1))`
-/

namespace A001387.P4270464907345031242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A049190 (n + 1)).toNat

end

end A001387.P4270464907345031242

/-!
# A001391: To get the 3rd term, for example, note that 2nd term has three (11 in binary!) 1's and one (1) 0, giving 11 1 1 0.

The programs for A001391, there is no canonical definition to state claims against.
-/

/-! ## A001391.P2747288490826314402

`A049064(2+n)`
-/

namespace A001391.P2747288490826314402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049064 (2 + n)

end

end A001391.P2747288490826314402

/-!
# A001392: a(n) = 9*binomial(2n,n-4)/(n+5).

The programs for A001392, the canonical program `A001392.P16594413048904001442` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001392 has offset 4).

The definition of A001392 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001392.P16594413048904001442

`9*A004310(n+4)/(n+9)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A001392

/-- `9*A004310(n+4)/(n+9)` -/
def P16594413048904001442.Spec : Prop :=
  ∀ n, P16594413048904001442.a n = (A001392 (n + 4) : ℚ)

end A001392

/-! ## A001392.P15449146839675852639

`9*C(2*(n+4), n)/(n+9)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A001392.P15449146839675852639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 * Nat.choose (2 * (n + 4)) n : ℚ) / (n + 9 : ℚ)

end

end A001392.P15449146839675852639

namespace A001392

/-- `9*C(2*(n+4), n)/(n+9)` -/
def P15449146839675852639.Spec : Prop :=
  ∀ n, P15449146839675852639.a n = (A001392 (n + 4) : ℚ)

end A001392

/-! ## A001392.P8897959340779258879

`abs(A115148(n+9))`
-/

namespace A001392.P8897959340779258879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115148 (n + 9)|

end

end A001392.P8897959340779258879

namespace A001392

/-- `abs(A115148(n+9))` -/
def P8897959340779258879.Spec : Prop :=
  ∀ n, P8897959340779258879.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P6265215191419418805

`∑[A026015(3+n)]`
-/

namespace A001392.P6265215191419418805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026015 (3 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001392.P6265215191419418805

namespace A001392

/-- `∑[A026015(3+n)]` -/
def P6265215191419418805.Spec : Prop :=
  ∀ n, P6265215191419418805.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P1560932627584533859

`∑[-Δ[A115148(n+8)]]`
-/

namespace A001392.P1560932627584533859
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115148 (n + 8)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001392.P1560932627584533859

namespace A001392

/-- `∑[-Δ[A115148(n+8)]]` -/
def P1560932627584533859.Spec : Prop :=
  ∀ n, P1560932627584533859.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P230557832975483978

`A003518(n+4)-(A003518(n+3)+A003517(n+3))`
-/

namespace A001392.P230557832975483978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003518 (n + 4) - (A003518 (n + 3) + A003517 (n + 3))

end

end A001392.P230557832975483978

namespace A001392

/-- `A003518(n+4)-(A003518(n+3)+A003517(n+3))` -/
def P230557832975483978.Spec : Prop :=
  ∀ n, P230557832975483978.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P8516452251649659306

`A026014(n+4)-A003517(n+4)`
-/

namespace A001392.P8516452251649659306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026014 (n + 4) - A003517 (n + 4)

end

end A001392.P8516452251649659306

namespace A001392

/-- `A026014(n+4)-A003517(n+4)` -/
def P8516452251649659306.Spec : Prop :=
  ∀ n, P8516452251649659306.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P11007663718515287989

`2*A004310(n+4)-A030054(n+4)`
-/

namespace A001392.P11007663718515287989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004310 (n + 4) - A030054 (n + 4)

end

end A001392.P11007663718515287989

namespace A001392

/-- `2*A004310(n+4)-A030054(n+4)` -/
def P11007663718515287989.Spec : Prop :=
  ∀ n, P11007663718515287989.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P17962476326967926032

`A026857(n+4)-A026843(n+4)`
-/

namespace A001392.P17962476326967926032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026857 (n + 4) - A026843 (n + 4)

end

end A001392.P17962476326967926032

namespace A001392

/-- `A026857(n+4)-A026843(n+4)` -/
def P17962476326967926032.Spec : Prop :=
  ∀ n, P17962476326967926032.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P638619684677822939

`A050154(A167614(n+2))`
-/

namespace A001392.P638619684677822939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050154 (A167614 (n + 2)).toNat

end

end A001392.P638619684677822939

namespace A001392

/-- `A050154(A167614(n+2))` -/
def P638619684677822939.Spec : Prop :=
  ∀ n, P638619684677822939.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P6296711937662004227

`A050155(A167614(n+2)+1)`
-/

namespace A001392.P6296711937662004227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050155 (A167614 (n + 2) + 1).toNat

end

end A001392.P6296711937662004227

namespace A001392

/-- `A050155(A167614(n+2)+1)` -/
def P6296711937662004227.Spec : Prop :=
  ∀ n, P6296711937662004227.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P4446210240207910243

`A039599(eq[4, A002262(n)])`
-/

namespace A001392.P4446210240207910243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A001392.P4446210240207910243

namespace A001392

/-- `A039599(eq[4, A002262(n)])` -/
def P4446210240207910243.Spec : Prop :=
  ∀ n, P4446210240207910243.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P9559940621755099823

`A050165(eq[4, A025581(n)])`
-/

namespace A001392.P9559940621755099823
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050165 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A001392.P9559940621755099823

namespace A001392

/-- `A050165(eq[4, A025581(n)])` -/
def P9559940621755099823.Spec : Prop :=
  ∀ n, P9559940621755099823.a n = A001392 (n + 4)

end A001392

/-! ## A001392.P12145591264140828179

`A106566(A000096(n+8)+10)`
-/

namespace A001392.P12145591264140828179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106566 (A000096 (n + 8) + 10).toNat

end

end A001392.P12145591264140828179

namespace A001392

/-- `A106566(A000096(n+8)+10)` -/
def P12145591264140828179.Spec : Prop :=
  ∀ n, P12145591264140828179.a n = A001392 (n + 4)

end A001392

/-!
# A001393: High temperature series for spin-1/2 Ising free energy on 3-dimensional simple cubic lattice.

The programs for A001393, there is no canonical definition to state claims against.
-/

/-! ## A001393.P82961422116837199

`A075357(A320804(n)+A213102(n))`
-/

namespace A001393.P82961422116837199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075357 (A320804 n + A213102 n).toNat

end

end A001393.P82961422116837199

/-! ## A001393.P764886197172197647

`A028310(A099021(n))-A104150(n)`
-/

namespace A001393.P764886197172197647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A099021 n).toNat - A104150 n

end

end A001393.P764886197172197647

/-!
# A001394: Number of n-step self-avoiding walks on diamond.

The programs for A001394, there is no canonical definition to state claims against.
-/

/-! ## A001394.P3547686927493256913

`A156946(n)-A255263(A121897(n+1))`
-/

namespace A001394.P3547686927493256913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156946 n - A255263 (A121897 (n + 1)).toNat

end

end A001394.P3547686927493256913

/-!
# A001395: Number of (2n+1)-step self-avoiding walks on diamond lattice ending at point with x = 1.

The programs for A001395, there is no canonical definition to state claims against.
-/

/-! ## A001395.P6518540185231560011

`A227716(∑[n])`
-/

namespace A001395.P6518540185231560011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227716 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001395.P6518540185231560011

/-! ## A001395.P3429660696381330381

`record[A227716(n)]`
-/

namespace A001395.P3429660696381330381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227716 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001395.P3429660696381330381

/-!
# A001396: Number of 2n-step self-avoiding walks on diamond lattice ending at point with x = 0.

The programs for A001396, there is no canonical definition to state claims against.
-/

/-! ## A001396.P10963576126965223538

`A227715(∑[n])`
-/

namespace A001396.P10963576126965223538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227715 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A001396.P10963576126965223538

/-! ## A001396.P1278208140904589281

`record[A227715(n)]`
-/

namespace A001396.P1278208140904589281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227715 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001396.P1278208140904589281

/-!
# A001397: Number of 2n-step self-avoiding walks on diamond lattice ending at point with x = 2.

The programs for A001397, there is no canonical definition to state claims against.
-/

/-! ## A001397.P6732903971325809736

`record[A227715(comp[∑[n]])]`
-/

namespace A001397.P6732903971325809736
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227715 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001397.P6732903971325809736

/-! ## A001397.P9689936576167194795

`A227715(∑[1+n]+1)`
-/

namespace A001397.P9689936576167194795
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227715 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A001397.P9689936576167194795

/-! ## A001397.P3731887398043054945

`record[A010054(n)*A227715(n+1)]`
-/

namespace A001397.P3731887398043054945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A227715 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001397.P3731887398043054945

/-! ## A001397.P126232417794414667

`record[A023531(n)*A227715(n+2)]`
-/

namespace A001397.P126232417794414667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023531 n * A227715 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001397.P126232417794414667

/-! ## A001397.P9774270526416454961

`record[A227715(n+2)/A106340(n)]`
-/

namespace A001397.P9774270526416454961
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227715 (n + 2) : ℚ) / (A106340 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001397.P9774270526416454961

/-!
# A001398: Number of (2n+1)-step self-avoiding walks on diamond lattice ending at point with x = 3.

The programs for A001398, there is no canonical definition to state claims against.
-/

/-! ## A001398.P10030500307204783001

`record[A227716(comp[∑[n]])]`
-/

namespace A001398.P10030500307204783001
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227716 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001398.P10030500307204783001

/-! ## A001398.P1788345954078906973

`A227716(∑[n+1]+1)`
-/

namespace A001398.P1788345954078906973
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227716 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A001398.P1788345954078906973

/-! ## A001398.P14835690917217054872

`record[A227716(n+2)%A227716(n+1)]`
-/

namespace A001398.P14835690917217054872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A227716 (n + 2)) (A227716 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A001398.P14835690917217054872

/-!
# A001399: a(n) is the number of partitions of n into at most 3 parts; also partitions of n+3 in which the greatest part is 3; also number of unlabeled multigraphs with 3 nodes and n edges.

The programs for A001399, the canonical program `A001399.P15968082049530848519` is in `Seq.B000.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A001399 has offset 0).

The definition of A001399 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A001399.P15968082049530848519

`round((n+3)²/12)`

The canonical program, it is in `Seq.B000.C000`.
-/

namespace A001399

/-- `round((n+3)²/12)` -/
def P15968082049530848519.Spec : Prop :=
  ∀ n, P15968082049530848519.a n = A001399 n

theorem P15968082049530848519.correct : P15968082049530848519.Spec := by
  intro n
  simp only [A001399]

end A001399

/-! ## A001399.P17962808206342376254

`ogf(1/(1-x-x^2+x^4+x^5-x^6))`
-/

namespace A001399.P17962808206342376254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, -1, 0, 1, 1, -1] n

end

end A001399.P17962808206342376254

namespace A001399

/-- `ogf(1/(1-x-x^2+x^4+x^5-x^6))` -/
def P17962808206342376254.Spec : Prop :=
  ∀ n, P17962808206342376254.a n = A001399 n

end A001399

/-! ## A001399.P213714132106066878

`1+a(n-2)+a(n-3)-a(n-5)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=4`
-/

namespace A001399.P213714132106066878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 3, 4] fun n a =>
  1 + a (n - 2) + a (n - 3) - a (n - 5)

end

end A001399.P213714132106066878

namespace A001399

/-- `1+a(n-2)+a(n-3)-a(n-5)` -/
def P213714132106066878.Spec : Prop :=
  ∀ n, P213714132106066878.a n = A001399 n

end A001399

/-! ## A001399.P7804126893767008194

`((n+3)²-(n+3)²%6*(-1)^((2*n)%6)!)/12`
-/

namespace A001399.P7804126893767008194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 3) ^ 2 : ℤ) - (((n + 3) ^ 2 % 6 : ℕ) : ℤ) * (-1) ^ Nat.factorial (2 * n % 6) : ℚ) / 12

end

end A001399.P7804126893767008194

namespace A001399

/-- `((n+3)²-(n+3)²%6*(-1)^((2*n)%6)!)/12` -/
def P7804126893767008194.Spec : Prop :=
  ∀ n, P7804126893767008194.a n = (A001399 n : ℚ)

end A001399

/-! ## A001399.P9871621414994171745

`a(n-2)+A008620(n)` with `a(0)=1, a(1)=1`
-/

namespace A001399.P9871621414994171745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + A008620 n

end

end A001399.P9871621414994171745

namespace A001399

/-- `a(n-2)+A008620(n)` -/
def P9871621414994171745.Spec : Prop :=
  ∀ n, P9871621414994171745.a n = A001399 n

end A001399

/-! ## A001399.P18276098678473794869

`a(n-3)+A008619(n)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A001399.P18276098678473794869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 3) + A008619 n

end

end A001399.P18276098678473794869

namespace A001399

/-- `a(n-3)+A008619(n)` -/
def P18276098678473794869.Spec : Prop :=
  ∀ n, P18276098678473794869.a n = A001399 n

end A001399

/-! ## A001399.P18082205220057121356

`A001840(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A001399.P18082205220057121356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001840 (n + 1) - a (n - 1)

end

end A001399.P18082205220057121356

namespace A001399

/-- `A001840(n+1)-a(n-1)` -/
def P18082205220057121356.Spec : Prop :=
  ∀ n, P18082205220057121356.a n = A001399 n

end A001399

/-! ## A001399.P9997200581660860823

`a(n-1)+A008615(n+2)` with `a(0)=1`
-/

namespace A001399.P9997200581660860823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A008615 (n + 2)

end

end A001399.P9997200581660860823

namespace A001399

/-- `a(n-1)+A008615(n+2)` -/
def P9997200581660860823.Spec : Prop :=
  ∀ n, P9997200581660860823.a n = A001399 n

end A001399

/-! ## A001399.P7360723714279932985

`A002620(n+2)-A001840(n)`
-/

namespace A001399.P7360723714279932985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (n + 2) - A001840 n

end

end A001399.P7360723714279932985

namespace A001399

/-- `A002620(n+2)-A001840(n)` -/
def P7360723714279932985.Spec : Prop :=
  ∀ n, P7360723714279932985.a n = A001399 n

end A001399

/-! ## A001399.P13970113943062586796

`A000212(n+3)-A002620(n+3)`
-/

namespace A001399.P13970113943062586796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000212 (n + 3) - A002620 (n + 3)

end

end A001399.P13970113943062586796

namespace A001399

/-- `A000212(n+3)-A002620(n+3)` -/
def P13970113943062586796.Spec : Prop :=
  ∀ n, P13970113943062586796.a n = A001399 n

end A001399

/-! ## A001399.P7963119624936738116

`A005044(2*n+3)`
-/

namespace A001399.P7963119624936738116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (2 * n + 3)

end

end A001399.P7963119624936738116

namespace A001399

/-- `A005044(2*n+3)` -/
def P7963119624936738116.Spec : Prop :=
  ∀ n, P7963119624936738116.a n = A001399 n

end A001399

/-! ## A001399.P520495997129334542

`∑{#}[floor(n/3), 1+floor((n-3*#)/2)]`
-/

namespace A001399.P520495997129334542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 3⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (1 + ⌊((n : ℤ) - (3 * k : ℤ) : ℚ) / 2⌋)

end

end A001399.P520495997129334542

namespace A001399

/-- `∑{#}[floor(n/3), 1+floor((n-3*#)/2)]` -/
def P520495997129334542.Spec : Prop :=
  ∀ n, P520495997129334542.a n = A001399 n

end A001399

/-! ## A001399.P6958736270057835201

`A008284(C(n+3, 2)+3)`
-/

namespace A001399.P6958736270057835201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008284 (Nat.choose (n + 3) 2 + 3)

end

end A001399.P6958736270057835201

namespace A001399

/-- `A008284(C(n+3, 2)+3)` -/
def P6958736270057835201.Spec : Prop :=
  ∀ n, P6958736270057835201.a n = A001399 n

end A001399

/-! ## A001399.P2314229949773070920

`∑[ceil(xor(1, n)/6)]`
-/

namespace A001399.P2314229949773070920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.xor 1 n : ℚ) / 6⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001399.P2314229949773070920

namespace A001399

/-- `∑[ceil(xor(1, n)/6)]` -/
def P2314229949773070920.Spec : Prop :=
  ∀ n, P2314229949773070920.a n = A001399 n

end A001399

/-! ## A001399.P8194546656439189231

`∑[round(xor(1, n+2)/6)]`
-/

namespace A001399.P8194546656439189231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.xor 1 (n + 2) : ℚ) / 6)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001399.P8194546656439189231

namespace A001399

/-- `∑[round(xor(1, n+2)/6)]` -/
def P8194546656439189231.Spec : Prop :=
  ∀ n, P8194546656439189231.a n = A001399 n

end A001399

/-! ## A001399.P13832650521962476843

`∑[∑[round(sin(4)^(n%6))]]`
-/

namespace A001399.P13832650521962476843
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (4 : ℝ) ^ (n % 6))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001399.P13832650521962476843

namespace A001399

/-- `∑[∑[round(sin(4)^(n%6))]]` -/
def P13832650521962476843.Spec : Prop :=
  ∀ n, P13832650521962476843.a n = A001399 n

end A001399

/-! ## A001399.P17567475257360317889

`∑[∑[∑[ogf(1/(1+2x+2x^2+x^3))]]]`
-/

namespace A001399.P17567475257360317889
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 2, 2, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001399.P17567475257360317889

namespace A001399

/-- `∑[∑[∑[ogf(1/(1+2x+2x^2+x^3))]]]` -/
def P17567475257360317889.Spec : Prop :=
  ∀ n, P17567475257360317889.a n = A001399 n

end A001399

/-! ## A001399.P7532093909910848130

`a(n-1)+ceil(xor(1, n)/6)` with `a(0)=1`
-/

namespace A001399.P7532093909910848130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ⌈(Nat.xor 1 n : ℚ) / 6⌉

end

end A001399.P7532093909910848130

namespace A001399

/-- `a(n-1)+ceil(xor(1, n)/6)` -/
def P7532093909910848130.Spec : Prop :=
  ∀ n, P7532093909910848130.a n = A001399 n

end A001399

/-! ## A001399.P10423121404960250248

`∑[char[3*n]+a(n-2)]` with `a(0)=1, a(1)=0`
-/

namespace A001399.P10423121404960250248
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  (if ∃ j, f2 j = n then 1 else 0) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001399.P10423121404960250248

namespace A001399

/-- `∑[char[3*n]+a(n-2)]` -/
def P10423121404960250248.Spec : Prop :=
  ∀ n, (P10423121404960250248.a n : ℤ) = A001399 n

end A001399

/-! ## A001399.P16705498906969840331

`∑[∑[(n+1)%2-∑[n]%3]]`
-/

namespace A001399.P16705498906969840331
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 2 : ℕ) : ℤ) - (((∑ j ∈ Finset.range (n + 1), f3 j) % 3 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A001399.P16705498906969840331

namespace A001399

/-- `∑[∑[(n+1)%2-∑[n]%3]]` -/
def P16705498906969840331.Spec : Prop :=
  ∀ n, P16705498906969840331.a n = A001399 n

end A001399

