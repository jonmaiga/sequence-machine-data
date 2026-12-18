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
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B001.C011
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C009
import Seq.Opaque.C010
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A016300: Inverse of 2291st cyclotomic polynomial.

The programs for A016300, there is no canonical definition to state claims against.
-/

/-! ## A016300.P9279402347478049820

`A010060(floor((1+n)/10)!)`
-/

namespace A016300.P9279402347478049820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Nat.factorial ⌊(1 + n : ℚ) / 10⌋.toNat)

end

end A016300.P9279402347478049820

/-! ## A016300.P6952091559765977023

`C(n, eq[1, A318809(n+1)])`
-/

namespace A016300.P6952091559765977023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318809 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A016300.P6952091559765977023

/-! ## A016300.P7848309544075597944

`C(n, lt[A344652(1+n), 3])`
-/

namespace A016300.P7848309544075597944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344652 (1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016300.P7848309544075597944

/-! ## A016300.P18309181955374538804

`A010055(∑[val(n+1, 10)]!)`
-/

namespace A016300.P18309181955374538804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (n + 1) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010055 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A016300.P18309181955374538804

/-! ## A016300.P8193462661402476095

`A097806(∑[val(1+n, 10)]!)`
-/

namespace A016300.P8193462661402476095
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (1 + n) 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A016300.P8193462661402476095

/-! ## A016300.P2033135785968202104

`A358751((∑[∑{digits}[n, C(#, 9)]]+1)!+1)`
-/

namespace A016300.P2033135785968202104
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => Nat.choose x 9).sum

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358751 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j + 1) + 1)

end

end A016300.P2033135785968202104

/-! ## A016300.P52967115841770387

`A014676(A235043(n)!)`
-/

namespace A016300.P52967115841770387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014676 (Nat.factorial (A235043 n).toNat)

end

end A016300.P52967115841770387

/-! ## A016300.P7589932272518750381

`A010893(C(A235043(n), 4))`
-/

namespace A016300.P7589932272518750381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010893 (Nat.choose (A235043 n).toNat 4 + 13)

end

end A016300.P7589932272518750381

/-! ## A016300.P11775044167636741314

`A287341(A054899(n+1)!)`
-/

namespace A016300.P11775044167636741314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287341 (Nat.factorial (A054899 (n + 1)).toNat)

end

end A016300.P11775044167636741314

/-!
# A016301: Expansion of 1/((1-2*x)*(1-5*x)*(1-11*x)).

The programs for A016301, the canonical program `A016301.P8959792118844571756` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016301 has offset 0).

The definition of A016301 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+87x^2-110x^3))` (program `A016301.P8959792118844571756`, by `A016301.P8959792118844571756.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016301.P8959792118844571756

`ogf(1/(1-18x+87x^2-110x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016301

/-- `ogf(1/(1-18x+87x^2-110x^3))` -/
def P8959792118844571756.Spec : Prop :=
  ∀ n, P8959792118844571756.a n = A016301 n

theorem P8959792118844571756.correct : P8959792118844571756.Spec := by
  intro n
  simp only [A016301]

end A016301

/-! ## A016301.P10550401529754801326

`16*a(n-1)-55*a(n-2)+2^n` with `a(0)=1, a(1)=18`
-/

namespace A016301.P10550401529754801326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  16 * a (n - 1) - 55 * a (n - 2) + (2 ^ n : ℤ)

end

end A016301.P10550401529754801326

namespace A016301

/-- `16*a(n-1)-55*a(n-2)+2^n` -/
def P10550401529754801326.Spec : Prop :=
  ∀ n, P10550401529754801326.a n = A016301 n

/-- Found by the tactic `generating_function`. -/
theorem P10550401529754801326.correct : P10550401529754801326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016301, Nat.add_sub_cancel, A016301.P10550401529754801326.a, A016301.P8959792118844571756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016301

/-! ## A016301.P11259608211298061388

`1/54*(2*2^(2+n)-3*5^(2+n)+11^(2+n))`
-/

namespace A016301.P11259608211298061388
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 54 * ((2 * 2 ^ (2 + n) : ℤ) - (3 * 5 ^ (2 + n) : ℤ) + (11 ^ (2 + n) : ℤ) : ℚ)

end

end A016301.P11259608211298061388

namespace A016301

/-- `1/54*(2*2^(2+n)-3*5^(2+n)+11^(2+n))` -/
def P11259608211298061388.Spec : Prop :=
  ∀ n, P11259608211298061388.a n = (A016301 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11259608211298061388.correct : P11259608211298061388.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016301, Nat.add_sub_cancel, A016301.P11259608211298061388.a, A016301.P8959792118844571756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016301

/-! ## A016301.P3905642120158026501

`a(n-1)+A016165(n)+a(n-1)` with `a(0)=1`
-/

namespace A016301.P3905642120158026501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016165 n + a (n - 1))

end

end A016301.P3905642120158026501

namespace A016301

/-- `a(n-1)+A016165(n)+a(n-1)` -/
def P3905642120158026501.Spec : Prop :=
  ∀ n, P3905642120158026501.a n = A016301 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3905642120158026501.correct : P3905642120158026501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016301] [A016301.P3905642120158026501.a, A016301.P8959792118844571756.a] [A016165, A016165.P14071967689022528692.a]

end A016301

/-! ## A016301.P4814387740980553777

`A139740(n+1)/9+5*a(n-1)` with `a(0)=1`
-/

namespace A016301.P4814387740980553777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A139740 (n + 1) : ℚ) / 9 + 5 * a (n - 1)

end

end A016301.P4814387740980553777

namespace A016301

/-- `A139740(n+1)/9+5*a(n-1)` -/
def P4814387740980553777.Spec : Prop :=
  ∀ n, P4814387740980553777.a n = (A016301 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4814387740980553777.correct : P4814387740980553777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016301] [A016301.P4814387740980553777.a, A016301.P8959792118844571756.a] [A139740, A139740.P17446501700137771525.a]

end A016301

/-! ## A016301.P14968825754417533702

`(A016318(n)+A016297(n))/2`
-/

namespace A016301.P14968825754417533702
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016318 n + A016297 n : ℚ) / 2

end

end A016301.P14968825754417533702

namespace A016301

/-- `(A016318(n)+A016297(n))/2` -/
def P14968825754417533702.Spec : Prop :=
  ∀ n, P14968825754417533702.a n = (A016301 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14968825754417533702.correct : P14968825754417533702.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016301, Nat.add_sub_cancel, A016301.P14968825754417533702.a, A016301.P8959792118844571756.a, A016297, A016297.P4364611020213193519.a, A016318, A016318.P5603485510193658821.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 87, -110] [1, -15, 66, -80] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 126, -176] [1, -12, 45, -50] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 66, -80] [1, -18, 87, -110] [1, -33, 423, -2683, 8832, -14220, 8800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016301

/-! ## A016301.P5663621630957130120

`2*A016325(n)-A026149(n)`
-/

namespace A016301.P5663621630957130120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016325 n - A026149 n

end

end A016301.P5663621630957130120

namespace A016301

/-- `2*A016325(n)-A026149(n)` -/
def P5663621630957130120.Spec : Prop :=
  ∀ n, P5663621630957130120.a n = A016301 n

end A016301

/-!
# A016302: Expansion of 1/((1-2*x)*(1-5*x)*(1-12*x)).

The programs for A016302, the canonical program `A016302.P9536460820128176053` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016302 has offset 0).

The definition of A016302 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+94x^2-120x^3))` (program `A016302.P9536460820128176053`, by `A016302.P9536460820128176053.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016302.P9536460820128176053

`ogf(1/(1-19x+94x^2-120x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016302

/-- `ogf(1/(1-19x+94x^2-120x^3))` -/
def P9536460820128176053.Spec : Prop :=
  ∀ n, P9536460820128176053.a n = A016302 n

theorem P9536460820128176053.correct : P9536460820128176053.Spec := by
  intro n
  simp only [A016302]

end A016302

/-! ## A016302.P8247051256577967858

`17*a(n-1)-60*a(n-2)+2^n` with `a(0)=1, a(1)=19`
-/

namespace A016302.P8247051256577967858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  17 * a (n - 1) - 60 * a (n - 2) + (2 ^ n : ℤ)

end

end A016302.P8247051256577967858

namespace A016302

/-- `17*a(n-1)-60*a(n-2)+2^n` -/
def P8247051256577967858.Spec : Prop :=
  ∀ n, P8247051256577967858.a n = A016302 n

/-- Found by the tactic `generating_function`. -/
theorem P8247051256577967858.correct : P8247051256577967858.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016302, Nat.add_sub_cancel, A016302.P8247051256577967858.a, A016302.P9536460820128176053.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016302

/-! ## A016302.P16429961741936857086

`(14*2^n-125*5^n+216*12^n)/105`
-/

namespace A016302.P16429961741936857086
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((14 * 2 ^ n : ℤ) - (125 * 5 ^ n : ℤ) + (216 * 12 ^ n : ℤ) : ℚ) / 105

end

end A016302.P16429961741936857086

namespace A016302

/-- `(14*2^n-125*5^n+216*12^n)/105` -/
def P16429961741936857086.Spec : Prop :=
  ∀ n, P16429961741936857086.a n = (A016302 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16429961741936857086.correct : P16429961741936857086.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016302, Nat.add_sub_cancel, A016302.P16429961741936857086.a, A016302.P9536460820128176053.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016302

/-! ## A016302.P2738400139476510130

`A016166(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016302.P2738400139476510130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016166 n + 2 * a (n - 1)

end

end A016302.P2738400139476510130

namespace A016302

/-- `A016166(n)+2*a(n-1)` -/
def P2738400139476510130.Spec : Prop :=
  ∀ n, P2738400139476510130.a n = A016302 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2738400139476510130.correct : P2738400139476510130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016302] [A016302.P2738400139476510130.a, A016302.P9536460820128176053.a] [A016166, A016166.P17525688324471248549.a]

end A016302

/-! ## A016302.P5742137111313615879

`2*A019041(n)-A025964(n)`
-/

namespace A016302.P5742137111313615879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019041 n - A025964 n

end

end A016302.P5742137111313615879

namespace A016302

/-- `2*A019041(n)-A025964(n)` -/
def P5742137111313615879.Spec : Prop :=
  ∀ n, P5742137111313615879.a n = A016302 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5742137111313615879.correct : P5742137111313615879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016302, Nat.add_sub_cancel, A016302.P5742137111313615879.a, A016302.P9536460820128176053.a, A019041, A019041.P11546893890793356001.a, A025964, A025964.P5490970805256872022.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 94, -120] [1, -21, 128, -240] [1, -40, 621, -4766, 19112, -37920, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 170, -496, 480] [1, -17, 60] [1, -40, 621, -4766, 19112, -37920, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 128, -240] [1, -19, 94, -120] [1, -40, 621, -4766, 19112, -37920, 28800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016302

/-! ## A016302.P14094671248881029692

`A016320(n)+A016320(n)-A020448(n)`
-/

namespace A016302.P14094671248881029692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016320 n + (A016320 n - A020448 n)

end

end A016302.P14094671248881029692

namespace A016302

/-- `A016320(n)+A016320(n)-A020448(n)` -/
def P14094671248881029692.Spec : Prop :=
  ∀ n, P14094671248881029692.a n = A016302 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14094671248881029692.correct : P14094671248881029692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016302, Nat.add_sub_cancel, A016302.P14094671248881029692.a, A016302.P9536460820128176053.a, A016320, A016320.P3697052398729804665.a, A020448, A020448.P961830509370007609.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 94, -120] [1, -22, 136, -192] [1, -41, 648, -4964, 19072, -34368, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 196, -480] [1, -16, 52, -48] [1, -41, 648, -4964, 19072, -34368, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 136, -192] [1, -19, 94, -120] [1, -41, 648, -4964, 19072, -34368, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016302

/-! ## A016302.P1661166727365886865

`2*A016320(n)-A020448(n)`
-/

namespace A016302.P1661166727365886865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016320 n - A020448 n

end

end A016302.P1661166727365886865

namespace A016302

/-- `2*A016320(n)-A020448(n)` -/
def P1661166727365886865.Spec : Prop :=
  ∀ n, P1661166727365886865.a n = A016302 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1661166727365886865.correct : P1661166727365886865.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016302, Nat.add_sub_cancel, A016302.P1661166727365886865.a, A016302.P9536460820128176053.a, A016320, A016320.P3697052398729804665.a, A020448, A020448.P961830509370007609.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 94, -120] [1, -22, 136, -192] [1, -41, 648, -4964, 19072, -34368, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 196, -480] [1, -16, 52, -48] [1, -41, 648, -4964, 19072, -34368, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 136, -192] [1, -19, 94, -120] [1, -41, 648, -4964, 19072, -34368, 23040] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016302

/-!
# A016303: Inverse of 2294th cyclotomic polynomial.

The programs for A016303, there is no canonical definition to state claims against.
-/

/-! ## A016303.P7745959734382946626

`A015156(n)*A033999(n)`
-/

namespace A016303.P7745959734382946626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015156 n * A033999 n

end

end A016303.P7745959734382946626

/-! ## A016303.P4769690883952962275

`A015343(A190582(n+1))`
-/

namespace A016303.P4769690883952962275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015343 (A190582 (n + 1)).toNat

end

end A016303.P4769690883952962275

/-! ## A016303.P3620776064026103296

`A016155(and(n, A324692(2*n)))`
-/

namespace A016303.P3620776064026103296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016155 (Int.land (n : ℤ) (A324692 (2 * n))).toNat

end

end A016303.P3620776064026103296

/-! ## A016303.P13339875674249794059

`Δ[A036453(A185284(n)+A000034(n))]`
-/

namespace A016303.P13339875674249794059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (A185284 n + A000034 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016303.P13339875674249794059

/-! ## A016303.P16213058461703312507

`val(A364497(2*n+1), 5)-a(n-1)` with `a(0)=1`
-/

namespace A016303.P16213058461703312507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.valuation (A364497 (2 * n + 1)).toNat 5 : ℤ) - a (n - 1)

end

end A016303.P16213058461703312507

/-!
# A016304: Expansion of 1/((1-2*x)*(1-6*x)*(1-7*x)).

The programs for A016304, the canonical program `A016304.P17050932384313392448` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016304 has offset 0).

The definition of A016304 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+68x^2-84x^3))` (program `A016304.P17050932384313392448`, by `A016304.P17050932384313392448.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016304.P17050932384313392448

`ogf(1/(1-15x+68x^2-84x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016304

/-- `ogf(1/(1-15x+68x^2-84x^3))` -/
def P17050932384313392448.Spec : Prop :=
  ∀ n, P17050932384313392448.a n = A016304 n

theorem P17050932384313392448.correct : P17050932384313392448.Spec := by
  intro n
  simp only [A016304]

end A016304

/-! ## A016304.P10170906800139425438

`13*a(n-1)-42*a(n-2)+2^n` with `a(0)=1, a(1)=15`
-/

namespace A016304.P10170906800139425438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  13 * a (n - 1) - 42 * a (n - 2) + (2 ^ n : ℤ)

end

end A016304.P10170906800139425438

namespace A016304

/-- `13*a(n-1)-42*a(n-2)+2^n` -/
def P10170906800139425438.Spec : Prop :=
  ∀ n, P10170906800139425438.a n = A016304 n

/-- Found by the tactic `generating_function`. -/
theorem P10170906800139425438.correct : P10170906800139425438.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016304, Nat.add_sub_cancel, A016304.P10170906800139425438.a, A016304.P17050932384313392448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016304

/-! ## A016304.P2309259482208242817

`(7^(n+2)-2^(n+2))/5-(6^(n+2)-2^(n+2))/4`
-/

namespace A016304.P2309259482208242817
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 2) : ℤ) - (2 ^ (n + 2) : ℤ) : ℚ) / 5 - ((6 ^ (n + 2) : ℤ) - (2 ^ (n + 2) : ℤ) : ℚ) / 4

end

end A016304.P2309259482208242817

namespace A016304

/-- `(7^(n+2)-2^(n+2))/5-(6^(n+2)-2^(n+2))/4` -/
def P2309259482208242817.Spec : Prop :=
  ∀ n, P2309259482208242817.a n = (A016304 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2309259482208242817.correct : P2309259482208242817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016304, Nat.add_sub_cancel, A016304.P2309259482208242817.a, A016304.P17050932384313392448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016304

/-! ## A016304.P15054979088398399706

`Δ[A016201(n)-A016200(n)]`
-/

namespace A016304.P15054979088398399706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016201 n - A016200 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016304.P15054979088398399706

namespace A016304

/-- `Δ[A016201(n)-A016200(n)]` -/
def P15054979088398399706.Spec : Prop :=
  ∀ n, P15054979088398399706.a n = A016304 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15054979088398399706.correct : P15054979088398399706.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016304, Nat.add_sub_cancel, A016304.P15054979088398399706.f1, A016304.P15054979088398399706.a, A016304.P17050932384313392448.a, A016200, A016200.P6171531235258922616.a, A016201, A016201.P10001800118573744383.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 68, -84] [1, -9, 20, -12] [1, -24, 223, -1008, 2296, -2496, 1008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -10, 23, -14] [1, -14, 60, -72] [1, -24, 223, -1008, 2296, -2496, 1008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -9, 20, -12] [1, -15, 68, -84] [1, -24, 223, -1008, 2296, -2496, 1008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -10, 23, -14] [1, -14, 60, -72] [1, -24, 223, -1008, 2296, -2496, 1008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -9, 20, -12] [1, -15, 68, -84] [1, -24, 223, -1008, 2296, -2496, 1008] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016304

/-!
# A016305: Expansion of 1/((1-2*x)*(1-6*x)*(1-8*x)).

The programs for A016305, the canonical program `A016305.P3694826121651103929` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016305 has offset 0).

The definition of A016305 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+76x^2-96x^3))` (program `A016305.P3694826121651103929`, by `A016305.P3694826121651103929.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016305.P3694826121651103929

`ogf(1/(1-16x+76x^2-96x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016305

/-- `ogf(1/(1-16x+76x^2-96x^3))` -/
def P3694826121651103929.Spec : Prop :=
  ∀ n, P3694826121651103929.a n = A016305 n

theorem P3694826121651103929.correct : P3694826121651103929.Spec := by
  intro n
  simp only [A016305]

end A016305

/-! ## A016305.P116904924529611725

`14*a(n-1)-48*a(n-2)+2^n` with `a(0)=1, a(1)=16`
-/

namespace A016305.P116904924529611725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n a =>
  14 * a (n - 1) - 48 * a (n - 2) + (2 ^ n : ℤ)

end

end A016305.P116904924529611725

namespace A016305

/-- `14*a(n-1)-48*a(n-2)+2^n` -/
def P116904924529611725.Spec : Prop :=
  ∀ n, P116904924529611725.a n = A016305 n

/-- Found by the tactic `generating_function`. -/
theorem P116904924529611725.correct : P116904924529611725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016305, Nat.add_sub_cancel, A016305.P116904924529611725.a, A016305.P3694826121651103929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016305

/-! ## A016305.P2735815128655116618

`2^(n-1)*(2^(2*n+5)-3^(n+3)+1)/3`
-/

namespace A016305.P2735815128655116618
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((2 ^ (2 * n + 5) : ℤ) - (3 ^ (n + 3) : ℤ) + 1 : ℚ) / 3

end

end A016305.P2735815128655116618

namespace A016305

/-- `2^(n-1)*(2^(2*n+5)-3^(n+3)+1)/3` -/
def P2735815128655116618.Spec : Prop :=
  ∀ n, P2735815128655116618.a n = (A016305 n : ℚ)

end A016305

/-! ## A016305.P2066268627726781958

`2^n*A016208(n)`
-/

namespace A016305.P2066268627726781958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016208 n

end

end A016305.P2066268627726781958

namespace A016305

/-- `2^n*A016208(n)` -/
def P2066268627726781958.Spec : Prop :=
  ∀ n, P2066268627726781958.a n = A016305 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2066268627726781958.correct : P2066268627726781958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016305] [A016305.P2066268627726781958.a, A016305.P3694826121651103929.a] [A016208, A016208.P12265354449877673901.a]

end A016305

/-! ## A016305.P1988622724346723290

`A016129(n)+8*a(n-1)` with `a(0)=1`
-/

namespace A016305.P1988622724346723290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016129 n + 8 * a (n - 1)

end

end A016305.P1988622724346723290

namespace A016305

/-- `A016129(n)+8*a(n-1)` -/
def P1988622724346723290.Spec : Prop :=
  ∀ n, P1988622724346723290.a n = A016305 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1988622724346723290.correct : P1988622724346723290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016305] [A016305.P1988622724346723290.a, A016305.P3694826121651103929.a] [A016129, A016129.P10937960504158751688.a]

end A016305

/-! ## A016305.P16061815890866841283

`A081201(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016305.P16061815890866841283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081201 (n + 1) + 2 * a (n - 1)

end

end A016305.P16061815890866841283

namespace A016305

/-- `A081201(n+1)+2*a(n-1)` -/
def P16061815890866841283.Spec : Prop :=
  ∀ n, P16061815890866841283.a n = A016305 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16061815890866841283.correct : P16061815890866841283.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016305] [A016305.P16061815890866841283.a, A016305.P3694826121651103929.a] [A081201, A081201.P12638881587723355303.a]

end A016305

/-! ## A016305.P6406992631453266971

`a(n-1)+A016170(n)+a(n-1)` with `a(0)=1`
-/

namespace A016305.P6406992631453266971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016170 n + a (n - 1))

end

end A016305.P6406992631453266971

namespace A016305

/-- `a(n-1)+A016170(n)+a(n-1)` -/
def P6406992631453266971.Spec : Prop :=
  ∀ n, P6406992631453266971.a n = A016305 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6406992631453266971.correct : P6406992631453266971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016305] [A016305.P6406992631453266971.a, A016305.P3694826121651103929.a] [A016170, A016170.P11222780645990716100.a]

end A016305

/-! ## A016305.P5309176551182333765

`A016208(n)+A000225(n)*A016208(n)`
-/

namespace A016305.P5309176551182333765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016208 n + A000225 n * A016208 n

end

end A016305.P5309176551182333765

namespace A016305

/-- `A016208(n)+A000225(n)*A016208(n)` -/
def P5309176551182333765.Spec : Prop :=
  ∀ n, P5309176551182333765.a n = A016305 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5309176551182333765.correct : P5309176551182333765.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016305] [A016305.P5309176551182333765.a, A016305.P3694826121651103929.a] [A000225, A000225.P6535533121115206393.a, A016208, A016208.P12265354449877673901.a]

end A016305

/-! ## A016305.P8519150457530894549

`A000079(n+1)*A007583(n+1)-A090040(n+1)`
-/

namespace A016305.P8519150457530894549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A007583 (n + 1) - A090040 (n + 1)

end

end A016305.P8519150457530894549

namespace A016305

/-- `A000079(n+1)*A007583(n+1)-A090040(n+1)` -/
def P8519150457530894549.Spec : Prop :=
  ∀ n, P8519150457530894549.a n = A016305 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8519150457530894549.correct : P8519150457530894549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016305] [A016305.P8519150457530894549.a, A016305.P3694826121651103929.a] [A000079, A000079.P10855139691139572931.a, A007583, A007583.P12280822276545964020.a, A090040, A090040.P6153241807243021043.a]

end A016305

/-!
# A016306: Expansion of 1/((1-2*x)*(1-6*x)*(1-9*x)).

The programs for A016306, the canonical program `A016306.P14595320327137861710` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016306 has offset 0).

The definition of A016306 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+84x^2-108x^3))` (program `A016306.P14595320327137861710`, by `A016306.P14595320327137861710.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016306.P14595320327137861710

`ogf(1/(1-17x+84x^2-108x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016306

/-- `ogf(1/(1-17x+84x^2-108x^3))` -/
def P14595320327137861710.Spec : Prop :=
  ∀ n, P14595320327137861710.a n = A016306 n

theorem P14595320327137861710.correct : P14595320327137861710.Spec := by
  intro n
  simp only [A016306]

end A016306

/-! ## A016306.P16133900306874185024

`(2^n-21*6^n+27*9^n)/7`
-/

namespace A016306.P16133900306874185024
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - (21 * 6 ^ n : ℤ) + (27 * 9 ^ n : ℤ) : ℚ) / 7

end

end A016306.P16133900306874185024

namespace A016306

/-- `(2^n-21*6^n+27*9^n)/7` -/
def P16133900306874185024.Spec : Prop :=
  ∀ n, P16133900306874185024.a n = (A016306 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16133900306874185024.correct : P16133900306874185024.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016306, Nat.add_sub_cancel, A016306.P16133900306874185024.a, A016306.P14595320327137861710.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016306

/-! ## A016306.P14118215640838917346

`15*a(n-1)-54*a(n-2)+2^n` with `a(0)=1, a(1)=17`
-/

namespace A016306.P14118215640838917346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  15 * a (n - 1) - 54 * a (n - 2) + (2 ^ n : ℤ)

end

end A016306.P14118215640838917346

namespace A016306

/-- `15*a(n-1)-54*a(n-2)+2^n` -/
def P14118215640838917346.Spec : Prop :=
  ∀ n, P14118215640838917346.a n = A016306 n

/-- Found by the tactic `generating_function`. -/
theorem P14118215640838917346.correct : P14118215640838917346.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016306, Nat.add_sub_cancel, A016306.P14118215640838917346.a, A016306.P14595320327137861710.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016306

/-! ## A016306.P17091880428458092674

`A016172(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016306.P17091880428458092674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016172 n + 2 * a (n - 1)

end

end A016306.P17091880428458092674

namespace A016306

/-- `A016172(n)+2*a(n-1)` -/
def P17091880428458092674.Spec : Prop :=
  ∀ n, P17091880428458092674.a n = A016306 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17091880428458092674.correct : P17091880428458092674.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016306] [A016306.P17091880428458092674.a, A016306.P14595320327137861710.a] [A016172, A016172.P14813332640488099588.a]

end A016306

/-! ## A016306.P8952725364679235002

`2*A016309(n)-A016324(n)`
-/

namespace A016306.P8952725364679235002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016309 n - A016324 n

end

end A016306.P8952725364679235002

namespace A016306

/-- `2*A016309(n)-A016324(n)` -/
def P8952725364679235002.Spec : Prop :=
  ∀ n, P8952725364679235002.a n = A016306 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8952725364679235002.correct : P8952725364679235002.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016306, Nat.add_sub_cancel, A016306.P8952725364679235002.a, A016306.P14595320327137861710.a, A016309, A016309.P2741069688019761080.a, A016324, A016324.P13160395799458971181.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 84, -108] [1, -20, 108, -144] [1, -37, 532, -3768, 13680, -23760, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 150, -216] [1, -14, 60, -72] [1, -37, 532, -3768, 13680, -23760, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 108, -144] [1, -17, 84, -108] [1, -37, 532, -3768, 13680, -23760, 15552] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016306

/-!
# A016307: Expansion of g.f. 1/((1-2*x)*(1-6*x)*(1-10*x)).

The programs for A016307, the canonical program `A016307.P596109282486972894` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016307 has offset 0).

The definition of A016307 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+92x^2-120x^3))` (program `A016307.P596109282486972894`, by `A016307.P596109282486972894.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016307.P596109282486972894

`ogf(1/(1-18x+92x^2-120x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016307

/-- `ogf(1/(1-18x+92x^2-120x^3))` -/
def P596109282486972894.Spec : Prop :=
  ∀ n, P596109282486972894.a n = A016307 n

theorem P596109282486972894.correct : P596109282486972894.Spec := by
  intro n
  simp only [A016307]

end A016307

/-! ## A016307.P11717528700132568501

`16*a(n-1)-60*a(n-2)+2^n` with `a(0)=1, a(1)=18`
-/

namespace A016307.P11717528700132568501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  16 * a (n - 1) - 60 * a (n - 2) + (2 ^ n : ℤ)

end

end A016307.P11717528700132568501

namespace A016307

/-- `16*a(n-1)-60*a(n-2)+2^n` -/
def P11717528700132568501.Spec : Prop :=
  ∀ n, P11717528700132568501.a n = A016307 n

/-- Found by the tactic `generating_function`. -/
theorem P11717528700132568501.correct : P11717528700132568501.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016307, Nat.add_sub_cancel, A016307.P11717528700132568501.a, A016307.P596109282486972894.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016307

/-! ## A016307.P12190371443722901846

`(2^n-18*6^n+25*10^n)/8`
-/

namespace A016307.P12190371443722901846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) - (18 * 6 ^ n : ℤ) + (25 * 10 ^ n : ℤ) : ℚ) / 8

end

end A016307.P12190371443722901846

namespace A016307

/-- `(2^n-18*6^n+25*10^n)/8` -/
def P12190371443722901846.Spec : Prop :=
  ∀ n, P12190371443722901846.a n = (A016307 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12190371443722901846.correct : P12190371443722901846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016307, Nat.add_sub_cancel, A016307.P12190371443722901846.a, A016307.P596109282486972894.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016307

/-! ## A016307.P12163619610069384166

`2^n*A016209(n)`
-/

namespace A016307.P12163619610069384166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016209 n

end

end A016307.P12163619610069384166

namespace A016307

/-- `2^n*A016209(n)` -/
def P12163619610069384166.Spec : Prop :=
  ∀ n, P12163619610069384166.a n = A016307 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12163619610069384166.correct : P12163619610069384166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016307] [A016307.P12163619610069384166.a, A016307.P596109282486972894.a] [A016209, A016209.P3978607685772921139.a]

end A016307

/-! ## A016307.P979516262251460362

`2^n*∑[A005059(n+1)]`
-/

namespace A016307.P979516262251460362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016307.P979516262251460362

namespace A016307

/-- `2^n*∑[A005059(n+1)]` -/
def P979516262251460362.Spec : Prop :=
  ∀ n, P979516262251460362.a n = A016307 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P979516262251460362.correct : P979516262251460362.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016307] [A016307.P979516262251460362.f1, A016307.P979516262251460362.a, A016307.P596109282486972894.a] [A005059, A005059.P6285211703840618083.a]

end A016307

/-! ## A016307.P12656951126944610776

`A016173(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016307.P12656951126944610776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016173 n + 2 * a (n - 1)

end

end A016307.P12656951126944610776

namespace A016307

/-- `A016173(n)+2*a(n-1)` -/
def P12656951126944610776.Spec : Prop :=
  ∀ n, P12656951126944610776.a n = A016307 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12656951126944610776.correct : P12656951126944610776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016307] [A016307.P12656951126944610776.a, A016307.P596109282486972894.a] [A016173, A016173.P1244955734400659625.a]

end A016307

/-! ## A016307.P11569517421412793409

`∑[A005059(n+1)]*A000079(n)`
-/

namespace A016307.P11569517421412793409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016307.P11569517421412793409

namespace A016307

/-- `∑[A005059(n+1)]*A000079(n)` -/
def P11569517421412793409.Spec : Prop :=
  ∀ n, P11569517421412793409.a n = A016307 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11569517421412793409.correct : P11569517421412793409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016307] [A016307.P11569517421412793409.f1, A016307.P11569517421412793409.a, A016307.P596109282486972894.a] [A000079, A000079.P10855139691139572931.a, A005059, A005059.P6285211703840618083.a]

end A016307

/-! ## A016307.P15484705468888771236

`∑[A005059(n+1)]*A011782(n+1)`
-/

namespace A016307.P15484705468888771236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A011782 (n + 1)

end

end A016307.P15484705468888771236

namespace A016307

/-- `∑[A005059(n+1)]*A011782(n+1)` -/
def P15484705468888771236.Spec : Prop :=
  ∀ n, P15484705468888771236.a n = A016307 n

end A016307

/-! ## A016307.P12441809317647301707

`A016209(n)+A000225(n)*A016209(n)`
-/

namespace A016307.P12441809317647301707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016209 n + A000225 n * A016209 n

end

end A016307.P12441809317647301707

namespace A016307

/-- `A016209(n)+A000225(n)*A016209(n)` -/
def P12441809317647301707.Spec : Prop :=
  ∀ n, P12441809317647301707.a n = A016307 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12441809317647301707.correct : P12441809317647301707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016307] [A016307.P12441809317647301707.a, A016307.P596109282486972894.a] [A000225, A000225.P6535533121115206393.a, A016209, A016209.P3978607685772921139.a]

end A016307

/-!
# A016308: Expansion of 1/((1-2*x)*(1-6*x)*(1-11*x)).

The programs for A016308, the canonical program `A016308.P3432297855425964955` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016308 has offset 0).

The definition of A016308 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+100x^2-132x^3))` (program `A016308.P3432297855425964955`, by `A016308.P3432297855425964955.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016308.P3432297855425964955

`ogf(1/(1-19x+100x^2-132x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016308

/-- `ogf(1/(1-19x+100x^2-132x^3))` -/
def P3432297855425964955.Spec : Prop :=
  ∀ n, P3432297855425964955.a n = A016308 n

theorem P3432297855425964955.correct : P3432297855425964955.Spec := by
  intro n
  simp only [A016308]

end A016308

/-! ## A016308.P7222298075472134658

`17*a(n-1)-66*a(n-2)+2^n` with `a(0)=1, a(1)=19`
-/

namespace A016308.P7222298075472134658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  17 * a (n - 1) - 66 * a (n - 2) + (2 ^ n : ℤ)

end

end A016308.P7222298075472134658

namespace A016308

/-- `17*a(n-1)-66*a(n-2)+2^n` -/
def P7222298075472134658.Spec : Prop :=
  ∀ n, P7222298075472134658.a n = A016308 n

/-- Found by the tactic `generating_function`. -/
theorem P7222298075472134658.correct : P7222298075472134658.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016308, Nat.add_sub_cancel, A016308.P7222298075472134658.a, A016308.P3432297855425964955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016308

/-! ## A016308.P6912786171230420736

`(5*2^n-81*6^n+121*11^n)/45`
-/

namespace A016308.P6912786171230420736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 2 ^ n : ℤ) - (81 * 6 ^ n : ℤ) + (121 * 11 ^ n : ℤ) : ℚ) / 45

end

end A016308.P6912786171230420736

namespace A016308

/-- `(5*2^n-81*6^n+121*11^n)/45` -/
def P6912786171230420736.Spec : Prop :=
  ∀ n, P6912786171230420736.a n = (A016308 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6912786171230420736.correct : P6912786171230420736.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016308, Nat.add_sub_cancel, A016308.P6912786171230420736.a, A016308.P3432297855425964955.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016308

/-! ## A016308.P10298892122795268066

`A016174(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016308.P10298892122795268066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016174 n + 2 * a (n - 1)

end

end A016308.P10298892122795268066

namespace A016308

/-- `A016174(n)+2*a(n-1)` -/
def P10298892122795268066.Spec : Prop :=
  ∀ n, P10298892122795268066.a n = A016308 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10298892122795268066.correct : P10298892122795268066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016308] [A016308.P10298892122795268066.a, A016308.P3432297855425964955.a] [A016174, A016174.P8551957192791878564.a]

end A016308

/-! ## A016308.P15943592188417795447

`2*A016206(n)-A016200(n)`
-/

namespace A016308.P15943592188417795447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016206 n - A016200 n

end

end A016308.P15943592188417795447

namespace A016308

/-- `2*A016206(n)-A016200(n)` -/
def P15943592188417795447.Spec : Prop :=
  ∀ n, P15943592188417795447.a n = A016308 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15943592188417795447.correct : P15943592188417795447.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016308, Nat.add_sub_cancel, A016308.P15943592188417795447.a, A016308.P3432297855425964955.a, A016200, A016200.P6171531235258922616.a, A016206, A016206.P1387093161979373157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 100, -132] [1, -9, 20, -12] [1, -28, 291, -1424, 3416, -3840, 1584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -14, 35, -22] [1, -14, 60, -72] [1, -28, 291, -1424, 3416, -3840, 1584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -9, 20, -12] [1, -19, 100, -132] [1, -28, 291, -1424, 3416, -3840, 1584] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016308

/-! ## A016308.P6610537743723811224

`(A021204(n)+A016247(n))*2^(1-4/2)`
-/

namespace A016308.P6610537743723811224
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A021204 n + A016247 n : ℝ) * (2 : ℝ) ^ (1 - (4 : ℚ) / 2 : ℝ)

end

end A016308.P6610537743723811224

namespace A016308

/-- `(A021204(n)+A016247(n))*2^(1-4/2)` -/
def P6610537743723811224.Spec : Prop :=
  ∀ n, P6610537743723811224.a n = (A016308 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6610537743723811224.correct : P6610537743723811224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016308] [A016308.P6610537743723811224.a, A016308.P3432297855425964955.a] [A016247, A016247.P14504920159297350853.a, A021204, A021204.P9941965411782220331.a]

end A016308

/-!
# A016309: Expansion of 1/((1-2*x)*(1-6*x)*(1-12*x)).

The programs for A016309, the canonical program `A016309.P2741069688019761080` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016309 has offset 0).

The definition of A016309 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+108x^2-144x^3))` (program `A016309.P2741069688019761080`, by `A016309.P2741069688019761080.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016309.P2741069688019761080

`ogf(1/(1-20x+108x^2-144x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016309

/-- `ogf(1/(1-20x+108x^2-144x^3))` -/
def P2741069688019761080.Spec : Prop :=
  ∀ n, P2741069688019761080.a n = A016309 n

theorem P2741069688019761080.correct : P2741069688019761080.Spec := by
  intro n
  simp only [A016309]

end A016309

/-! ## A016309.P3283307143576306725

`18*a(n-1)-72*a(n-2)+2^n` with `a(0)=1, a(1)=20`
-/

namespace A016309.P3283307143576306725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  18 * a (n - 1) - 72 * a (n - 2) + (2 ^ n : ℤ)

end

end A016309.P3283307143576306725

namespace A016309

/-- `18*a(n-1)-72*a(n-2)+2^n` -/
def P3283307143576306725.Spec : Prop :=
  ∀ n, P3283307143576306725.a n = A016309 n

/-- Found by the tactic `generating_function`. -/
theorem P3283307143576306725.correct : P3283307143576306725.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016309, Nat.add_sub_cancel, A016309.P3283307143576306725.a, A016309.P2741069688019761080.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016309

/-! ## A016309.P10654979315034161409

`(24*12^n-15*6^n+2^n)/10`
-/

namespace A016309.P10654979315034161409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((24 * 12 ^ n : ℤ) - (15 * 6 ^ n : ℤ) + (2 ^ n : ℤ) : ℚ) / 10

end

end A016309.P10654979315034161409

namespace A016309

/-- `(24*12^n-15*6^n+2^n)/10` -/
def P10654979315034161409.Spec : Prop :=
  ∀ n, P10654979315034161409.a n = (A016309 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10654979315034161409.correct : P10654979315034161409.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016309, Nat.add_sub_cancel, A016309.P10654979315034161409.a, A016309.P2741069688019761080.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016309

/-! ## A016309.P17478382010737450301

`A071951(C(n+3, 2)+3)`
-/

namespace A016309.P17478382010737450301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071951 (Nat.choose (n + 3) 2 + 3)

end

end A016309.P17478382010737450301

namespace A016309

/-- `A071951(C(n+3, 2)+3)` -/
def P17478382010737450301.Spec : Prop :=
  ∀ n, P17478382010737450301.a n = A016309 n

end A016309

/-! ## A016309.P9520582274655523568

`2^n*A016211(n)`
-/

namespace A016309.P9520582274655523568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016211 n

end

end A016309.P9520582274655523568

namespace A016309

/-- `2^n*A016211(n)` -/
def P9520582274655523568.Spec : Prop :=
  ∀ n, P9520582274655523568.a n = A016309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9520582274655523568.correct : P9520582274655523568.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016309] [A016309.P9520582274655523568.a, A016309.P2741069688019761080.a] [A016211, A016211.P5068018464670714855.a]

end A016309

/-! ## A016309.P1749503322046180021

`A016175(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016309.P1749503322046180021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016175 n + 2 * a (n - 1)

end

end A016309.P1749503322046180021

namespace A016309

/-- `A016175(n)+2*a(n-1)` -/
def P1749503322046180021.Spec : Prop :=
  ∀ n, P1749503322046180021.a n = A016309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1749503322046180021.correct : P1749503322046180021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016309] [A016309.P1749503322046180021.a, A016309.P2741069688019761080.a] [A016175, A016175.P6061377898141435613.a]

end A016309

/-! ## A016309.P9564904851422243367

`∑[A016137(n)]*A000079(n)`
-/

namespace A016309.P9564904851422243367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016309.P9564904851422243367

namespace A016309

/-- `∑[A016137(n)]*A000079(n)` -/
def P9564904851422243367.Spec : Prop :=
  ∀ n, P9564904851422243367.a n = A016309 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9564904851422243367.correct : P9564904851422243367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016309] [A016309.P9564904851422243367.f1, A016309.P9564904851422243367.a, A016309.P2741069688019761080.a] [A000079, A000079.P10855139691139572931.a, A016137, A016137.P7110789781281524155.a]

end A016309

/-! ## A016309.P2434859034178413076

`A071951(∑[n+2]+4)`
-/

namespace A016309.P2434859034178413076
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071951 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A016309.P2434859034178413076

namespace A016309

/-- `A071951(∑[n+2]+4)` -/
def P2434859034178413076.Spec : Prop :=
  ∀ n, P2434859034178413076.a n = A016309 n

end A016309

/-!
# A016310: Inverse of 2301st cyclotomic polynomial.

The programs for A016310, there is no canonical definition to state claims against.
-/

/-! ## A016310.P4080350307853613361

`round(A016076(n)/Δ[A283002(n+1)])`
-/

namespace A016310.P4080350307853613361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283002 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016076 n : ℚ) / (f1 (n + 1) - f1 n : ℚ))

end

end A016310.P4080350307853613361

/-!
# A016311: Expansion of 1/((1-2*x)*(1-7*x)*(1-8*x)).

The programs for A016311, the canonical program `A016311.P7022180125595213816` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016311 has offset 0).

The definition of A016311 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+86x^2-112x^3))` (program `A016311.P7022180125595213816`, by `A016311.P7022180125595213816.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016311.P7022180125595213816

`ogf(1/(1-17x+86x^2-112x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016311

/-- `ogf(1/(1-17x+86x^2-112x^3))` -/
def P7022180125595213816.Spec : Prop :=
  ∀ n, P7022180125595213816.a n = A016311 n

theorem P7022180125595213816.correct : P7022180125595213816.Spec := by
  intro n
  simp only [A016311]

end A016311

/-! ## A016311.P12833808353380715472

`15*a(n-1)-56*a(n-2)+2^n` with `a(0)=1, a(1)=17`
-/

namespace A016311.P12833808353380715472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 17] fun n a =>
  15 * a (n - 1) - 56 * a (n - 2) + (2 ^ n : ℤ)

end

end A016311.P12833808353380715472

namespace A016311

/-- `15*a(n-1)-56*a(n-2)+2^n` -/
def P12833808353380715472.Spec : Prop :=
  ∀ n, P12833808353380715472.a n = A016311 n

/-- Found by the tactic `generating_function`. -/
theorem P12833808353380715472.correct : P12833808353380715472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P12833808353380715472.a, A016311.P7022180125595213816.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016311

/-! ## A016311.P8808602689730333380

`A016131(n+1)-A016130(n+1)`
-/

namespace A016311.P8808602689730333380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016131 (n + 1) - A016130 (n + 1)

end

end A016311.P8808602689730333380

namespace A016311

/-- `A016131(n+1)-A016130(n+1)` -/
def P8808602689730333380.Spec : Prop :=
  ∀ n, P8808602689730333380.a n = A016311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8808602689730333380.correct : P8808602689730333380.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P8808602689730333380.a, A016311.P7022180125595213816.a, A016130, A016130.P3892296667253208942.a, A016131, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -17, 86, -112] [1] [1, -17, 86, -112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 16] [1, -7] [1, -17, 86, -112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -9, 14] [1, -8] [1, -17, 86, -112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016311

/-! ## A016311.P10562118202081732105

`(160*8^n-147*7^n+2*2^n)/15`
-/

namespace A016311.P10562118202081732105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((160 * 8 ^ n : ℤ) - (147 * 7 ^ n : ℤ) + (2 * 2 ^ n : ℤ) : ℚ) / 15

end

end A016311.P10562118202081732105

namespace A016311

/-- `(160*8^n-147*7^n+2*2^n)/15` -/
def P10562118202081732105.Spec : Prop :=
  ∀ n, P10562118202081732105.a n = (A016311 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10562118202081732105.correct : P10562118202081732105.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P10562118202081732105.a, A016311.P7022180125595213816.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016311

/-! ## A016311.P16560438308197265590

`∑[A257288(n)]+2*a(n-1)` with `a(0)=1`
-/

namespace A016311.P16560438308197265590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257288 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A016311.P16560438308197265590

namespace A016311

/-- `∑[A257288(n)]+2*a(n-1)` -/
def P16560438308197265590.Spec : Prop :=
  ∀ n, P16560438308197265590.a n = A016311 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16560438308197265590.correct : P16560438308197265590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016311] [A016311.P16560438308197265590.f1, A016311.P16560438308197265590.a, A016311.P7022180125595213816.a] [A257288, A257288.P3201783179135902891.a]

end A016311

/-! ## A016311.P8993926271392661649

`Δ[A016203(n)-A016201(n)]`
-/

namespace A016311.P8993926271392661649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016203 n - A016201 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016311.P8993926271392661649

namespace A016311

/-- `Δ[A016203(n)-A016201(n)]` -/
def P8993926271392661649.Spec : Prop :=
  ∀ n, P8993926271392661649.a n = A016311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8993926271392661649.correct : P8993926271392661649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P8993926271392661649.f1, A016311.P8993926271392661649.a, A016311.P7022180125595213816.a, A016201, A016201.P10001800118573744383.a, A016203, A016203.P7126407393667645327.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 86, -112] [1, -10, 23, -14] [1, -27, 279, -1377, 3336, -3780, 1568] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 26, -16] [1, -16, 77, -98] [1, -27, 279, -1377, 3336, -3780, 1568] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -10, 23, -14] [1, -17, 86, -112] [1, -27, 279, -1377, 3336, -3780, 1568] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 26, -16] [1, -16, 77, -98] [1, -27, 279, -1377, 3336, -3780, 1568] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -10, 23, -14] [1, -17, 86, -112] [1, -27, 279, -1377, 3336, -3780, 1568] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016311

/-! ## A016311.P15731167266054114390

`2*A016305(n)-A016304(n)`
-/

namespace A016311.P15731167266054114390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016305 n - A016304 n

end

end A016311.P15731167266054114390

namespace A016311

/-- `2*A016305(n)-A016304(n)` -/
def P15731167266054114390.Spec : Prop :=
  ∀ n, P15731167266054114390.a n = A016311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15731167266054114390.correct : P15731167266054114390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P15731167266054114390.a, A016311.P7022180125595213816.a, A016304, A016304.P17050932384313392448.a, A016305, A016305.P3694826121651103929.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 86, -112] [1, -15, 68, -84] [1, -32, 409, -2642, 8956, -14840, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 76, -96] [1, -16, 77, -98] [1, -32, 409, -2642, 8956, -14840, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 68, -84] [1, -17, 86, -112] [1, -32, 409, -2642, 8956, -14840, 9408] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016311

/-! ## A016311.P2293684839932078020

`Δ[A016203(n)]-A016130(n+1)`
-/

namespace A016311.P2293684839932078020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016130 (n + 1)

end

end A016311.P2293684839932078020

namespace A016311

/-- `Δ[A016203(n)]-A016130(n+1)` -/
def P2293684839932078020.Spec : Prop :=
  ∀ n, P2293684839932078020.a n = A016311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2293684839932078020.correct : P2293684839932078020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P2293684839932078020.f1, A016311.P2293684839932078020.a, A016311.P7022180125595213816.a, A016130, A016130.P3892296667253208942.a, A016203, A016203.P7126407393667645327.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 86, -112] [1, -11, 26, -16] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 26, -16] [1, -17, 86, -112] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -9, 14] [1, -19, 114, -224, 128] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 26, -16] [1, -17, 86, -112] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016311

/-! ## A016311.P5874209240374354750

`Δ[A016203(n)-A016130(n)]-A016130(n)`
-/

namespace A016311.P5874209240374354750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016203 n - A016130 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016130 n

end

end A016311.P5874209240374354750

namespace A016311

/-- `Δ[A016203(n)-A016130(n)]-A016130(n)` -/
def P5874209240374354750.Spec : Prop :=
  ∀ n, P5874209240374354750.a n = A016311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5874209240374354750.correct : P5874209240374354750.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P5874209240374354750.f1, A016311.P5874209240374354750.a, A016311.P7022180125595213816.a, A016130, A016130.P3892296667253208942.a, A016203, A016203.P7126407393667645327.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 86, -112] [1, -11, 26, -16] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 26, -16] [1, -17, 86, -112] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -9, 14] [1, -19, 114, -224, 128] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 26, -16] [1, -17, 86, -112] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -9, 14] [1, -19, 114, -224, 128] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016311

/-! ## A016311.P2429701012003363761

`A016203(n+1)-(A016203(n)+A016130(n+1))`
-/

namespace A016311.P2429701012003363761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016203 (n + 1) - (A016203 n + A016130 (n + 1))

end

end A016311.P2429701012003363761

namespace A016311

/-- `A016203(n+1)-(A016203(n)+A016130(n+1))` -/
def P2429701012003363761.Spec : Prop :=
  ∀ n, P2429701012003363761.a n = A016311 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2429701012003363761.correct : P2429701012003363761.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016311, Nat.add_sub_cancel, A016311.P2429701012003363761.a, A016311.P7022180125595213816.a, A016130, A016130.P3892296667253208942.a, A016203, A016203.P7126407393667645327.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 86, -112] [1, -11, 26, -16] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 26, -16] [1, -17, 86, -112] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -9, 14] [1, -19, 114, -224, 128] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 26, -16] [1, -17, 86, -112] [1, -28, 299, -1516, 3740, -4288, 1792] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016311

/-!
# A016312: Expansion of g.f. 1/((1 - 2*x)*(1 - 7*x)*(1 - 9*x)).

The programs for A016312, the canonical program `A016312.P11406788407636616888` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016312 has offset 0).

The definition of A016312 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+95x^2-126x^3))` (program `A016312.P11406788407636616888`, by `A016312.P11406788407636616888.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016312.P11406788407636616888

`ogf(1/(1-18x+95x^2-126x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016312

/-- `ogf(1/(1-18x+95x^2-126x^3))` -/
def P11406788407636616888.Spec : Prop :=
  ∀ n, P11406788407636616888.a n = A016312 n

theorem P11406788407636616888.correct : P11406788407636616888.Spec := by
  intro n
  simp only [A016312]

end A016312

/-! ## A016312.P8538248273770837200

`18*a(n-1)-95*a(n-2)+126*a(n-3)` with `a(0)=1, a(1)=18, a(2)=229`
-/

namespace A016312.P8538248273770837200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18, 229] fun n a =>
  18 * a (n - 1) - 95 * a (n - 2) + 126 * a (n - 3)

end

end A016312.P8538248273770837200

namespace A016312

/-- `18*a(n-1)-95*a(n-2)+126*a(n-3)` -/
def P8538248273770837200.Spec : Prop :=
  ∀ n, P8538248273770837200.a n = A016312 n

/-- Found by the tactic `generating_function`. -/
theorem P8538248273770837200.correct : P8538248273770837200.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016312, Nat.add_sub_cancel, A016312.P8538248273770837200.a, A016312.P11406788407636616888.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016312

/-! ## A016312.P3274793530391149438

`A016130(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A016312.P3274793530391149438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016130 n + 9 * a (n - 1)

end

end A016312.P3274793530391149438

namespace A016312

/-- `A016130(n)+9*a(n-1)` -/
def P3274793530391149438.Spec : Prop :=
  ∀ n, P3274793530391149438.a n = A016312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3274793530391149438.correct : P3274793530391149438.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016312] [A016312.P3274793530391149438.a, A016312.P11406788407636616888.a] [A016130, A016130.P3892296667253208942.a]

end A016312

/-! ## A016312.P15094505344832067875

`A081202(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016312.P15094505344832067875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081202 (n + 1) + 2 * a (n - 1)

end

end A016312.P15094505344832067875

namespace A016312

/-- `A081202(n+1)+2*a(n-1)` -/
def P15094505344832067875.Spec : Prop :=
  ∀ n, P15094505344832067875.a n = A016312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15094505344832067875.correct : P15094505344832067875.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016312] [A016312.P15094505344832067875.a, A016312.P11406788407636616888.a] [A081202, A081202.P8128029862768796515.a]

end A016312

/-! ## A016312.P2320768307322263734

`a(n-1)+A016178(n)+a(n-1)` with `a(0)=1`
-/

namespace A016312.P2320768307322263734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016178 n + a (n - 1))

end

end A016312.P2320768307322263734

namespace A016312

/-- `a(n-1)+A016178(n)+a(n-1)` -/
def P2320768307322263734.Spec : Prop :=
  ∀ n, P2320768307322263734.a n = A016312 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2320768307322263734.correct : P2320768307322263734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016312] [A016312.P2320768307322263734.a, A016312.P11406788407636616888.a] [A016178, A016178.P15154493142334479972.a]

end A016312

/-! ## A016312.P6558947489424252183

`2*A016298(n)-A016296(n)`
-/

namespace A016312.P6558947489424252183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016298 n - A016296 n

end

end A016312.P6558947489424252183

namespace A016312

/-- `2*A016298(n)-A016296(n)` -/
def P6558947489424252183.Spec : Prop :=
  ∀ n, P6558947489424252183.a n = A016312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6558947489424252183.correct : P6558947489424252183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016312, Nat.add_sub_cancel, A016312.P6558947489424252183.a, A016312.P11406788407636616888.a, A016296, A016296.P14472339762622013823.a, A016298, A016298.P4630635340952147726.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -14, 59, -70] [1, -32, 406, -2588, 8629, -14084, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 73, -90] [1, -16, 77, -98] [1, -32, 406, -2588, 8629, -14084, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -14, 59, -70] [1, -18, 95, -126] [1, -32, 406, -2588, 8629, -14084, 8820] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016312

/-! ## A016312.P16954204751064743995

`(A016316(n)+A016311(n))/2`
-/

namespace A016312.P16954204751064743995
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016316 n + A016311 n : ℚ) / 2

end

end A016312.P16954204751064743995

namespace A016312

/-- `(A016316(n)+A016311(n))/2` -/
def P16954204751064743995.Spec : Prop :=
  ∀ n, P16954204751064743995.a n = (A016312 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16954204751064743995.correct : P16954204751064743995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016312, Nat.add_sub_cancel, A016312.P16954204751064743995.a, A016312.P11406788407636616888.a, A016311, A016311.P7022180125595213816.a, A016316, A016316.P11305439540744214303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -17, 86, -112] [1, -35, 487, -3401, 12328, -21476, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 106, -144] [1, -16, 77, -98] [1, -35, 487, -3401, 12328, -21476, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 86, -112] [1, -18, 95, -126] [1, -35, 487, -3401, 12328, -21476, 14112] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016312

/-! ## A016312.P13181239955419478258

`2*A019613(n)-A025972(n)`
-/

namespace A016312.P13181239955419478258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019613 n - A025972 n

end

end A016312.P13181239955419478258

namespace A016312

/-- `2*A019613(n)-A025972(n)` -/
def P13181239955419478258.Spec : Prop :=
  ∀ n, P13181239955419478258.a n = A016312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13181239955419478258.correct : P13181239955419478258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016312, Nat.add_sub_cancel, A016312.P13181239955419478258.a, A016312.P11406788407636616888.a, A019613, A019613.P7805268830255396809.a, A025972, A025972.P1650319519629071089.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -20, 127, -252] [1, -38, 582, -4564, 19121, -39942, 31752] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 167, -506, 504] [1, -16, 63] [1, -38, 582, -4564, 19121, -39942, 31752] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 127, -252] [1, -18, 95, -126] [1, -38, 582, -4564, 19121, -39942, 31752] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016312

/-! ## A016312.P2717576026134073538

`2*A019613(n)-(2*A021229(n)-A021084(n))`
-/

namespace A016312.P2717576026134073538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019613 n - (2 * A021229 n - A021084 n)

end

end A016312.P2717576026134073538

namespace A016312

/-- `2*A019613(n)-(2*A021229(n)-A021084(n))` -/
def P2717576026134073538.Spec : Prop :=
  ∀ n, P2717576026134073538.a n = A016312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2717576026134073538.correct : P2717576026134073538.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016312, Nat.add_sub_cancel, A016312.P2717576026134073538.a, A016312.P11406788407636616888.a, A019613, A019613.P7805268830255396809.a, A021084, A021084.P18326648266188707244.a, A021229, A021229.P11328576648863332156.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -18, 95, -126] [1, -36, 524, -3958, 16563, -37862, 42912, -18144] [1, -54, 1267, -16936, 142123, -778030, 2796621, -6474388, 9173844, -7130592, 2286144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -19, 113, -221, 126] [1, -35, 489, -3469, 13094, -24768, 18144] [1, -54, 1267, -16936, 142123, -778030, 2796621, -6474388, 9173844, -7130592, 2286144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -16, 77, -134, 72] [1, -38, 582, -4564, 19121, -39942, 31752] [1, -54, 1267, -16936, 142123, -778030, 2796621, -6474388, 9173844, -7130592, 2286144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1] [1, -20, 127, -252] [1, -34, 460, -3166, 11815, -23728, 23724, -9072] [1, -54, 1267, -16936, 142123, -778030, 2796621, -6474388, 9173844, -7130592, 2286144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016312

/-! ## A016312.P13175320817613524659

`2*A016314(n)-A016322(n)`
-/

namespace A016312.P13175320817613524659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016314 n - A016322 n

end

end A016312.P13175320817613524659

namespace A016312

/-- `2*A016314(n)-A016322(n)` -/
def P13175320817613524659.Spec : Prop :=
  ∀ n, P13175320817613524659.a n = A016312 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13175320817613524659.correct : P13175320817613524659.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016312, Nat.add_sub_cancel, A016312.P13175320817613524659.a, A016312.P11406788407636616888.a, A016314, A016314.P17577069745223508229.a, A016322, A016322.P2833447724312579266.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -20, 113, -154] [1, -38, 568, -4214, 16027, -28868, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 139, -198] [1, -16, 77, -98] [1, -38, 568, -4214, 16027, -28868, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 113, -154] [1, -18, 95, -126] [1, -38, 568, -4214, 16027, -28868, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016312

/-!
# A016313: Expansion of 1/((1-2*x)*(1-7*x)*(1-10*x)).

The programs for A016313, the canonical program `A016313.P8200083047995504706` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016313 has offset 0).

The definition of A016313 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+104x^2-140x^3))` (program `A016313.P8200083047995504706`, by `A016313.P8200083047995504706.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016313.P8200083047995504706

`ogf(1/(1-19x+104x^2-140x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016313

/-- `ogf(1/(1-19x+104x^2-140x^3))` -/
def P8200083047995504706.Spec : Prop :=
  ∀ n, P8200083047995504706.a n = A016313 n

theorem P8200083047995504706.correct : P8200083047995504706.Spec := by
  intro n
  simp only [A016313]

end A016313

/-! ## A016313.P10318653531915972602

`17*a(n-1)-70*a(n-2)+2^n` with `a(0)=1, a(1)=19`
-/

namespace A016313.P10318653531915972602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  17 * a (n - 1) - 70 * a (n - 2) + (2 ^ n : ℤ)

end

end A016313.P10318653531915972602

namespace A016313

/-- `17*a(n-1)-70*a(n-2)+2^n` -/
def P10318653531915972602.Spec : Prop :=
  ∀ n, P10318653531915972602.a n = A016313 n

/-- Found by the tactic `generating_function`. -/
theorem P10318653531915972602.correct : P10318653531915972602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016313, Nat.add_sub_cancel, A016313.P10318653531915972602.a, A016313.P8200083047995504706.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016313

/-! ## A016313.P4281576910084085253

`2^n/10-49*7^n/15+25*10^n/6`
-/

namespace A016313.P4281576910084085253
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) / 10 - (49 * 7 ^ n : ℚ) / 15 + (25 * 10 ^ n : ℚ) / 6

end

end A016313.P4281576910084085253

namespace A016313

/-- `2^n/10-49*7^n/15+25*10^n/6` -/
def P4281576910084085253.Spec : Prop :=
  ∀ n, P4281576910084085253.a n = (A016313 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4281576910084085253.correct : P4281576910084085253.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016313, Nat.add_sub_cancel, A016313.P4281576910084085253.a, A016313.P8200083047995504706.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016313

/-! ## A016313.P11810433116413468479

`(A021234(n)+A016252(n))/2`
-/

namespace A016313.P11810433116413468479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A021234 n + A016252 n : ℚ) / 2

end

end A016313.P11810433116413468479

namespace A016313

/-- `(A021234(n)+A016252(n))/2` -/
def P11810433116413468479.Spec : Prop :=
  ∀ n, P11810433116413468479.a n = (A016313 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11810433116413468479.correct : P11810433116413468479.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016313, Nat.add_sub_cancel, A016313.P11810433116413468479.a, A016313.P8200083047995504706.a, A016252, A016252.P12329399153663432711.a, A021234, A021234.P15410938248954583349.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 104, -140] [1, -18, 87, -70] [1, -37, 533, -3735, 12898, -19460, 9800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 123, -244, 140] [1, -17, 70] [1, -37, 533, -3735, 12898, -19460, 9800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 87, -70] [1, -19, 104, -140] [1, -37, 533, -3735, 12898, -19460, 9800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016313

/-!
# A016314: Expansion of 1/((1-2x)*(1-7x)*(1-11x)).

The programs for A016314, the canonical program `A016314.P17577069745223508229` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016314 has offset 0).

The definition of A016314 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+113x^2-154x^3))` (program `A016314.P17577069745223508229`, by `A016314.P17577069745223508229.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016314.P17577069745223508229

`ogf(1/(1-20x+113x^2-154x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016314

/-- `ogf(1/(1-20x+113x^2-154x^3))` -/
def P17577069745223508229.Spec : Prop :=
  ∀ n, P17577069745223508229.a n = A016314 n

theorem P17577069745223508229.correct : P17577069745223508229.Spec := by
  intro n
  simp only [A016314]

end A016314

/-! ## A016314.P16345865917937234617

`18*a(n-1)-77*a(n-2)+2^n` with `a(0)=1, a(1)=20`
-/

namespace A016314.P16345865917937234617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  18 * a (n - 1) - 77 * a (n - 2) + (2 ^ n : ℤ)

end

end A016314.P16345865917937234617

namespace A016314

/-- `18*a(n-1)-77*a(n-2)+2^n` -/
def P16345865917937234617.Spec : Prop :=
  ∀ n, P16345865917937234617.a n = A016314 n

/-- Found by the tactic `generating_function`. -/
theorem P16345865917937234617.correct : P16345865917937234617.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016314, Nat.add_sub_cancel, A016314.P16345865917937234617.a, A016314.P17577069745223508229.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016314

/-! ## A016314.P3821139599335263334

`4*2^n/45-49*7^n/20+121*11^n/36`
-/

namespace A016314.P3821139599335263334
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * 2 ^ n : ℚ) / 45 - (49 * 7 ^ n : ℚ) / 20 + (121 * 11 ^ n : ℚ) / 36

end

end A016314.P3821139599335263334

namespace A016314

/-- `4*2^n/45-49*7^n/20+121*11^n/36` -/
def P3821139599335263334.Spec : Prop :=
  ∀ n, P3821139599335263334.a n = (A016314 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3821139599335263334.correct : P3821139599335263334.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016314, Nat.add_sub_cancel, A016314.P3821139599335263334.a, A016314.P17577069745223508229.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016314

/-! ## A016314.P4458293378431286019

`(A016322(n)+A016312(n))/2`
-/

namespace A016314.P4458293378431286019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016322 n + A016312 n : ℚ) / 2

end

end A016314.P4458293378431286019

namespace A016314

/-- `(A016322(n)+A016312(n))/2` -/
def P4458293378431286019.Spec : Prop :=
  ∀ n, P4458293378431286019.a n = (A016314 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4458293378431286019.correct : P4458293378431286019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016314, Nat.add_sub_cancel, A016314.P4458293378431286019.a, A016314.P17577069745223508229.a, A016312, A016312.P11406788407636616888.a, A016322, A016322.P2833447724312579266.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 113, -154] [1, -18, 95, -126] [1, -38, 568, -4214, 16027, -28868, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 139, -198] [1, -16, 77, -98] [1, -38, 568, -4214, 16027, -28868, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -20, 113, -154] [1, -38, 568, -4214, 16027, -28868, 19404] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016314

/-!
# A016315: Expansion of g.f. 1/((1 - 2*x)*(1 - 7*x)*(1 - 12*x)).

The programs for A016315, the canonical program `A016315.P5175093448313470322` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016315 has offset 0).

The definition of A016315 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+122x^2-168x^3))` (program `A016315.P5175093448313470322`, by `A016315.P5175093448313470322.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016315.P5175093448313470322

`ogf(1/(1-21x+122x^2-168x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016315

/-- `ogf(1/(1-21x+122x^2-168x^3))` -/
def P5175093448313470322.Spec : Prop :=
  ∀ n, P5175093448313470322.a n = A016315 n

theorem P5175093448313470322.correct : P5175093448313470322.Spec := by
  intro n
  simp only [A016315]

end A016315

/-! ## A016315.P1117193170948779150

`19*a(n-1)-84*a(n-2)+2^n` with `a(0)=1, a(1)=21`
-/

namespace A016315.P1117193170948779150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  19 * a (n - 1) - 84 * a (n - 2) + (2 ^ n : ℤ)

end

end A016315.P1117193170948779150

namespace A016315

/-- `19*a(n-1)-84*a(n-2)+2^n` -/
def P1117193170948779150.Spec : Prop :=
  ∀ n, P1117193170948779150.a n = A016315 n

/-- Found by the tactic `generating_function`. -/
theorem P1117193170948779150.correct : P1117193170948779150.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016315, Nat.add_sub_cancel, A016315.P1117193170948779150.a, A016315.P5175093448313470322.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016315

/-! ## A016315.P12289681622990351125

`2*2^n/25-49*7^n/25+72*12^n/25`
-/

namespace A016315.P12289681622990351125
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * 2 ^ n : ℚ) / 25 - (49 * 7 ^ n : ℚ) / 25 + (72 * 12 ^ n : ℚ) / 25

end

end A016315.P12289681622990351125

namespace A016315

/-- `2*2^n/25-49*7^n/25+72*12^n/25` -/
def P12289681622990351125.Spec : Prop :=
  ∀ n, P12289681622990351125.a n = (A016315 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12289681622990351125.correct : P12289681622990351125.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016315, Nat.add_sub_cancel, A016315.P12289681622990351125.a, A016315.P5175093448313470322.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016315

/-! ## A016315.P5328902893019285899

`(A026543(n)+A016304(n))/2`
-/

namespace A016315.P5328902893019285899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A026543 n + A016304 n : ℚ) / 2

end

end A016315.P5328902893019285899

namespace A016315

/-- `(A026543(n)+A016304(n))/2` -/
def P5328902893019285899.Spec : Prop :=
  ∀ n, P5328902893019285899.a n = (A016315 n : ℚ)

end A016315

/-!
# A016316: Expansion of 1/((1-2x)*(1-8x)*(1-9x)).

The programs for A016316, the canonical program `A016316.P11305439540744214303` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016316 has offset 0).

The definition of A016316 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+106x^2-144x^3))` (program `A016316.P11305439540744214303`, by `A016316.P11305439540744214303.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016316.P11305439540744214303

`ogf(1/(1-19x+106x^2-144x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016316

/-- `ogf(1/(1-19x+106x^2-144x^3))` -/
def P11305439540744214303.Spec : Prop :=
  ∀ n, P11305439540744214303.a n = A016316 n

theorem P11305439540744214303.correct : P11305439540744214303.Spec := by
  intro n
  simp only [A016316]

end A016316

/-! ## A016316.P8660859174588348791

`17*a(n-1)-72*a(n-2)+2^n` with `a(0)=1, a(1)=19`
-/

namespace A016316.P8660859174588348791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 19] fun n a =>
  17 * a (n - 1) - 72 * a (n - 2) + (2 ^ n : ℤ)

end

end A016316.P8660859174588348791

namespace A016316

/-- `17*a(n-1)-72*a(n-2)+2^n` -/
def P8660859174588348791.Spec : Prop :=
  ∀ n, P8660859174588348791.a n = A016316 n

/-- Found by the tactic `generating_function`. -/
theorem P8660859174588348791.correct : P8660859174588348791.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016316, Nat.add_sub_cancel, A016316.P8660859174588348791.a, A016316.P11305439540744214303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016316

/-! ## A016316.P11317461916708168717

`A016133(n+1)-A016131(n+1)`
-/

namespace A016316.P11317461916708168717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016133 (n + 1) - A016131 (n + 1)

end

end A016316.P11317461916708168717

namespace A016316

/-- `A016133(n+1)-A016131(n+1)` -/
def P11317461916708168717.Spec : Prop :=
  ∀ n, P11317461916708168717.a n = A016316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11317461916708168717.correct : P11317461916708168717.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016316, Nat.add_sub_cancel, A016316.P11317461916708168717.a, A016316.P11305439540744214303.a, A016131, A016131.P14985716557385400033.a, A016133, A016133.P5590822613162043042.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -19, 106, -144] [1] [1, -19, 106, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 18] [1, -8] [1, -19, 106, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 16] [1, -9] [1, -19, 106, -144] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016316

/-! ## A016316.P6641268384838078444

`2^(n+1)/21-4*8^(n+1)/3+9^(n+2)/7`
-/

namespace A016316.P6641268384838078444
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℚ) / 21 - (4 * 8 ^ (n + 1) : ℚ) / 3 + (9 ^ (n + 2) : ℚ) / 7

end

end A016316.P6641268384838078444

namespace A016316

/-- `2^(n+1)/21-4*8^(n+1)/3+9^(n+2)/7` -/
def P6641268384838078444.Spec : Prop :=
  ∀ n, P6641268384838078444.a n = (A016316 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6641268384838078444.correct : P6641268384838078444.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016316, Nat.add_sub_cancel, A016316.P6641268384838078444.a, A016316.P11305439540744214303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016316

/-! ## A016316.P7453480037903758571

`Δ[A016204(n)-A016203(n)]`
-/

namespace A016316.P7453480037903758571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016204 n - A016203 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016316.P7453480037903758571

namespace A016316

/-- `Δ[A016204(n)-A016203(n)]` -/
def P7453480037903758571.Spec : Prop :=
  ∀ n, P7453480037903758571.a n = A016316 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7453480037903758571.correct : P7453480037903758571.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016316, Nat.add_sub_cancel, A016316.P7453480037903758571.f1, A016316.P7453480037903758571.a, A016316.P11305439540744214303.a, A016203, A016203.P7126407393667645327.a, A016204, A016204.P13434533595164248605.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -19, 106, -144] [1, -11, 26, -16] [1, -30, 341, -1820, 4644, -5440, 2304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 29, -18] [1, -18, 96, -128] [1, -30, 341, -1820, 4644, -5440, 2304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 26, -16] [1, -19, 106, -144] [1, -30, 341, -1820, 4644, -5440, 2304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -12, 29, -18] [1, -18, 96, -128] [1, -30, 341, -1820, 4644, -5440, 2304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 26, -16] [1, -19, 106, -144] [1, -30, 341, -1820, 4644, -5440, 2304] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016316

/-!
# A016317: Expansion of 1/((1-2x)(1-8x)(1-10x)).

The programs for A016317, the canonical program `A016317.P7368477840031860448` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016317 has offset 0).

The definition of A016317 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+116x^2-160x^3))` (program `A016317.P7368477840031860448`, by `A016317.P7368477840031860448.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016317.P7368477840031860448

`ogf(1/(1-20x+116x^2-160x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016317

/-- `ogf(1/(1-20x+116x^2-160x^3))` -/
def P7368477840031860448.Spec : Prop :=
  ∀ n, P7368477840031860448.a n = A016317 n

theorem P7368477840031860448.correct : P7368477840031860448.Spec := by
  intro n
  simp only [A016317]

end A016317

/-! ## A016317.P15613791546372325043

`(75*10^n+2^n-8^(n+2))/12`
-/

namespace A016317.P15613791546372325043
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((75 * 10 ^ n + 2 ^ n : ℤ) - (8 ^ (n + 2) : ℤ) : ℚ) / 12

end

end A016317.P15613791546372325043

namespace A016317

/-- `(75*10^n+2^n-8^(n+2))/12` -/
def P15613791546372325043.Spec : Prop :=
  ∀ n, P15613791546372325043.a n = (A016317 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15613791546372325043.correct : P15613791546372325043.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016317, Nat.add_sub_cancel, A016317.P15613791546372325043.a, A016317.P7368477840031860448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016317

/-! ## A016317.P16055473397431174586

`18*a(n-1)-80*a(n-2)+2^n` with `a(0)=1, a(1)=20`
-/

namespace A016317.P16055473397431174586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  18 * a (n - 1) - 80 * a (n - 2) + (2 ^ n : ℤ)

end

end A016317.P16055473397431174586

namespace A016317

/-- `18*a(n-1)-80*a(n-2)+2^n` -/
def P16055473397431174586.Spec : Prop :=
  ∀ n, P16055473397431174586.a n = A016317 n

/-- Found by the tactic `generating_function`. -/
theorem P16055473397431174586.correct : P16055473397431174586.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016317, Nat.add_sub_cancel, A016317.P16055473397431174586.a, A016317.P7368477840031860448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016317

/-! ## A016317.P8493682595116371737

`2^n*A016218(n)`
-/

namespace A016317.P8493682595116371737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016218 n

end

end A016317.P8493682595116371737

namespace A016317

/-- `2^n*A016218(n)` -/
def P8493682595116371737.Spec : Prop :=
  ∀ n, P8493682595116371737.a n = A016317 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8493682595116371737.correct : P8493682595116371737.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016317] [A016317.P8493682595116371737.a, A016317.P7368477840031860448.a] [A016218, A016218.P1662710567458199228.a]

end A016317

/-! ## A016317.P6561275166384977478

`A016186(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016317.P6561275166384977478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016186 n + 2 * a (n - 1)

end

end A016317.P6561275166384977478

namespace A016317

/-- `A016186(n)+2*a(n-1)` -/
def P6561275166384977478.Spec : Prop :=
  ∀ n, P6561275166384977478.a n = A016317 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6561275166384977478.correct : P6561275166384977478.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016317] [A016317.P6561275166384977478.a, A016317.P7368477840031860448.a] [A016186, A016186.P10502437946572276164.a]

end A016317

/-! ## A016317.P17389533735843006102

`A016131(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A016317.P17389533735843006102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016131 n + 10 * a (n - 1)

end

end A016317.P17389533735843006102

namespace A016317

/-- `A016131(n)+10*a(n-1)` -/
def P17389533735843006102.Spec : Prop :=
  ∀ n, P17389533735843006102.a n = A016317 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17389533735843006102.correct : P17389533735843006102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016317] [A016317.P17389533735843006102.a, A016317.P7368477840031860448.a] [A016131, A016131.P14985716557385400033.a]

end A016317

/-! ## A016317.P2785224973012465066

`A016134(n)+4*2*a(n-1)` with `a(0)=1`
-/

namespace A016317.P2785224973012465066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016134 n + 4 * (2 * a (n - 1))

end

end A016317.P2785224973012465066

namespace A016317

/-- `A016134(n)+4*2*a(n-1)` -/
def P2785224973012465066.Spec : Prop :=
  ∀ n, P2785224973012465066.a n = A016317 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2785224973012465066.correct : P2785224973012465066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016317] [A016317.P2785224973012465066.a, A016317.P7368477840031860448.a] [A016134, A016134.P6392671410781912586.a]

end A016317

/-!
# A016318: Expansion of 1/((1-2x)(1-8x)(1-11x)).

The programs for A016318, the canonical program `A016318.P5603485510193658821` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016318 has offset 0).

The definition of A016318 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+126x^2-176x^3))` (program `A016318.P5603485510193658821`, by `A016318.P5603485510193658821.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016318.P5603485510193658821

`ogf(1/(1-21x+126x^2-176x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016318

/-- `ogf(1/(1-21x+126x^2-176x^3))` -/
def P5603485510193658821.Spec : Prop :=
  ∀ n, P5603485510193658821.a n = A016318 n

theorem P5603485510193658821.correct : P5603485510193658821.Spec := by
  intro n
  simp only [A016318]

end A016318

/-! ## A016318.P18257291233961585004

`19*a(n-1)-88*a(n-2)+2^n` with `a(0)=1, a(1)=21`
-/

namespace A016318.P18257291233961585004
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  19 * a (n - 1) - 88 * a (n - 2) + (2 ^ n : ℤ)

end

end A016318.P18257291233961585004

namespace A016318

/-- `19*a(n-1)-88*a(n-2)+2^n` -/
def P18257291233961585004.Spec : Prop :=
  ∀ n, P18257291233961585004.a n = A016318 n

/-- Found by the tactic `generating_function`. -/
theorem P18257291233961585004.correct : P18257291233961585004.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016318, Nat.add_sub_cancel, A016318.P18257291233961585004.a, A016318.P5603485510193658821.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016318

/-! ## A016318.P12200752155899297323

`(11^(n+2)+2^(n+1)-96*8^n)/27`
-/

namespace A016318.P12200752155899297323
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 2) + 2 ^ (n + 1) : ℤ) - (96 * 8 ^ n : ℤ) : ℚ) / 27

end

end A016318.P12200752155899297323

namespace A016318

/-- `(11^(n+2)+2^(n+1)-96*8^n)/27` -/
def P12200752155899297323.Spec : Prop :=
  ∀ n, P12200752155899297323.a n = (A016318 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12200752155899297323.correct : P12200752155899297323.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016318, Nat.add_sub_cancel, A016318.P12200752155899297323.a, A016318.P5603485510193658821.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016318

/-! ## A016318.P5175566027509600773

`a(n-1)+A016187(n)+a(n-1)` with `a(0)=1`
-/

namespace A016318.P5175566027509600773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016187 n + a (n - 1))

end

end A016318.P5175566027509600773

namespace A016318

/-- `a(n-1)+A016187(n)+a(n-1)` -/
def P5175566027509600773.Spec : Prop :=
  ∀ n, P5175566027509600773.a n = A016318 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5175566027509600773.correct : P5175566027509600773.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016318] [A016318.P5175566027509600773.a, A016318.P5603485510193658821.a] [A016187, A016187.P14001934905028497990.a]

end A016318

/-! ## A016318.P5691602062095710148

`A139746(n+1)/3+2*a(n-1)` with `a(0)=1`
-/

namespace A016318.P5691602062095710148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A139746 (n + 1) : ℚ) / 3 + 2 * a (n - 1)

end

end A016318.P5691602062095710148

namespace A016318

/-- `A139746(n+1)/3+2*a(n-1)` -/
def P5691602062095710148.Spec : Prop :=
  ∀ n, P5691602062095710148.a n = (A016318 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5691602062095710148.correct : P5691602062095710148.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016318] [A016318.P5691602062095710148.a, A016318.P5603485510193658821.a] [A139746, A139746.P13811330842243583538.a]

end A016318

/-! ## A016318.P13794874119235018596

`2*A016301(n)-A016297(n)`
-/

namespace A016318.P13794874119235018596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016301 n - A016297 n

end

end A016318.P13794874119235018596

namespace A016318

/-- `2*A016301(n)-A016297(n)` -/
def P13794874119235018596.Spec : Prop :=
  ∀ n, P13794874119235018596.a n = A016318 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13794874119235018596.correct : P13794874119235018596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016318, Nat.add_sub_cancel, A016318.P13794874119235018596.a, A016318.P5603485510193658821.a, A016297, A016297.P4364611020213193519.a, A016301, A016301.P8959792118844571756.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 126, -176] [1, -15, 66, -80] [1, -36, 507, -3532, 12636, -21696, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 87, -110] [1, -18, 96, -128] [1, -36, 507, -3532, 12636, -21696, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 66, -80] [1, -21, 126, -176] [1, -36, 507, -3532, 12636, -21696, 14080] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016318

/-!
# A016319: Inverse of 2310th cyclotomic polynomial.

The programs for A016319, there is no canonical definition to state claims against.
-/

/-! ## A016319.P8910638876733581129

`(-1)^n*A007273(n)`
-/

namespace A016319.P8910638876733581129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A007273 n

end

end A016319.P8910638876733581129

/-! ## A016319.P13672920816481871116

`A007273(n)*A033999(n)`
-/

namespace A016319.P13672920816481871116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007273 n * A033999 n

end

end A016319.P13672920816481871116

/-! ## A016319.P535501148460666260

`A007273(n)/A033999(n+2)`
-/

namespace A016319.P535501148460666260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007273 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016319.P535501148460666260

/-! ## A016319.P15400581917850041765

`A117208(n)-A370813(A158497(n))`
-/

namespace A016319.P15400581917850041765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117208 n - A370813 (A158497 n).toNat

end

end A016319.P15400581917850041765

/-!
# A016320: Expansion of 1/((1-2x)(1-8x)(1-12x)).

The programs for A016320, the canonical program `A016320.P3697052398729804665` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016320 has offset 0).

The definition of A016320 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+136x^2-192x^3))` (program `A016320.P3697052398729804665`, by `A016320.P3697052398729804665.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016320.P3697052398729804665

`ogf(1/(1-22x+136x^2-192x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016320

/-- `ogf(1/(1-22x+136x^2-192x^3))` -/
def P3697052398729804665.Spec : Prop :=
  ∀ n, P3697052398729804665.a n = A016320 n

theorem P3697052398729804665.correct : P3697052398729804665.Spec := by
  intro n
  simp only [A016320]

end A016320

/-! ## A016320.P5836183414996721580

`(54*12^n+2^n-40*8^n)/15`
-/

namespace A016320.P5836183414996721580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((54 * 12 ^ n + 2 ^ n : ℤ) - (40 * 8 ^ n : ℤ) : ℚ) / 15

end

end A016320.P5836183414996721580

namespace A016320

/-- `(54*12^n+2^n-40*8^n)/15` -/
def P5836183414996721580.Spec : Prop :=
  ∀ n, P5836183414996721580.a n = (A016320 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5836183414996721580.correct : P5836183414996721580.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016320, Nat.add_sub_cancel, A016320.P5836183414996721580.a, A016320.P3697052398729804665.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016320

/-! ## A016320.P9527235505539617245

`20*a(n-1)-96*a(n-2)+2^n` with `a(0)=1, a(1)=22`
-/

namespace A016320.P9527235505539617245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  20 * a (n - 1) - 96 * a (n - 2) + (2 ^ n : ℤ)

end

end A016320.P9527235505539617245

namespace A016320

/-- `20*a(n-1)-96*a(n-2)+2^n` -/
def P9527235505539617245.Spec : Prop :=
  ∀ n, P9527235505539617245.a n = A016320 n

/-- Found by the tactic `generating_function`. -/
theorem P9527235505539617245.correct : P9527235505539617245.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016320, Nat.add_sub_cancel, A016320.P9527235505539617245.a, A016320.P3697052398729804665.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016320

/-! ## A016320.P12009137887107558229

`2^n*∑[4^n+6*a(n-1)]` with `a(0)=1`
-/

namespace A016320.P12009137887107558229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  4 ^ n + 6 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016320.P12009137887107558229

namespace A016320

/-- `2^n*∑[4^n+6*a(n-1)]` -/
def P12009137887107558229.Spec : Prop :=
  ∀ n, (P12009137887107558229.a n : ℤ) = A016320 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12009137887107558229.correct : P12009137887107558229.Spec := by
  sequence_tactic Tactics.keepers_merged [A016320] [A016320.P12009137887107558229.f1, A016320.P12009137887107558229.a, A016320.P3697052398729804665.a] []

end A016320

/-! ## A016320.P16464853043661814920

`2^n*A016222(n)`
-/

namespace A016320.P16464853043661814920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016222 n

end

end A016320.P16464853043661814920

namespace A016320

/-- `2^n*A016222(n)` -/
def P16464853043661814920.Spec : Prop :=
  ∀ n, P16464853043661814920.a n = A016320 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16464853043661814920.correct : P16464853043661814920.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016320] [A016320.P16464853043661814920.a, A016320.P3697052398729804665.a] [A016222, A016222.P9048036607457873513.a]

end A016320

/-! ## A016320.P7026297360880416064

`2^n*∑[A016149(n)]`
-/

namespace A016320.P7026297360880416064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016320.P7026297360880416064

namespace A016320

/-- `2^n*∑[A016149(n)]` -/
def P7026297360880416064.Spec : Prop :=
  ∀ n, P7026297360880416064.a n = A016320 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7026297360880416064.correct : P7026297360880416064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016320] [A016320.P7026297360880416064.f1, A016320.P7026297360880416064.a, A016320.P3697052398729804665.a] [A016149, A016149.P6860525270807941389.a]

end A016320

/-! ## A016320.P12413154852096736017

`a(n-1)+A016188(n)+a(n-1)` with `a(0)=1`
-/

namespace A016320.P12413154852096736017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A016188 n + a (n - 1))

end

end A016320.P12413154852096736017

namespace A016320

/-- `a(n-1)+A016188(n)+a(n-1)` -/
def P12413154852096736017.Spec : Prop :=
  ∀ n, P12413154852096736017.a n = A016320 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12413154852096736017.correct : P12413154852096736017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016320] [A016320.P12413154852096736017.a, A016320.P3697052398729804665.a] [A016188, A016188.P7165968794941986801.a]

end A016320

/-! ## A016320.P8415734085563599235

`∑[A016149(n)]*A000079(n)`
-/

namespace A016320.P8415734085563599235
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016149 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016320.P8415734085563599235

namespace A016320

/-- `∑[A016149(n)]*A000079(n)` -/
def P8415734085563599235.Spec : Prop :=
  ∀ n, P8415734085563599235.a n = A016320 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8415734085563599235.correct : P8415734085563599235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016320] [A016320.P8415734085563599235.f1, A016320.P8415734085563599235.a, A016320.P3697052398729804665.a] [A000079, A000079.P10855139691139572931.a, A016149, A016149.P6860525270807941389.a]

end A016320

/-! ## A016320.P11409254781028967715

`lcm(∑[A016149(n)], A122803(n))`
-/

namespace A016320.P11409254781028967715
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016149 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A122803 n)

end

end A016320.P11409254781028967715

namespace A016320

/-- `lcm(∑[A016149(n)], A122803(n))` -/
def P11409254781028967715.Spec : Prop :=
  ∀ n, (P11409254781028967715.a n : ℤ) = A016320 n

end A016320

/-! ## A016320.P8511551305050247816

`A016222(n)*A017912(2*n)`
-/

namespace A016320.P8511551305050247816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016222 n * A017912 (2 * n)

end

end A016320.P8511551305050247816

namespace A016320

/-- `A016222(n)*A017912(2*n)` -/
def P8511551305050247816.Spec : Prop :=
  ∀ n, P8511551305050247816.a n = A016320 n

end A016320

/-!
# A016321: Expansion of 1/((1-2x)*(1-9x)*(1-10x)).

The programs for A016321, the canonical program `A016321.P9144890870131321632` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016321 has offset 0).

The definition of A016321 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+128x^2-180x^3))` (program `A016321.P9144890870131321632`, by `A016321.P9144890870131321632.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016321.P9144890870131321632

`ogf(1/(1-21x+128x^2-180x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016321

/-- `ogf(1/(1-21x+128x^2-180x^3))` -/
def P9144890870131321632.Spec : Prop :=
  ∀ n, P9144890870131321632.a n = A016321 n

theorem P9144890870131321632.correct : P9144890870131321632.Spec := by
  intro n
  simp only [A016321]

end A016321

/-! ## A016321.P17024988515808372344

`19*a(n-1)-90*a(n-2)+2^n` with `a(0)=1, a(1)=21`
-/

namespace A016321.P17024988515808372344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2) + (2 ^ n : ℤ)

end

end A016321.P17024988515808372344

namespace A016321

/-- `19*a(n-1)-90*a(n-2)+2^n` -/
def P17024988515808372344.Spec : Prop :=
  ∀ n, P17024988515808372344.a n = A016321 n

/-- Found by the tactic `generating_function`. -/
theorem P17024988515808372344.correct : P17024988515808372344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016321, Nat.add_sub_cancel, A016321.P17024988515808372344.a, A016321.P9144890870131321632.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016321

/-! ## A016321.P18331442580705757049

`2^(n-1)/7-9^(n+2)/7+25*10^n/2`
-/

namespace A016321.P18331442580705757049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) / 7 - (9 ^ (n + 2) : ℚ) / 7 + (25 * 10 ^ n : ℚ) / 2

end

end A016321.P18331442580705757049

namespace A016321

/-- `2^(n-1)/7-9^(n+2)/7+25*10^n/2` -/
def P18331442580705757049.Spec : Prop :=
  ∀ n, P18331442580705757049.a n = (A016321 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18331442580705757049.correct : P18331442580705757049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016321, Nat.add_sub_cancel, A016321.P18331442580705757049.a, A016321.P9144890870131321632.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016321

/-! ## A016321.P3676331618659671782

`Δ[A016205(n)-A016204(n)]`
-/

namespace A016321.P3676331618659671782
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016205 n - A016204 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016321.P3676331618659671782

namespace A016321

/-- `Δ[A016205(n)-A016204(n)]` -/
def P3676331618659671782.Spec : Prop :=
  ∀ n, P3676331618659671782.a n = A016321 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3676331618659671782.correct : P3676331618659671782.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016321, Nat.add_sub_cancel, A016321.P3676331618659671782.f1, A016321.P3676331618659671782.a, A016321.P9144890870131321632.a, A016204, A016204.P13434533595164248605.a, A016205, A016205.P10468132449793103415.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 128, -180] [1, -12, 29, -18] [1, -33, 409, -2343, 6250, -7524, 3240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -13, 32, -20] [1, -20, 117, -162] [1, -33, 409, -2343, 6250, -7524, 3240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 29, -18] [1, -21, 128, -180] [1, -33, 409, -2343, 6250, -7524, 3240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -13, 32, -20] [1, -20, 117, -162] [1, -33, 409, -2343, 6250, -7524, 3240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -12, 29, -18] [1, -21, 128, -180] [1, -33, 409, -2343, 6250, -7524, 3240] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016321

/-!
# A016322: Expansion of 1/((1-2x)*(1-9x)*(1-11x)).

The programs for A016322, the canonical program `A016322.P2833447724312579266` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016322 has offset 0).

The definition of A016322 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+139x^2-198x^3))` (program `A016322.P2833447724312579266`, by `A016322.P2833447724312579266.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016322.P2833447724312579266

`ogf(1/(1-22x+139x^2-198x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016322

/-- `ogf(1/(1-22x+139x^2-198x^3))` -/
def P2833447724312579266.Spec : Prop :=
  ∀ n, P2833447724312579266.a n = A016322 n

theorem P2833447724312579266.correct : P2833447724312579266.Spec := by
  intro n
  simp only [A016322]

end A016322

/-! ## A016322.P1812849068763967234

`20*a(n-1)-99*a(n-2)+2^n` with `a(0)=1, a(1)=22`
-/

namespace A016322.P1812849068763967234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  20 * a (n - 1) - 99 * a (n - 2) + (2 ^ n : ℤ)

end

end A016322.P1812849068763967234

namespace A016322

/-- `20*a(n-1)-99*a(n-2)+2^n` -/
def P1812849068763967234.Spec : Prop :=
  ∀ n, P1812849068763967234.a n = A016322 n

/-- Found by the tactic `generating_function`. -/
theorem P1812849068763967234.correct : P1812849068763967234.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016322, Nat.add_sub_cancel, A016322.P1812849068763967234.a, A016322.P2833447724312579266.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016322

/-! ## A016322.P16345172413003583215

`(7*11^(n+2)+2^(n+3)-9^(n+3))/126`
-/

namespace A016322.P16345172413003583215
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 * 11 ^ (n + 2) + 2 ^ (n + 3) : ℤ) - (9 ^ (n + 3) : ℤ) : ℚ) / 126

end

end A016322.P16345172413003583215

namespace A016322

/-- `(7*11^(n+2)+2^(n+3)-9^(n+3))/126` -/
def P16345172413003583215.Spec : Prop :=
  ∀ n, P16345172413003583215.a n = (A016322 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16345172413003583215.correct : P16345172413003583215.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016322, Nat.add_sub_cancel, A016322.P16345172413003583215.a, A016322.P2833447724312579266.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016322

/-! ## A016322.P6066437435947832509

`A016190(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016322.P6066437435947832509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016190 n + 2 * a (n - 1)

end

end A016322.P6066437435947832509

namespace A016322

/-- `A016190(n)+2*a(n-1)` -/
def P6066437435947832509.Spec : Prop :=
  ∀ n, P6066437435947832509.a n = A016322 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6066437435947832509.correct : P6066437435947832509.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016322] [A016322.P6066437435947832509.a, A016322.P2833447724312579266.a] [A016190, A016190.P9198965646890380271.a]

end A016322

/-! ## A016322.P10908625058021823069

`A016133(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A016322.P10908625058021823069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016133 n + 11 * a (n - 1)

end

end A016322.P10908625058021823069

namespace A016322

/-- `A016133(n)+11*a(n-1)` -/
def P10908625058021823069.Spec : Prop :=
  ∀ n, P10908625058021823069.a n = A016322 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10908625058021823069.correct : P10908625058021823069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016322] [A016322.P10908625058021823069.a, A016322.P2833447724312579266.a] [A016133, A016133.P5590822613162043042.a]

end A016322

/-! ## A016322.P17324165770027134445

`A161999(2*n+3)+2*a(n-1)` with `a(0)=1`
-/

namespace A016322.P17324165770027134445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A161999 (2 * n + 3) + 2 * a (n - 1)

end

end A016322.P17324165770027134445

namespace A016322

/-- `A161999(2*n+3)+2*a(n-1)` -/
def P17324165770027134445.Spec : Prop :=
  ∀ n, P17324165770027134445.a n = A016322 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17324165770027134445.correct : P17324165770027134445.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016322] [A016322.P17324165770027134445.a, A016322.P2833447724312579266.a] [A161999, A161999.P832693226404572067.a]

end A016322

/-! ## A016322.P15153394240389470000

`2*A016314(n)-A016312(n)`
-/

namespace A016322.P15153394240389470000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016314 n - A016312 n

end

end A016322.P15153394240389470000

namespace A016322

/-- `2*A016314(n)-A016312(n)` -/
def P15153394240389470000.Spec : Prop :=
  ∀ n, P15153394240389470000.a n = A016322 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15153394240389470000.correct : P15153394240389470000.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016322, Nat.add_sub_cancel, A016322.P15153394240389470000.a, A016322.P2833447724312579266.a, A016312, A016312.P11406788407636616888.a, A016314, A016314.P17577069745223508229.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 139, -198] [1, -18, 95, -126] [1, -40, 630, -4916, 19541, -36324, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 113, -154] [1, -20, 117, -162] [1, -40, 630, -4916, 19541, -36324, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -18, 95, -126] [1, -22, 139, -198] [1, -40, 630, -4916, 19541, -36324, 24948] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016322

/-!
# A016323: Inverse of 2314th cyclotomic polynomial.

The programs for A016323, there is no canonical definition to state claims against.
-/

/-! ## A016323.P6689226839663967233

`A015166(n)*A033999(n)`
-/

namespace A016323.P6689226839663967233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015166 n * A033999 n

end

end A016323.P6689226839663967233

/-! ## A016323.P14304423921722242922

`A015166(gcd(n, A008574(n)))/A033999(n)`
-/

namespace A016323.P14304423921722242922
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015166 (Int.gcd (n : ℤ) (A008574 n)) : ℚ) / (A033999 n : ℚ)

end

end A016323.P14304423921722242922

/-! ## A016323.P11058699287353711533

`(A282289(n+3)-1)*a(n-1)` with `a(0)=1`
-/

namespace A016323.P11058699287353711533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A282289 (n + 3) - 1) * a (n - 1)

end

end A016323.P11058699287353711533

/-! ## A016323.P15342442910674977350

`-(A014194(A111894(n+1)²)*a(n-1))` with `a(0)=1`
-/

namespace A016323.P15342442910674977350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  -(A014194 (A111894 (n + 1) ^ 2).toNat * a (n - 1))

end

end A016323.P15342442910674977350

/-! ## A016323.P7997937033623692227

`(A318434(A024559(n+1)+1)+char[35]-2)*a(n-1)` with `a(0)=1`
-/

namespace A016323.P7997937033623692227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  35

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A318434 (A024559 (n + 1) + 1).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - 2) * a (n - 1)

end

end A016323.P7997937033623692227

/-! ## A016323.P18226433677591566525

`(floor((A225486(n+1)+1)/7)-1)^n`
-/

namespace A016323.P18226433677591566525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(A225486 (n + 1) + 1 : ℚ) / 7⌋ - 1) ^ n

end

end A016323.P18226433677591566525

/-! ## A016323.P3667410559635130877

`(floor(A333382(n)/2)-1)*a(n-1)` with `a(0)=1`
-/

namespace A016323.P3667410559635130877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (⌊(A333382 n : ℚ) / 2⌋ - 1) * a (n - 1)

end

end A016323.P3667410559635130877

/-! ## A016323.P508639944933964543

`(∑[A162781(n+1)]-1)*a(n-1)` with `a(0)=1`
-/

namespace A016323.P508639944933964543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162781 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j - 1) * a (n - 1)

end

end A016323.P508639944933964543

/-! ## A016323.P14489706518408804154

`(Δ[A162781(C(2, n)+n)]-1)*a(n-1)` with `a(0)=1`
-/

namespace A016323.P14489706518408804154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162781 (Nat.choose 2 n + n)

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (f1 (n + 1) - f1 n - 1) * a (n - 1)

end

end A016323.P14489706518408804154

/-! ## A016323.P2066121384656453446

`A014763(n)*A165560(A025510(n+1))`
-/

namespace A016323.P2066121384656453446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014763 n * A165560 (A025510 (n + 1)).toNat

end

end A016323.P2066121384656453446

/-!
# A016324: Expansion of 1/((1-2x)*(1-9x)*(1-12x)).

The programs for A016324, the canonical program `A016324.P13160395799458971181` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016324 has offset 0).

The definition of A016324 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+150x^2-216x^3))` (program `A016324.P13160395799458971181`, by `A016324.P13160395799458971181.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016324.P13160395799458971181

`ogf(1/(1-23x+150x^2-216x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016324

/-- `ogf(1/(1-23x+150x^2-216x^3))` -/
def P13160395799458971181.Spec : Prop :=
  ∀ n, P13160395799458971181.a n = A016324 n

theorem P13160395799458971181.correct : P13160395799458971181.Spec := by
  intro n
  simp only [A016324]

end A016324

/-! ## A016324.P14811141586302601570

`21*a(n-1)-108*a(n-2)+2^n` with `a(0)=1, a(1)=23`
-/

namespace A016324.P14811141586302601570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  21 * a (n - 1) - 108 * a (n - 2) + (2 ^ n : ℤ)

end

end A016324.P14811141586302601570

namespace A016324

/-- `21*a(n-1)-108*a(n-2)+2^n` -/
def P14811141586302601570.Spec : Prop :=
  ∀ n, P14811141586302601570.a n = A016324 n

/-- Found by the tactic `generating_function`. -/
theorem P14811141586302601570.correct : P14811141586302601570.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016324, Nat.add_sub_cancel, A016324.P14811141586302601570.a, A016324.P13160395799458971181.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016324

/-! ## A016324.P17907164625983670705

`(168*12^n+2^(n+1)-5*3^(2*n+3))/35`
-/

namespace A016324.P17907164625983670705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((168 * 12 ^ n + 2 ^ (n + 1) : ℤ) - (5 * 3 ^ (2 * n + 3) : ℤ) : ℚ) / 35

end

end A016324.P17907164625983670705

namespace A016324

/-- `(168*12^n+2^(n+1)-5*3^(2*n+3))/35` -/
def P17907164625983670705.Spec : Prop :=
  ∀ n, P17907164625983670705.a n = (A016324 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17907164625983670705.correct : P17907164625983670705.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016324, Nat.add_sub_cancel, A016324.P17907164625983670705.a, A016324.P13160395799458971181.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016324

/-! ## A016324.P14836852271387751841

`A016191(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016324.P14836852271387751841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016191 n + 2 * a (n - 1)

end

end A016324.P14836852271387751841

namespace A016324

/-- `A016191(n)+2*a(n-1)` -/
def P14836852271387751841.Spec : Prop :=
  ∀ n, P14836852271387751841.a n = A016324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14836852271387751841.correct : P14836852271387751841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016324] [A016324.P14836852271387751841.a, A016324.P13160395799458971181.a] [A016191, A016191.P257375239609437461.a]

end A016324

/-! ## A016324.P16875076858851536184

`A016136(n)+9*a(n-1)` with `a(0)=1`
-/

namespace A016324.P16875076858851536184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016136 n + 9 * a (n - 1)

end

end A016324.P16875076858851536184

namespace A016324

/-- `A016136(n)+9*a(n-1)` -/
def P16875076858851536184.Spec : Prop :=
  ∀ n, P16875076858851536184.a n = A016324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16875076858851536184.correct : P16875076858851536184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016324] [A016324.P16875076858851536184.a, A016324.P13160395799458971181.a] [A016136, A016136.P1139936891097867026.a]

end A016324

/-! ## A016324.P6778433177006277284

`2*A016309(n)-A016306(n)`
-/

namespace A016324.P6778433177006277284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016309 n - A016306 n

end

end A016324.P6778433177006277284

namespace A016324

/-- `2*A016309(n)-A016306(n)` -/
def P6778433177006277284.Spec : Prop :=
  ∀ n, P6778433177006277284.a n = A016324 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6778433177006277284.correct : P6778433177006277284.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016324, Nat.add_sub_cancel, A016324.P6778433177006277284.a, A016324.P13160395799458971181.a, A016306, A016306.P14595320327137861710.a, A016309, A016309.P2741069688019761080.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 150, -216] [1, -17, 84, -108] [1, -40, 625, -4806, 18756, -34344, 23328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 108, -144] [1, -20, 117, -162] [1, -40, 625, -4806, 18756, -34344, 23328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -17, 84, -108] [1, -23, 150, -216] [1, -40, 625, -4806, 18756, -34344, 23328] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016324

/-! ## A016324.P3797294987311843849

`∑[A255463(n)]*A000244(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016324.P3797294987311843849
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000244 n + 2 * a (n - 1)

end

end A016324.P3797294987311843849

namespace A016324

/-- `∑[A255463(n)]*A000244(n)+2*a(n-1)` -/
def P3797294987311843849.Spec : Prop :=
  ∀ n, P3797294987311843849.a n = A016324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3797294987311843849.correct : P3797294987311843849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016324] [A016324.P3797294987311843849.f1, A016324.P3797294987311843849.a, A016324.P13160395799458971181.a] [A000244, A000244.P17162167222172810417.a, A255463, A255463.P6563478060669698748.a]

end A016324

/-! ## A016324.P5468940532764474604

`A000244(n)*A005061(n+1)+2*a(n-1)` with `a(0)=1`
-/

namespace A016324.P5468940532764474604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000244 n * A005061 (n + 1) + 2 * a (n - 1)

end

end A016324.P5468940532764474604

namespace A016324

/-- `A000244(n)*A005061(n+1)+2*a(n-1)` -/
def P5468940532764474604.Spec : Prop :=
  ∀ n, P5468940532764474604.a n = A016324 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5468940532764474604.correct : P5468940532764474604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016324] [A016324.P5468940532764474604.a, A016324.P13160395799458971181.a] [A000244, A000244.P17162167222172810417.a, A005061, A005061.P16496871994776631977.a]

end A016324

/-!
# A016325: Expansion of 1/((1 - 2*x)*(1 - 10*x)*(1 - 11*x)).

The programs for A016325, the canonical program `A016325.P9167250881476659031` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016325 has offset 0).

The definition of A016325 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-23x+152x^2-220x^3))` (program `A016325.P9167250881476659031`, by `A016325.P9167250881476659031.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016325.P9167250881476659031

`ogf(1/(1-23x+152x^2-220x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016325

/-- `ogf(1/(1-23x+152x^2-220x^3))` -/
def P9167250881476659031.Spec : Prop :=
  ∀ n, P9167250881476659031.a n = A016325 n

theorem P9167250881476659031.correct : P9167250881476659031.Spec := by
  intro n
  simp only [A016325]

end A016325

/-! ## A016325.P115230180080305060

`21*a(n-1)-110*a(n-2)+2^n` with `a(0)=1, a(1)=23`
-/

namespace A016325.P115230180080305060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 23] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2) + (2 ^ n : ℤ)

end

end A016325.P115230180080305060

namespace A016325

/-- `21*a(n-1)-110*a(n-2)+2^n` -/
def P115230180080305060.Spec : Prop :=
  ∀ n, P115230180080305060.a n = A016325 n

/-- Found by the tactic `generating_function`. -/
theorem P115230180080305060.correct : P115230180080305060.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P115230180080305060.a, A016325.P9167250881476659031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016325

/-! ## A016325.P13688531660702053977

`A016135(n+1)-A016134(n+1)`
-/

namespace A016325.P13688531660702053977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016135 (n + 1) - A016134 (n + 1)

end

end A016325.P13688531660702053977

namespace A016325

/-- `A016135(n+1)-A016134(n+1)` -/
def P13688531660702053977.Spec : Prop :=
  ∀ n, P13688531660702053977.a n = A016325 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13688531660702053977.correct : P13688531660702053977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P13688531660702053977.a, A016325.P9167250881476659031.a, A016134, A016134.P6392671410781912586.a, A016135, A016135.P11266976335477864340.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -23, 152, -220] [1] [1, -23, 152, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 22] [1, -10] [1, -23, 152, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 20] [1, -11] [1, -23, 152, -220] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016325

/-! ## A016325.P6694362985968475479

`(2*11^(n+2)+2^n-225*10^n)/18`
-/

namespace A016325.P6694362985968475479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * 11 ^ (n + 2) + 2 ^ n : ℤ) - (225 * 10 ^ n : ℤ) : ℚ) / 18

end

end A016325.P6694362985968475479

namespace A016325

/-- `(2*11^(n+2)+2^n-225*10^n)/18` -/
def P6694362985968475479.Spec : Prop :=
  ∀ n, P6694362985968475479.a n = (A016325 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6694362985968475479.correct : P6694362985968475479.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P6694362985968475479.a, A016325.P9167250881476659031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016325

/-! ## A016325.P9476212723109669742

`A016134(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A016325.P9476212723109669742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016134 n + 11 * a (n - 1)

end

end A016325.P9476212723109669742

namespace A016325

/-- `A016134(n)+11*a(n-1)` -/
def P9476212723109669742.Spec : Prop :=
  ∀ n, P9476212723109669742.a n = A016325 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9476212723109669742.correct : P9476212723109669742.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016325] [A016325.P9476212723109669742.a, A016325.P9167250881476659031.a] [A016134, A016134.P6392671410781912586.a]

end A016325

/-! ## A016325.P9573568143234039413

`Δ[A016206(n)-A016205(n)]`
-/

namespace A016325.P9573568143234039413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016206 n - A016205 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016325.P9573568143234039413

namespace A016325

/-- `Δ[A016206(n)-A016205(n)]` -/
def P9573568143234039413.Spec : Prop :=
  ∀ n, P9573568143234039413.a n = A016325 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9573568143234039413.correct : P9573568143234039413.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P9573568143234039413.f1, A016325.P9573568143234039413.a, A016325.P9167250881476659031.a, A016205, A016205.P10468132449793103415.a, A016206, A016206.P1387093161979373157.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 152, -220] [1, -13, 32, -20] [1, -36, 483, -2952, 8184, -10080, 4400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -14, 35, -22] [1, -22, 140, -200] [1, -36, 483, -2952, 8184, -10080, 4400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -13, 32, -20] [1, -23, 152, -220] [1, -36, 483, -2952, 8184, -10080, 4400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -14, 35, -22] [1, -22, 140, -200] [1, -36, 483, -2952, 8184, -10080, 4400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -13, 32, -20] [1, -23, 152, -220] [1, -36, 483, -2952, 8184, -10080, 4400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016325

/-! ## A016325.P7092748009201444630

`2*A016322(n)-A016321(n)`
-/

namespace A016325.P7092748009201444630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016322 n - A016321 n

end

end A016325.P7092748009201444630

namespace A016325

/-- `2*A016322(n)-A016321(n)` -/
def P7092748009201444630.Spec : Prop :=
  ∀ n, P7092748009201444630.a n = A016325 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7092748009201444630.correct : P7092748009201444630.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P7092748009201444630.a, A016325.P9167250881476659031.a, A016321, A016321.P9144890870131321632.a, A016322, A016322.P2833447724312579266.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 152, -220] [1, -21, 128, -180] [1, -44, 763, -6536, 28216, -55520, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 139, -198] [1, -22, 140, -200] [1, -44, 763, -6536, 28216, -55520, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -21, 128, -180] [1, -23, 152, -220] [1, -44, 763, -6536, 28216, -55520, 39600] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016325

/-! ## A016325.P8369414894843220294

`2*A019742(n)-A025983(n)`
-/

namespace A016325.P8369414894843220294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A019742 n - A025983 n

end

end A016325.P8369414894843220294

namespace A016325

/-- `2*A019742(n)-A025983(n)` -/
def P8369414894843220294.Spec : Prop :=
  ∀ n, P8369414894843220294.a n = A016325 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8369414894843220294.correct : P8369414894843220294.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P8369414894843220294.a, A016325.P9167250881476659031.a, A019742, A019742.P1241657517535043256.a, A025983, A025983.P4711115169884614110.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 152, -220] [1, -25, 194, -440] [1, -48, 921, -8922, 45108, -109560, 96800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -27, 244, -828, 880] [1, -21, 110] [1, -48, 921, -8922, 45108, -109560, 96800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -25, 194, -440] [1, -23, 152, -220] [1, -48, 921, -8922, 45108, -109560, 96800] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016325

/-! ## A016325.P13019962705530703608

`A016279(n)+A018206(n)-A016280(n)`
-/

namespace A016325.P13019962705530703608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016279 n + (A018206 n - A016280 n)

end

end A016325.P13019962705530703608

namespace A016325

/-- `A016279(n)+A018206(n)-A016280(n)` -/
def P13019962705530703608.Spec : Prop :=
  ∀ n, P13019962705530703608.a n = A016325 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13019962705530703608.correct : P13019962705530703608.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016325, Nat.add_sub_cancel, A016325.P13019962705530703608.a, A016325.P9167250881476659031.a, A016279, A016279.P18218203448534516739.a, A016280, A016280.P5252343045995162919.a, A018206, A018206.P9504858380811336411.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -23, 152, -220] [1, -15, 56, -60] [1, -38, 553, -3848, 13192, -21440, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 173, -330] [1, -14, 44, -40] [1, -38, 553, -3848, 13192, -21440, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -16, 61, -66] [1, -22, 140, -200] [1, -38, 553, -3848, 13192, -21440, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 56, -60] [1, -23, 152, -220] [1, -38, 553, -3848, 13192, -21440, 13200] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016325

/-!
# A016326: Expansion of 1/((1-2x)(1-10x)(1-12x)).

The programs for A016326, the canonical program `A016326.P8213885468996060004` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016326 has offset 0).

The definition of A016326 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-24x+164x^2-240x^3))` (program `A016326.P8213885468996060004`, by `A016326.P8213885468996060004.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016326.P8213885468996060004

`ogf(1/(1-24x+164x^2-240x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016326

/-- `ogf(1/(1-24x+164x^2-240x^3))` -/
def P8213885468996060004.Spec : Prop :=
  ∀ n, P8213885468996060004.a n = A016326 n

theorem P8213885468996060004.correct : P8213885468996060004.Spec := by
  intro n
  simp only [A016326]

end A016326

/-! ## A016326.P5111208314396314844

`22*a(n-1)-120*a(n-2)+2^n` with `a(0)=1, a(1)=24`
-/

namespace A016326.P5111208314396314844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 24] fun n a =>
  22 * a (n - 1) - 120 * a (n - 2) + (2 ^ n : ℤ)

end

end A016326.P5111208314396314844

namespace A016326

/-- `22*a(n-1)-120*a(n-2)+2^n` -/
def P5111208314396314844.Spec : Prop :=
  ∀ n, P5111208314396314844.a n = A016326 n

/-- Found by the tactic `generating_function`. -/
theorem P5111208314396314844.correct : P5111208314396314844.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016326, Nat.add_sub_cancel, A016326.P5111208314396314844.a, A016326.P8213885468996060004.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016326

/-! ## A016326.P8781089989688158846

`(12^(n+2)+2^n-125*10^n)/20`
-/

namespace A016326.P8781089989688158846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 2) + 2 ^ n : ℤ) - (125 * 10 ^ n : ℤ) : ℚ) / 20

end

end A016326.P8781089989688158846

namespace A016326

/-- `(12^(n+2)+2^n-125*10^n)/20` -/
def P8781089989688158846.Spec : Prop :=
  ∀ n, P8781089989688158846.a n = (A016326 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8781089989688158846.correct : P8781089989688158846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016326, Nat.add_sub_cancel, A016326.P8781089989688158846.a, A016326.P8213885468996060004.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016326

/-! ## A016326.P6608345788313331512

`2^n*∑[∑[A257286(n)]]`
-/

namespace A016326.P6608345788313331512
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257286 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016326.P6608345788313331512

namespace A016326

/-- `2^n*∑[∑[A257286(n)]]` -/
def P6608345788313331512.Spec : Prop :=
  ∀ n, P6608345788313331512.a n = A016326 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6608345788313331512.correct : P6608345788313331512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016326] [A016326.P6608345788313331512.f2, A016326.P6608345788313331512.f1, A016326.P6608345788313331512.a, A016326.P8213885468996060004.a] [A257286, A257286.P16793242784399166819.a]

end A016326

/-! ## A016326.P12099244937936750679

`A016196(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016326.P12099244937936750679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016196 n + 2 * a (n - 1)

end

end A016326.P12099244937936750679

namespace A016326

/-- `A016196(n)+2*a(n-1)` -/
def P12099244937936750679.Spec : Prop :=
  ∀ n, P12099244937936750679.a n = A016326 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12099244937936750679.correct : P12099244937936750679.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016326] [A016326.P12099244937936750679.a, A016326.P8213885468996060004.a] [A016196, A016196.P17568209083229454691.a]

end A016326

/-! ## A016326.P11122624642281485971

`A016134(n)+12*a(n-1)` with `a(0)=1`
-/

namespace A016326.P11122624642281485971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A016134 n + 12 * a (n - 1)

end

end A016326.P11122624642281485971

namespace A016326

/-- `A016134(n)+12*a(n-1)` -/
def P11122624642281485971.Spec : Prop :=
  ∀ n, P11122624642281485971.a n = A016326 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11122624642281485971.correct : P11122624642281485971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016326] [A016326.P11122624642281485971.a, A016326.P8213885468996060004.a] [A016134, A016134.P6392671410781912586.a]

end A016326

/-! ## A016326.P8474335689175426229

`2*A016320(n)-A016317(n)`
-/

namespace A016326.P8474335689175426229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016320 n - A016317 n

end

end A016326.P8474335689175426229

namespace A016326

/-- `2*A016320(n)-A016317(n)` -/
def P8474335689175426229.Spec : Prop :=
  ∀ n, P8474335689175426229.a n = A016326 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8474335689175426229.correct : P8474335689175426229.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016326, Nat.add_sub_cancel, A016326.P8474335689175426229.a, A016326.P8213885468996060004.a, A016317, A016317.P7368477840031860448.a, A016320, A016320.P3697052398729804665.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -24, 164, -240] [1, -20, 116, -160] [1, -44, 760, -6464, 27664, -54080, 38400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -22, 136, -192] [1, -22, 140, -200] [1, -44, 760, -6464, 27664, -54080, 38400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -20, 116, -160] [1, -24, 164, -240] [1, -44, 760, -6464, 27664, -54080, 38400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016326

/-! ## A016326.P17139657294583592575

`A016228(n)+A000225(n)*A016228(n)`
-/

namespace A016326.P17139657294583592575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016228 n + A000225 n * A016228 n

end

end A016326.P17139657294583592575

namespace A016326

/-- `A016228(n)+A000225(n)*A016228(n)` -/
def P17139657294583592575.Spec : Prop :=
  ∀ n, P17139657294583592575.a n = A016326 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17139657294583592575.correct : P17139657294583592575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016326] [A016326.P17139657294583592575.a, A016326.P8213885468996060004.a] [A000225, A000225.P6535533121115206393.a, A016228, A016228.P16867048909392698774.a]

end A016326

/-!
# A016327: Inverse of 2318th cyclotomic polynomial.

The programs for A016327, there is no canonical definition to state claims against.
-/

/-! ## A016327.P16740064619931629798

`(-1)^(n+2)*A015168(n)`
-/

namespace A016327.P16740064619931629798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (n + 2) * A015168 n

end

end A016327.P16740064619931629798

/-! ## A016327.P10297196820275890

`(2-A110592(A349463(n)))*A033999(n)`
-/

namespace A016327.P10297196820275890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A110592 (A349463 n).toNat) * A033999 n

end

end A016327.P10297196820275890

/-! ## A016327.P13048859627120067205

`(val(n, A167790(n+1))-1)*a(n-1)` with `a(0)=1`
-/

namespace A016327.P13048859627120067205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.valuation n (A167790 (n + 1)).toNat : ℤ) - 1) * a (n - 1)

end

end A016327.P13048859627120067205

/-! ## A016327.P8112391103884046440

`round(A307060(n)/A030227(n))`
-/

namespace A016327.P8112391103884046440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A307060 n : ℚ) / (A030227 n : ℚ))

end

end A016327.P8112391103884046440

/-! ## A016327.P9897183194613580584

`(round(A304713(n+1)/A335223(n+1))-1)^n`
-/

namespace A016327.P9897183194613580584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway ((A304713 (n + 1) : ℚ) / (A335223 (n + 1) : ℚ)) - 1) ^ n

end

end A016327.P9897183194613580584

/-! ## A016327.P7279700343949520254

`A016236(A246935(n))*A016251(n)`
-/

namespace A016327.P7279700343949520254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016236 (A246935 n).toNat * A016251 n

end

end A016327.P7279700343949520254

/-! ## A016327.P1944351143427562499

`A016155(n)^A122124(n+1)*A016156(n)`
-/

namespace A016327.P1944351143427562499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016155 n : ℚ) ^ (A122124 (n + 1) : ℤ) * (A016156 n : ℚ)

end

end A016327.P1944351143427562499

/-! ## A016327.P4405648366995798967

`(-(∑[A010815(A143207(n+1))]+1))^n`
-/

namespace A016327.P4405648366995798967
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A143207 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-(∑ j ∈ Finset.range (n + 1), f1 j + 1)) ^ n

end

end A016327.P4405648366995798967

/-!
# A016328: 120th cyclotomic polynomial.

The programs for A016328, there is no canonical definition to state claims against.
-/

/-! ## A016328.P17919233149509350871

`A015659(A001965(n))`
-/

namespace A016328.P17919233149509350871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015659 (A001965 n).toNat

end

end A016328.P17919233149509350871

/-!
# A016329: 126th cyclotomic polynomial.

The programs for A016329, there is no canonical definition to state claims against.
-/

/-! ## A016329.P5810875712629128784

`(-1)^n*A015206(n)`
-/

namespace A016329.P5810875712629128784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015206 n

end

end A016329.P5810875712629128784

/-! ## A016329.P12968991052120850570

`A015605(A006369(n))`
-/

namespace A016329.P12968991052120850570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015605 (A006369 n).toNat

end

end A016329.P12968991052120850570

/-! ## A016329.P16094758321701065211

`A015941(A092942(n))`
-/

namespace A016329.P16094758321701065211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015941 (A092942 n).toNat

end

end A016329.P16094758321701065211

/-!
# A016330: 130th cyclotomic polynomial.

The programs for A016330, there is no canonical definition to state claims against.
-/

/-! ## A016330.P15312402295709179278

`A016368(2*n)`
-/

namespace A016330.P15312402295709179278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016368 (2 * n)

end

end A016330.P15312402295709179278

/-! ## A016330.P13119446198691029000

`(-1)^n*A011639(n)`
-/

namespace A016330.P13119446198691029000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011639 n

end

end A016330.P13119446198691029000

/-! ## A016330.P18110308856765847508

`A016361(A024657(n))`
-/

namespace A016330.P18110308856765847508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016361 (A024657 n).toNat

end

end A016330.P18110308856765847508

/-! ## A016330.P1755872252314504587

`A011639(n)*A033999(n)`
-/

namespace A016330.P1755872252314504587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011639 n * A033999 n

end

end A016330.P1755872252314504587

/-!
# A016331: 132nd cyclotomic polynomial.

The programs for A016331, there is no canonical definition to state claims against.
-/

/-! ## A016331.P17860868489181565497

`round(sin(∑[n+1]%(n+2)))`
-/

namespace A016331.P17860868489181565497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 2) : ℕ) : ℝ))

end

end A016331.P17860868489181565497

/-! ## A016331.P8417415583730746871

`round(sin(or(1, n)-lcm(2, n)/2))`
-/

namespace A016331.P8417415583730746871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((Nat.lor 1 n : ℚ) - (Nat.lcm 2 n : ℚ) / 2 : ℝ))

end

end A016331.P8417415583730746871

/-! ## A016331.P737512998905135906

`round(sin(Δ[or(1, n+1)²/8]))`
-/

namespace A016331.P737512998905135906
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 (n + 1) ^ 2 : ℚ) / 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (f1 (n + 1) - f1 n : ℝ))

end

end A016331.P737512998905135906

/-! ## A016331.P13863574403663453854

`round(sin((n/2+1)*char[2*n]))`
-/

namespace A016331.P13863574403663453854
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (((n : ℚ) / 2 + 1) * ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) : ℝ))

end

end A016331.P13863574403663453854

/-! ## A016331.P8902783708726462564

`round(sin(C(n+3, 2)%(n+2)))%2`
-/

namespace A016331.P8902783708726462564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (Real.sin ((Nat.choose (n + 3) 2 % (n + 2) : ℕ) : ℝ))) 2

end

end A016331.P8902783708726462564

/-!
# A016332: 133rd cyclotomic polynomial.

The programs for A016332, there is no canonical definition to state claims against.
-/

/-! ## A016332.P5015351411685388165

`(-1)^n*A016369(n)`
-/

namespace A016332.P5015351411685388165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016369 n

end

end A016332.P5015351411685388165

/-! ## A016332.P6534033414155536915

`A016407(A391163(n))`
-/

namespace A016332.P6534033414155536915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016407 (A391163 n).toNat

end

end A016332.P6534033414155536915

/-! ## A016332.P9195938662487311382

`A016369(n)*A033999(n)`
-/

namespace A016332.P9195938662487311382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016369 n * A033999 n

end

end A016332.P9195938662487311382

/-! ## A016332.P10077467822463215380

`round(A016369(n)/A280193(n))`
-/

namespace A016332.P10077467822463215380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016369 n : ℚ) / (A280193 n : ℚ))

end

end A016332.P10077467822463215380

/-! ## A016332.P17320062945395466056

`A016369(n)*A062157(n+1)`
-/

namespace A016332.P17320062945395466056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016369 n * A062157 (n + 1)

end

end A016332.P17320062945395466056

/-! ## A016332.P17671554865901135501

`A016369(n)*A056594(2*n)`
-/

namespace A016332.P17671554865901135501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016369 n * A056594 (2 * n)

end

end A016332.P17671554865901135501

/-! ## A016332.P11605651157065347493

`A016369(n)*A034947(2*n+1)`
-/

namespace A016332.P11605651157065347493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016369 n * A034947 (2 * n + 1)

end

end A016332.P11605651157065347493

/-! ## A016332.P1008556680627317197

`A062157(A142150(n+1+A016369(n)+n))`
-/

namespace A016332.P1008556680627317197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A142150 ((n + 1 : ℤ) + (A016369 n + (n : ℤ))).toNat).toNat

end

end A016332.P1008556680627317197

/-!
# A016333: 138th cyclotomic polynomial.

The programs for A016333, there is no canonical definition to state claims against.
-/

/-! ## A016333.P9577456908683883438

`round(sin(cos(n)))`
-/

namespace A016333.P9577456908683883438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (Real.cos (n : ℝ)))

end

end A016333.P9577456908683883438

/-! ## A016333.P8503736823776009036

`round(sinh(cos(n)))`
-/

namespace A016333.P8503736823776009036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh (Real.cos (n : ℝ)))

end

end A016333.P8503736823776009036

/-! ## A016333.P4156117229607649493

`round(sin(n-11))`
-/

namespace A016333.P4156117229607649493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((n : ℤ) - 11 : ℝ))

end

end A016333.P4156117229607649493

/-! ## A016333.P7802126547138337304

`round(cos(n%25))`
-/

namespace A016333.P7802126547138337304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos ((n % 25 : ℕ) : ℝ))

end

end A016333.P7802126547138337304

/-! ## A016333.P6675711550435508809

`round(cos(n+44))`
-/

namespace A016333.P6675711550435508809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (n + 44 : ℝ))

end

end A016333.P6675711550435508809

/-!
# A016334: 140th cyclotomic polynomial.

The programs for A016334, there is no canonical definition to state claims against.
-/

/-! ## A016334.P11953447403087650847

`A016371(2*n)`
-/

namespace A016334.P11953447403087650847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016371 (2 * n)

end

end A016334.P11953447403087650847

/-! ## A016334.P1032523828083088

`A016389(floor(5*n/2))`
-/

namespace A016334.P1032523828083088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 ⌊5 * ((n : ℚ) / 2)⌋.toNat

end

end A016334.P1032523828083088

/-! ## A016334.P7306034175547062652

`A016386(A024658(n))`
-/

namespace A016334.P7306034175547062652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016386 (A024658 n).toNat

end

end A016334.P7306034175547062652

/-!
# A016335: 143rd cyclotomic polynomial.

The programs for A016335, there is no canonical definition to state claims against.
-/

/-! ## A016335.P8691736659027251896

`(-1)^n*A016373(n)`
-/

namespace A016335.P8691736659027251896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016373 n

end

end A016335.P8691736659027251896

/-! ## A016335.P11449500921091308171

`A016373(char[2]+n)/(-1)^n`
-/

namespace A016335.P11449500921091308171
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016373 ((if ∃ j, f1 j = n then 1 else 0) + n) : ℚ) / ((-1) ^ n : ℚ)

end

end A016335.P11449500921091308171

/-! ## A016335.P1058854874976468750

`A016373(n)*A033999(n)`
-/

namespace A016335.P1058854874976468750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016373 n * A033999 n

end

end A016335.P1058854874976468750

/-! ## A016335.P8119280603563404846

`round(A016373(n)/A280193(n))`
-/

namespace A016335.P8119280603563404846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016373 n : ℚ) / (A280193 n : ℚ))

end

end A016335.P8119280603563404846

/-! ## A016335.P10666032422115418275

`round(A016373(n)/A280560(n))`
-/

namespace A016335.P10666032422115418275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016373 n : ℚ) / (A280560 n : ℚ))

end

end A016335.P10666032422115418275

/-! ## A016335.P2266149913112408351

`A016373(n)*A056594(2*n)`
-/

namespace A016335.P2266149913112408351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016373 n * A056594 (2 * n)

end

end A016335.P2266149913112408351

/-!
# A016336: 145th cyclotomic polynomial.

The programs for A016336, there is no canonical definition to state claims against.
-/

/-! ## A016336.P14533062178598817624

`(-1)^n*A016375(n)`
-/

namespace A016336.P14533062178598817624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016375 n

end

end A016336.P14533062178598817624

/-! ## A016336.P10367128733330404761

`A016374(A047314(1+n))`
-/

namespace A016336.P10367128733330404761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016374 (A047314 (1 + n)).toNat

end

end A016336.P10367128733330404761

/-! ## A016336.P3130855071277898737

`A016375(n)*A033999(n)`
-/

namespace A016336.P3130855071277898737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016375 n * A033999 n

end

end A016336.P3130855071277898737

/-! ## A016336.P2862211923723395643

`round(A016375(n)/A280193(n))`
-/

namespace A016336.P2862211923723395643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016375 n : ℚ) / (A280193 n : ℚ))

end

end A016336.P2862211923723395643

/-! ## A016336.P15146146491609443062

`round(A016375(n)/A280560(n))`
-/

namespace A016336.P15146146491609443062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016375 n : ℚ) / (A280560 n : ℚ))

end

end A016336.P15146146491609443062

/-! ## A016336.P11258363932497125420

`A016375(n)/A033999(n+2)`
-/

namespace A016336.P11258363932497125420
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016375 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016336.P11258363932497125420

/-! ## A016336.P16200843116306775563

`A016375(n)*A056594(2*n)`
-/

namespace A016336.P16200843116306775563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016375 n * A056594 (2 * n)

end

end A016336.P16200843116306775563

/-! ## A016336.P18332643334708508526

`A016375(n)/A009001(2*n)`
-/

namespace A016336.P18332643334708508526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016375 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016336.P18332643334708508526

/-! ## A016336.P5906573945866997400

`A016375(n)/A010892(3*n)`
-/

namespace A016336.P5906573945866997400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016375 n : ℚ) / (A010892 (3 * n) : ℚ)

end

end A016336.P5906573945866997400

/-! ## A016336.P15350127385926998232

`A016375(n)*A034947(2*n+1)`
-/

namespace A016336.P15350127385926998232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016375 n * A034947 (2 * n + 1)

end

end A016336.P15350127385926998232

/-! ## A016336.P1838736088635534262

`A010892(A016789(n)-A016375(n))`
-/

namespace A016336.P1838736088635534262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016375 n).toNat

end

end A016336.P1838736088635534262

/-! ## A016336.P15965767783464284956

`A016375(n)*A097062(Δ[A004526(n)])`
-/

namespace A016336.P15965767783464284956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016375 n * A097062 (f1 (n + 1) - f1 n).toNat

end

end A016336.P15965767783464284956

/-!
# A016337: 150th cyclotomic polynomial.

The programs for A016337, there is no canonical definition to state claims against.
-/

/-! ## A016337.P16894542634618684949

`A014984(3*n+25)`
-/

namespace A016337.P16894542634618684949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014984 (3 * n + 25)

end

end A016337.P16894542634618684949

/-! ## A016337.P10521268972483260304

`(-1)^n*A015284(n)`
-/

namespace A016337.P10521268972483260304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A015284 n

end

end A016337.P10521268972483260304

/-! ## A016337.P4632402028161024109

`A015989(A045774(n))`
-/

namespace A016337.P4632402028161024109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015989 (A045774 n).toNat

end

end A016337.P4632402028161024109

/-!
# A016338: 154th cyclotomic polynomial.

The programs for A016338, there is no canonical definition to state claims against.
-/

/-! ## A016338.P16140237570278223397

`A016378(2*n)`
-/

namespace A016338.P16140237570278223397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016378 (2 * n)

end

end A016338.P16140237570278223397

/-! ## A016338.P9341515370478320181

`(-1)^n*A011642(n)`
-/

namespace A016338.P9341515370478320181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011642 n

end

end A016338.P9341515370478320181

/-! ## A016338.P15075247673814421822

`A011642(n)*A033999(n)`
-/

namespace A016338.P15075247673814421822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011642 n * A033999 n

end

end A016338.P15075247673814421822

/-! ## A016338.P15516336832690525081

`A011642(n)*A056594(2*n)`
-/

namespace A016338.P15516336832690525081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011642 n * A056594 (2 * n)

end

end A016338.P15516336832690525081

/-! ## A016338.P8203131199978444576

`A016363(A004861(n+1))`
-/

namespace A016338.P8203131199978444576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016363 (A004861 (n + 1)).toNat

end

end A016338.P8203131199978444576

/-!
# A016339: 155th cyclotomic polynomial.

The programs for A016339, there is no canonical definition to state claims against.
-/

/-! ## A016339.P9657726762628557099

`(-1)^n*A016379(n)`
-/

namespace A016339.P9657726762628557099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016379 n

end

end A016339.P9657726762628557099

/-! ## A016339.P16880708015889559621

`A016379(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016339.P16880708015889559621
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016379 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016339.P16880708015889559621

/-! ## A016339.P10317556937063941990

`A016377(A047337(1+n))`
-/

namespace A016339.P10317556937063941990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016377 (A047337 (1 + n)).toNat

end

end A016339.P10317556937063941990

/-! ## A016339.P17158182879240197535

`A016379(n)*A033999(n)`
-/

namespace A016339.P17158182879240197535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016379 n * A033999 n

end

end A016339.P17158182879240197535

/-! ## A016339.P11671040533185017510

`round(A016379(n)/A280193(n))`
-/

namespace A016339.P11671040533185017510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016379 n : ℚ) / (A280193 n : ℚ))

end

end A016339.P11671040533185017510

/-! ## A016339.P3454990711249711935

`round(A016379(n)/A280560(n))`
-/

namespace A016339.P3454990711249711935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016379 n : ℚ) / (A280560 n : ℚ))

end

end A016339.P3454990711249711935

/-! ## A016339.P17979192453500677703

`A016379(n)*A056594(2*n)`
-/

namespace A016339.P17979192453500677703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016379 n * A056594 (2 * n)

end

end A016339.P17979192453500677703

/-! ## A016339.P5116543421946394624

`A056594(n+1+n-A016379(n))`
-/

namespace A016339.P5116543421946394624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 ((n + 1 + n : ℤ) - A016379 n).toNat

end

end A016339.P5116543421946394624

/-! ## A016339.P2039556272537506903

`A016379(n)*A091338(A016921(n))`
-/

namespace A016339.P2039556272537506903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016379 n * A091338 (A016921 n).toNat

end

end A016339.P2039556272537506903

/-! ## A016339.P14988120271389025479

`A010892(A008486(n)+A016379(n)-1)`
-/

namespace A016339.P14988120271389025479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A008486 n + (A016379 n - 1)).toNat

end

end A016339.P14988120271389025479

/-!
# A016340: 156th cyclotomic polynomial.

The programs for A016340, there is no canonical definition to state claims against.
-/

/-! ## A016340.P15185598065036843471

`round((a(n-2)-a(n-4))/∑{e}[n+1, #])` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=0`
-/

namespace A016340.P15185598065036843471
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 0] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 2) - a (n - 4) : ℚ) / ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ))

end

end A016340.P15185598065036843471

/-! ## A016340.P15435918400686481339

`round((a(n-2)-a(n-4))/∏{e}[n+1, #])` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=0`
-/

namespace A016340.P15435918400686481339
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 0] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 2) - a (n - 4) : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℚ))

end

end A016340.P15435918400686481339

/-! ## A016340.P6950772955517674431

`A016271(ceil(n/2))%gcd(2, n)`
-/

namespace A016340.P6950772955517674431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016271 ⌈(n : ℚ) / 2⌉.toNat) (Nat.gcd 2 n : ℤ)

end

end A016340.P6950772955517674431

/-! ## A016340.P5253562258029664243

`(n+1)%2*A016271(floor(n/2))`
-/

namespace A016340.P5253562258029664243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 2 : ℕ) : ℤ) * A016271 ⌊(n : ℚ) / 2⌋.toNat

end

end A016340.P5253562258029664243

/-! ## A016340.P4531141388260190807

`(a(n-2)-a(n-4))%A226608(n+1)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=0, a(4)=0`
-/

namespace A016340.P4531141388260190807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 0, 0] fun n a =>
  Int.tmod (a (n - 2) - a (n - 4)) (A226608 (n + 1))

end

end A016340.P4531141388260190807

/-!
# A016341: 161st cyclotomic polynomial.

The programs for A016341, there is no canonical definition to state claims against.
-/

/-! ## A016341.P5268143128326776558

`(-1)^n*A016382(n)`
-/

namespace A016341.P5268143128326776558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016382 n

end

end A016341.P5268143128326776558

/-! ## A016341.P17951110816615209852

`A016382(n-char[1])/(-1)^n`
-/

namespace A016341.P17951110816615209852
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016382 (n - (if ∃ j, f1 j = n then 1 else 0)) : ℚ) / ((-1) ^ n : ℚ)

end

end A016341.P17951110816615209852

/-! ## A016341.P14393154896691068178

`A016382(n)*A033999(n)`
-/

namespace A016341.P14393154896691068178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016382 n * A033999 n

end

end A016341.P14393154896691068178

/-! ## A016341.P9665354913796514909

`round(A016382(n)/A280193(n))`
-/

namespace A016341.P9665354913796514909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016382 n : ℚ) / (A280193 n : ℚ))

end

end A016341.P9665354913796514909

/-! ## A016341.P11621660956699009067

`round(A016382(n)/A280560(n))`
-/

namespace A016341.P11621660956699009067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016382 n : ℚ) / (A280560 n : ℚ))

end

end A016341.P11621660956699009067

/-! ## A016341.P16528210776724280397

`A016382(n)*A056594(2*n)`
-/

namespace A016341.P16528210776724280397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016382 n * A056594 (2 * n)

end

end A016341.P16528210776724280397

/-! ## A016341.P16757064189183467598

`A016382(n)*A057077(2*n)`
-/

namespace A016341.P16757064189183467598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016382 n * A057077 (2 * n)

end

end A016341.P16757064189183467598

/-! ## A016341.P9925492169085281127

`A016382(n)*A034947(2*n+1)`
-/

namespace A016341.P9925492169085281127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016382 n * A034947 (2 * n + 1)

end

end A016341.P9925492169085281127

/-! ## A016341.P12865603054848715073

`A010892(A016789(n)-A016382(n))`
-/

namespace A016341.P12865603054848715073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016382 n).toNat

end

end A016341.P12865603054848715073

/-!
# A016342: 165th cyclotomic polynomial.

The programs for A016342, there is no canonical definition to state claims against.
-/

/-! ## A016342.P13163962483683700692

`A016424(3*n)`
-/

namespace A016342.P13163962483683700692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016424 (3 * n)

end

end A016342.P13163962483683700692

/-! ## A016342.P13047069295062983656

`(-1)^n*A016385(n)`
-/

namespace A016342.P13047069295062983656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016385 n

end

end A016342.P13047069295062983656

/-! ## A016342.P8287977791501383808

`A016385(n)*A033999(n)`
-/

namespace A016342.P8287977791501383808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016385 n * A033999 n

end

end A016342.P8287977791501383808

/-! ## A016342.P7641418474449221867

`A016385(n)/A033999(n²)`
-/

namespace A016342.P7641418474449221867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016385 n : ℚ) / (A033999 (n ^ 2) : ℚ)

end

end A016342.P7641418474449221867

/-! ## A016342.P4791073958810221060

`floor(A016424(A008486(n))+1/(n+1))`
-/

namespace A016342.P4791073958810221060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A016424 (A008486 n).toNat : ℚ) + 1 / (n + 1 : ℚ)⌋

end

end A016342.P4791073958810221060

/-! ## A016342.P16921251865897831124

`A016424(A008486(n))+A000007(n)`
-/

namespace A016342.P16921251865897831124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016424 (A008486 n).toNat + A000007 n

end

end A016342.P16921251865897831124

/-!
# A016343: 168th cyclotomic polynomial.

The programs for A016343, there is no canonical definition to state claims against.
-/

/-! ## A016343.P16142952961907959360

`A015437(gcd(n, ∑[n]))`
-/

namespace A016343.P16142952961907959360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015437 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A016343.P16142952961907959360

/-! ## A016343.P5778620050303751740

`A016151(A342131(n))`
-/

namespace A016343.P5778620050303751740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016151 (A342131 n).toNat

end

end A016343.P5778620050303751740

/-! ## A016343.P6991290841644268173

`A015605(A116921(n+1))`
-/

namespace A016343.P6991290841644268173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015605 (A116921 (n + 1)).toNat

end

end A016343.P6991290841644268173

/-! ## A016343.P17378534088653022160

`A015941(A174239(n+1))`
-/

namespace A016343.P17378534088653022160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015941 (A174239 (n + 1)).toNat

end

end A016343.P17378534088653022160

/-!
# A016344: 170th cyclotomic polynomial.

The programs for A016344, there is no canonical definition to state claims against.
-/

/-! ## A016344.P7603438192123362209

`A016386(2*n)`
-/

namespace A016344.P7603438192123362209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016386 (2 * n)

end

end A016344.P7603438192123362209

/-! ## A016344.P3050457913748700309

`(-1)^n*A011644(n)`
-/

namespace A016344.P3050457913748700309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011644 n

end

end A016344.P3050457913748700309

/-! ## A016344.P30151052016040275

`A016392(A102492(n+1))`
-/

namespace A016344.P30151052016040275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016392 (A102492 (n + 1)).toNat

end

end A016344.P30151052016040275

/-! ## A016344.P13352098608446626603

`A011644(n)*A033999(n)`
-/

namespace A016344.P13352098608446626603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011644 n * A033999 n

end

end A016344.P13352098608446626603

/-! ## A016344.P10177523316649731386

`A011644(n)*A056594(2*n)`
-/

namespace A016344.P10177523316649731386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011644 n * A056594 (2 * n)

end

end A016344.P10177523316649731386

/-!
# A016345: 174th cyclotomic polynomial.

The programs for A016345, there is no canonical definition to state claims against.
-/

/-! ## A016345.P8422972213061679343

`round(cos(n/cos(3)))`
-/

namespace A016345.P8422972213061679343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos ((n : ℝ) / Real.cos (3 : ℝ)))

end

end A016345.P8422972213061679343

/-! ## A016345.P6293751912014326648

`round(cos(∑[n^cos(11)]))`
-/

namespace A016345.P6293751912014326648
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) ^ (Real.cos (11 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A016345.P6293751912014326648

/-! ## A016345.P15968036323553029380

`round(cos(n*(cos(3)+2)))`
-/

namespace A016345.P15968036323553029380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos ((n : ℝ) * (Real.cos (3 : ℝ) + 2)))

end

end A016345.P15968036323553029380

/-! ## A016345.P12279790773122089716

`ceil(∑[cos((n+1)/cos(3))])`
-/

namespace A016345.P12279790773122089716
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos ((n + 1 : ℝ) / Real.cos (3 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A016345.P12279790773122089716

/-! ## A016345.P3140226616761119273

`round(sin((n+1)/sin(4/3)))`
-/

namespace A016345.P3140226616761119273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((n + 1 : ℝ) / Real.sin ((4 : ℚ) / 3 : ℝ)))

end

end A016345.P3140226616761119273

/-! ## A016345.P9229450242176985027

`floor(∑[cos((n+1)/cos(3))])+1`
-/

namespace A016345.P9229450242176985027
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos ((n + 1 : ℝ) / Real.cos (3 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋ + 1

end

end A016345.P9229450242176985027

/-! ## A016345.P47814244418160144

`ceil(∑[cos((cos(3)+2)*(n+1))])`
-/

namespace A016345.P47814244418160144
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos ((Real.cos (3 : ℝ) + 2) * (n + 1 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A016345.P47814244418160144

/-! ## A016345.P16139753146655676654

`A014067(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A016345.P16139753146655676654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  A014067 n - a (n - 3)

end

end A016345.P16139753146655676654

/-! ## A016345.P13691799969668045534

`A163810(A004922(n+1))`
-/

namespace A016345.P13691799969668045534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163810 (A004922 (n + 1)).toNat

end

end A016345.P13691799969668045534

/-! ## A016345.P16015227686445524554

`A016350(A330396(n+1))`
-/

namespace A016345.P16015227686445524554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016350 (A330396 (n + 1)).toNat

end

end A016345.P16015227686445524554

/-!
# A016346: 175th cyclotomic polynomial.

The programs for A016346, there is no canonical definition to state claims against.
-/

/-! ## A016346.P7160039822119368779

`(-1)^n*A016389(n)`
-/

namespace A016346.P7160039822119368779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016389 n

end

end A016346.P7160039822119368779

/-! ## A016346.P13183906614183997820

`A016389(char[1]+n)/(-1)^n`
-/

namespace A016346.P13183906614183997820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016389 ((if ∃ j, f1 j = n then 1 else 0) + n) : ℚ) / ((-1) ^ n : ℚ)

end

end A016346.P13183906614183997820

/-! ## A016346.P7465837506736402745

`A016389(n)*A033999(n)`
-/

namespace A016346.P7465837506736402745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 n * A033999 n

end

end A016346.P7465837506736402745

/-! ## A016346.P4359599695037770152

`A016389(n)*A081729(n)`
-/

namespace A016346.P4359599695037770152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 n * A081729 n

end

end A016346.P4359599695037770152

/-! ## A016346.P18219403755665168263

`A016389(n)*A099443(n)`
-/

namespace A016346.P18219403755665168263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 n * A099443 n

end

end A016346.P18219403755665168263

/-! ## A016346.P17595613103769337666

`A016389(n)*A135447(n)`
-/

namespace A016346.P17595613103769337666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 n * A135447 n

end

end A016346.P17595613103769337666

/-! ## A016346.P1733959391608698295

`A016389(n)*A056594(2*n)`
-/

namespace A016346.P1733959391608698295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 n * A056594 (2 * n)

end

end A016346.P1733959391608698295

/-! ## A016346.P588391393352453263

`abs(A016389(n))*A016407(3*n)`
-/

namespace A016346.P588391393352453263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A016389 n| * A016407 (3 * n)

end

end A016346.P588391393352453263

/-! ## A016346.P9448839433470044975

`A056594(A016921(n)-A016389(n))`
-/

namespace A016346.P9448839433470044975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A016921 n - A016389 n).toNat

end

end A016346.P9448839433470044975

/-!
# A016347: 180th cyclotomic polynomial.

The programs for A016347, there is no canonical definition to state claims against.
-/

/-! ## A016347.P1372687938124487617

`A015569(round(2*n/3))`
-/

namespace A016347.P1372687938124487617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015569 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A016347.P1372687938124487617

/-! ## A016347.P229701225101652125

`A016049(round(2*n/3))`
-/

namespace A016347.P229701225101652125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016049 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A016347.P229701225101652125

/-! ## A016347.P10330420848937035439

`A015719(gcd(n, floor(n/2)))`
-/

namespace A016347.P10330420848937035439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015719 (Int.gcd (n : ℤ) ⌊(n : ℚ) / 2⌋)

end

end A016347.P10330420848937035439

/-! ## A016347.P12186473264090272235

`A015179(A006370(n))`
-/

namespace A016347.P12186473264090272235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015179 (A006370 n).toNat

end

end A016347.P12186473264090272235

/-!
# A016348: 182nd cyclotomic polynomial.

The programs for A016348, there is no canonical definition to state claims against.
-/

/-! ## A016348.P15531122489163899449

`A016391(2*n)`
-/

namespace A016348.P15531122489163899449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016391 (2 * n)

end

end A016348.P15531122489163899449

/-!
# A016349: 185th cyclotomic polynomial.

The programs for A016349, there is no canonical definition to state claims against.
-/

/-! ## A016349.P3537191313372914286

`(-1)^n*A016392(n)`
-/

namespace A016349.P3537191313372914286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016392 n

end

end A016349.P3537191313372914286

/-! ## A016349.P10062088862033204832

`A016392(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016349.P10062088862033204832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016392 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016349.P10062088862033204832

/-! ## A016349.P9944258613926450980

`A016392(n)*A033999(n)`
-/

namespace A016349.P9944258613926450980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016392 n * A033999 n

end

end A016349.P9944258613926450980

/-! ## A016349.P5297625578030878998

`round(A016392(n)/A131556(n))`
-/

namespace A016349.P5297625578030878998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016392 n : ℚ) / (A131556 n : ℚ))

end

end A016349.P5297625578030878998

/-! ## A016349.P7550873222776932252

`round(A016392(n)/A131714(n))`
-/

namespace A016349.P7550873222776932252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016392 n : ℚ) / (A131714 n : ℚ))

end

end A016349.P7550873222776932252

/-! ## A016349.P2023646613608583216

`round(A016392(n)/A280193(n))`
-/

namespace A016349.P2023646613608583216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016392 n : ℚ) / (A280193 n : ℚ))

end

end A016349.P2023646613608583216

/-! ## A016349.P4585431971790670124

`A016392(n)*A056594(2*n)`
-/

namespace A016349.P4585431971790670124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016392 n * A056594 (2 * n)

end

end A016349.P4585431971790670124

/-! ## A016349.P13972310061179762828

`(-A016392(n)²)^A037465(n)`
-/

namespace A016349.P13972310061179762828
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-(A016392 n ^ 2) : ℚ) ^ (A037465 n : ℤ)

end

end A016349.P13972310061179762828

/-! ## A016349.P9819292520647887045

`A056594(n+1-(A016392(n)-n))`
-/

namespace A016349.P9819292520647887045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 ((n + 1 : ℤ) - (A016392 n - (n : ℤ))).toNat

end

end A016349.P9819292520647887045

/-! ## A016349.P9943145500271561627

`A016392(n)*A309873(A141310(n))`
-/

namespace A016349.P9943145500271561627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016392 n * A309873 (A141310 n).toNat

end

end A016349.P9943145500271561627

/-!
# A016350: 186th cyclotomic polynomial.

The programs for A016350, there is no canonical definition to state claims against.
-/

/-! ## A016350.P5323421917338429228

`floor(∑[cos(n/cos(97))])`
-/

namespace A016350.P5323421917338429228
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos ((n : ℝ) / Real.cos (97 : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016350.P5323421917338429228

/-! ## A016350.P6825211263434113050

`∑[round(cos(n/tanh(ϕ)))]`
-/

namespace A016350.P6825211263434113050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos ((n : ℝ) / Real.tanh Real.goldenRatio))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016350.P6825211263434113050

/-! ## A016350.P8738524962055178058

`round(Δ[-cos(n/tanh(ϕ))])`
-/

namespace A016350.P8738524962055178058
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  -Real.cos ((n : ℝ) / Real.tanh Real.goldenRatio)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A016350.P8738524962055178058

/-! ## A016350.P1831951264688771941

`round(sin((16*n+15)/15))`
-/

namespace A016350.P1831951264688771941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((16 * n + 15 : ℚ) / 15 : ℝ))

end

end A016350.P1831951264688771941

/-! ## A016350.P5022510958179247339

`floor(∑[cos(2*n*cos(1))])`
-/

namespace A016350.P5022510958179247339
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (2 * ((n : ℝ) * Real.cos (1 : ℝ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A016350.P5022510958179247339

/-! ## A016350.P4347592635584508432

`A014071(n)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=0`
-/

namespace A016350.P4347592635584508432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0] fun n a =>
  A014071 n - a (n - 3)

end

end A016350.P4347592635584508432

/-! ## A016350.P9166654717889322996

`A010892(A123068(n+1))`
-/

namespace A016350.P9166654717889322996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A123068 (n + 1)).toNat

end

end A016350.P9166654717889322996

/-! ## A016350.P650016657151814719

`A128834(A247064(n+1))`
-/

namespace A016350.P650016657151814719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128834 (A247064 (n + 1)).toNat

end

end A016350.P650016657151814719

/-! ## A016350.P8478117510267773171

`A117441(A326835(n+1))`
-/

namespace A016350.P8478117510267773171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117441 (A326835 (n + 1)).toNat

end

end A016350.P8478117510267773171

/-! ## A016350.P13286703232697528011

`A260190(A326835(n+2))`
-/

namespace A016350.P13286703232697528011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260190 (A326835 (n + 2)).toNat

end

end A016350.P13286703232697528011

/-!
# A016351: 187th cyclotomic polynomial.

The programs for A016351, there is no canonical definition to state claims against.
-/

/-! ## A016351.P11749668670721380549

`(-1)^n*A016394(n)`
-/

namespace A016351.P11749668670721380549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016394 n

end

end A016351.P11749668670721380549

/-! ## A016351.P4042556149338381674

`A016394(n-char[1])/(-1)^n`
-/

namespace A016351.P4042556149338381674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016394 (n - (if ∃ j, f1 j = n then 1 else 0)) : ℚ) / ((-1) ^ n : ℚ)

end

end A016351.P4042556149338381674

/-! ## A016351.P17004835545947230567

`A016394(n)*A033999(n)`
-/

namespace A016351.P17004835545947230567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016394 n * A033999 n

end

end A016351.P17004835545947230567

/-! ## A016351.P5610060766038860124

`round(A016394(n)/A131556(n))`
-/

namespace A016351.P5610060766038860124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016394 n : ℚ) / (A131556 n : ℚ))

end

end A016351.P5610060766038860124

/-! ## A016351.P5911211415391454167

`round(A016394(n)/A280193(n))`
-/

namespace A016351.P5911211415391454167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016394 n : ℚ) / (A280193 n : ℚ))

end

end A016351.P5911211415391454167

/-! ## A016351.P17841910872362182058

`round(A016394(n)/A280560(n))`
-/

namespace A016351.P17841910872362182058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016394 n : ℚ) / (A280560 n : ℚ))

end

end A016351.P17841910872362182058

/-! ## A016351.P855544177552032200

`A016394(n)*A056594(2*n)`
-/

namespace A016351.P855544177552032200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016394 n * A056594 (2 * n)

end

end A016351.P855544177552032200

/-! ## A016351.P8878223591780882043

`A016394(n)*A055975(2*n+1)`
-/

namespace A016351.P8878223591780882043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016394 n * A055975 (2 * n + 1)

end

end A016351.P8878223591780882043

/-! ## A016351.P14304977634287046094

`A056594(A247328(n+1)-A016394(n))`
-/

namespace A016351.P14304977634287046094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A247328 (n + 1) - A016394 n).toNat

end

end A016351.P14304977634287046094

/-!
# A016352: 190th cyclotomic polynomial.

The programs for A016352, there is no canonical definition to state claims against.
-/

/-! ## A016352.P2509275338154729913

`A016396(2*n)`
-/

namespace A016352.P2509275338154729913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016396 (2 * n)

end

end A016352.P2509275338154729913

/-! ## A016352.P2661508039728028808

`(-1)^n*A011647(n)`
-/

namespace A016352.P2661508039728028808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011647 n

end

end A016352.P2661508039728028808

/-! ## A016352.P1770209314438260878

`A011647(n)*A033999(n)`
-/

namespace A016352.P1770209314438260878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011647 n * A033999 n

end

end A016352.P1770209314438260878

/-! ## A016352.P9863305406978741794

`A011647(n)*A056594(2*n)`
-/

namespace A016352.P9863305406978741794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011647 n * A056594 (2 * n)

end

end A016352.P9863305406978741794

/-! ## A016352.P10414519006823532896

`-(A008683(gcd(n, n+2))*A011647(n))`
-/

namespace A016352.P10414519006823532896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A008683 (Nat.gcd n (n + 2)) * A011647 n)

end

end A016352.P10414519006823532896

/-!
# A016353: 195th cyclotomic polynomial.

The programs for A016353, there is no canonical definition to state claims against.
-/

/-! ## A016353.P18108367231292181810

`(-1)^n*A016398(n)`
-/

namespace A016353.P18108367231292181810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016398 n

end

end A016353.P18108367231292181810

/-! ## A016353.P9911977285522403529

`A016398(n)*A033999(n)`
-/

namespace A016353.P9911977285522403529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016398 n * A033999 n

end

end A016353.P9911977285522403529

/-! ## A016353.P7277822390480808685

`A016398(n)/A033999(n²)`
-/

namespace A016353.P7277822390480808685
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016398 n : ℚ) / (A033999 (n ^ 2) : ℚ)

end

end A016353.P7277822390480808685

/-! ## A016353.P9312629698317129380

`A016398(n)*A197870(∑[n])`
-/

namespace A016353.P9312629698317129380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016398 n * A197870 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016353.P9312629698317129380

/-! ## A016353.P9596781521457513206

`A016398(n)/∑[A280560(n)]`
-/

namespace A016353.P9596781521457513206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016398 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A016353.P9596781521457513206

/-! ## A016353.P642109790107736521

`A016398(n)/((-1)^n)^A001489(n)`
-/

namespace A016353.P642109790107736521
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016398 n : ℚ) / ((-1) ^ n : ℚ) ^ (A001489 n : ℤ)

end

end A016353.P642109790107736521

/-! ## A016353.P15722907736253156563

`A016398(n)/((-1)^n)^A002385(n+1)`
-/

namespace A016353.P15722907736253156563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016398 n : ℚ) / ((-1) ^ n : ℚ) ^ (A002385 (n + 1) : ℤ)

end

end A016353.P15722907736253156563

/-!
# A016354: 198th cyclotomic polynomial.

The programs for A016354, there is no canonical definition to state claims against.
-/

/-! ## A016354.P4480797646456917139

`round(sin(∑[∑[n+1]]%(n+3)))`
-/

namespace A016354.P4480797646456917139
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (((∑ j ∈ Finset.range (n + 1), f1 j) % (n + 3) : ℕ) : ℝ))

end

end A016354.P4480797646456917139

/-! ## A016354.P2873152899242870556

`round(sin(A175676(n+3)))`
-/

namespace A016354.P2873152899242870556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (A175676 (n + 3) : ℝ))

end

end A016354.P2873152899242870556

/-! ## A016354.P4156163188950735776

`(-1)^n*A011648(n)`
-/

namespace A016354.P4156163188950735776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011648 n

end

end A016354.P4156163188950735776

/-! ## A016354.P12200424259008680053

`(-1)^n*A016286(n)`
-/

namespace A016354.P12200424259008680053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016286 n

end

end A016354.P12200424259008680053

/-! ## A016354.P10484242602035988396

`round(sin(∑[A128615(n+1)]))`
-/

namespace A016354.P10484242602035988396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128615 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℝ))

end

end A016354.P10484242602035988396

/-! ## A016354.P13516118599058042601

`round(sin(A024164(2*(n+6))))`
-/

namespace A016354.P13516118599058042601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (A024164 (2 * (n + 6)) : ℝ))

end

end A016354.P13516118599058042601

/-! ## A016354.P16157842622154934970

`round(sin(A027656(round(2*n/3))))`
-/

namespace A016354.P16157842622154934970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (A027656 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat : ℝ))

end

end A016354.P16157842622154934970

/-! ## A016354.P2966824075228354300

`round(Δ[cos(A096027(8*(n+2)))])`
-/

namespace A016354.P2966824075228354300
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.cos (A096027 (8 * (n + 2)) : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A016354.P2966824075228354300

/-! ## A016354.P9109017263746346068

`round(sin(A087508(∑[(n+1)%3])))`
-/

namespace A016354.P9109017263746346068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (A087508 (∑ j ∈ Finset.range (n + 1), f1 j) : ℝ))

end

end A016354.P9109017263746346068

/-! ## A016354.P13921101032589499833

`A016331(A092942(n))`
-/

namespace A016354.P13921101032589499833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016331 (A092942 n).toNat

end

end A016354.P13921101032589499833

/-!
# A016355: 203rd cyclotomic polynomial.

The programs for A016355, there is no canonical definition to state claims against.
-/

/-! ## A016355.P12693268806195067841

`(-1)^n*A016402(n)`
-/

namespace A016355.P12693268806195067841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016402 n

end

end A016355.P12693268806195067841

/-! ## A016355.P15184554094181202685

`A016402(n)*A033999(n)`
-/

namespace A016355.P15184554094181202685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016402 n * A033999 n

end

end A016355.P15184554094181202685

/-! ## A016355.P6461370260647327950

`round(A016402(n)/A280193(n))`
-/

namespace A016355.P6461370260647327950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016402 n : ℚ) / (A280193 n : ℚ))

end

end A016355.P6461370260647327950

/-! ## A016355.P6272623533782965177

`round(A016402(n)/A280560(n))`
-/

namespace A016355.P6272623533782965177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016402 n : ℚ) / (A280560 n : ℚ))

end

end A016355.P6272623533782965177

/-! ## A016355.P17032666093414284946

`A016402(n)*A062157(n+1)`
-/

namespace A016355.P17032666093414284946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016402 n * A062157 (n + 1)

end

end A016355.P17032666093414284946

/-! ## A016355.P8292148209080354693

`A016402(n)/A033999(n+2)`
-/

namespace A016355.P8292148209080354693
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016402 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016355.P8292148209080354693

/-! ## A016355.P12778249910070900121

`A016402(n)*A056594(2*n)`
-/

namespace A016355.P12778249910070900121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016402 n * A056594 (2 * n)

end

end A016355.P12778249910070900121

/-! ## A016355.P15228122467088953604

`A056594(A005408(n)-A016402(n))`
-/

namespace A016355.P15228122467088953604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016402 n).toNat

end

end A016355.P15228122467088953604

/-! ## A016355.P8400161624587396134

`A016402(n)*A081729(A014105(n))`
-/

namespace A016355.P8400161624587396134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016402 n * A081729 (A014105 n).toNat

end

end A016355.P8400161624587396134

/-!
# A016356: 209th cyclotomic polynomial.

The programs for A016356, there is no canonical definition to state claims against.
-/

/-! ## A016356.P11783420378052479435

`(-1)^n*A016405(n)`
-/

namespace A016356.P11783420378052479435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016405 n

end

end A016356.P11783420378052479435

/-! ## A016356.P6016721611062478647

`A016405(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016356.P6016721611062478647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016405 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016356.P6016721611062478647

/-! ## A016356.P16677218060070849495

`A016405(n)*A033999(n)`
-/

namespace A016356.P16677218060070849495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016405 n * A033999 n

end

end A016356.P16677218060070849495

/-! ## A016356.P2839135321971664805

`round(A016405(n)/A280560(n))`
-/

namespace A016356.P2839135321971664805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016405 n : ℚ) / (A280560 n : ℚ))

end

end A016356.P2839135321971664805

/-! ## A016356.P6624196045096447672

`A016405(n)*A062157(n+1)`
-/

namespace A016356.P6624196045096447672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016405 n * A062157 (n + 1)

end

end A016356.P6624196045096447672

/-! ## A016356.P1335034728085790399

`A016405(n)*A056594(2*n)`
-/

namespace A016356.P1335034728085790399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016405 n * A056594 (2 * n)

end

end A016356.P1335034728085790399

/-! ## A016356.P7259038594032455719

`A056594(A005408(n)-A016405(n))`
-/

namespace A016356.P7259038594032455719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016405 n).toNat

end

end A016356.P7259038594032455719

/-! ## A016356.P14906480478601651406

`A016405(n)*A128130(A008586(n))`
-/

namespace A016356.P14906480478601651406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016405 n * A128130 (A008586 n).toNat

end

end A016356.P14906480478601651406

/-!
# A016357: 210th cyclotomic polynomial.

The programs for A016357, there is no canonical definition to state claims against.
-/

/-! ## A016357.P8663141656760269953

`A016406(2*n)`
-/

namespace A016357.P8663141656760269953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016406 (2 * n)

end

end A016357.P8663141656760269953

/-! ## A016357.P9775964334484799593

`(-1)^n*A011650(n)`
-/

namespace A016357.P9775964334484799593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011650 n

end

end A016357.P9775964334484799593

/-! ## A016357.P8984292890674886724

`A011650(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016357.P8984292890674886724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011650 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016357.P8984292890674886724

/-! ## A016357.P701372439308972798

`A011650(n)*A033999(n)`
-/

namespace A016357.P701372439308972798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011650 n * A033999 n

end

end A016357.P701372439308972798

/-! ## A016357.P16444012054241288030

`A016319(A271569(n+1))`
-/

namespace A016357.P16444012054241288030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016319 (A271569 (n + 1)).toNat

end

end A016357.P16444012054241288030

/-!
# A016358: 217th cyclotomic polynomial.

The programs for A016358, there is no canonical definition to state claims against.
-/

/-! ## A016358.P2231913402740577962

`(-1)^n*A016409(n)`
-/

namespace A016358.P2231913402740577962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016409 n

end

end A016358.P2231913402740577962

/-! ## A016358.P638388105370217969

`A016409(or(n, n))/(-1)^n`
-/

namespace A016358.P638388105370217969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016409 (Nat.lor n n) : ℚ) / ((-1) ^ n : ℚ)

end

end A016358.P638388105370217969

/-! ## A016358.P12452106614300843119

`A016409(char[4]+n)/(-1)^n`
-/

namespace A016358.P12452106614300843119
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016409 ((if ∃ j, f1 j = n then 1 else 0) + n) : ℚ) / ((-1) ^ n : ℚ)

end

end A016358.P12452106614300843119

/-! ## A016358.P4001409022200218253

`A016409(n)*A033999(n)`
-/

namespace A016358.P4001409022200218253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016409 n * A033999 n

end

end A016358.P4001409022200218253

/-! ## A016358.P10989756470877784594

`round(A016409(n)/A280193(n))`
-/

namespace A016358.P10989756470877784594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016409 n : ℚ) / (A280193 n : ℚ))

end

end A016358.P10989756470877784594

/-! ## A016358.P2928617745899627059

`round(A016409(n)/A280560(n))`
-/

namespace A016358.P2928617745899627059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016409 n : ℚ) / (A280560 n : ℚ))

end

end A016358.P2928617745899627059

/-! ## A016358.P14238055259906837990

`A016409(n)*A165326(n+1)`
-/

namespace A016358.P14238055259906837990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016409 n * A165326 (n + 1)

end

end A016358.P14238055259906837990

/-! ## A016358.P2448577597221506628

`A016409(n)*A056594(2*n)`
-/

namespace A016358.P2448577597221506628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016409 n * A056594 (2 * n)

end

end A016358.P2448577597221506628

/-! ## A016358.P12477451548126612389

`round(A016409(n)/Δ[A052938(n)])`
-/

namespace A016358.P12477451548126612389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016409 n : ℚ) / (f1 (n + 1) - f1 n : ℚ))

end

end A016358.P12477451548126612389

/-! ## A016358.P8363763339429970552

`A010892(A016789(n)-A016409(n))`
-/

namespace A016358.P8363763339429970552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016409 n).toNat

end

end A016358.P8363763339429970552

/-! ## A016358.P742681609697326649

`A056594(A005408(n)-A016409(n))`
-/

namespace A016358.P742681609697326649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016409 n).toNat

end

end A016358.P742681609697326649

/-!
# A016359: 220th cyclotomic polynomial.

The programs for A016359, there is no canonical definition to state claims against.
-/

/-! ## A016359.P4211927778326934519

`A011651(floor(n/2))%gcd(2, n)`
-/

namespace A016359.P4211927778326934519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011651 ⌊(n : ℚ) / 2⌋.toNat) (Nat.gcd 2 n : ℤ)

end

end A016359.P4211927778326934519

/-! ## A016359.P17929294012660820660

`A011651(gcd(2*n, A001281(n)))`
-/

namespace A016359.P17929294012660820660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011651 (Int.gcd (2 * n : ℤ) (A001281 n))

end

end A016359.P17929294012660820660

/-! ## A016359.P14881685073588644023

`A016264(floor(n/2))*A056594(n)`
-/

namespace A016359.P14881685073588644023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016264 ⌊(n : ℚ) / 2⌋.toNat * A056594 n

end

end A016359.P14881685073588644023

/-! ## A016359.P14138685970488942557

`char[2*n]*A011651(A004525(n))`
-/

namespace A016359.P14138685970488942557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A011651 (A004525 n).toNat

end

end A016359.P14138685970488942557

/-! ## A016359.P2995571618892067632

`char[2*n]*A011651(A004526(n))`
-/

namespace A016359.P2995571618892067632
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A011651 (A004526 n).toNat

end

end A016359.P2995571618892067632

/-! ## A016359.P11300061769272765886

`A011651(A004525(n))*A059841(n)`
-/

namespace A016359.P11300061769272765886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011651 (A004525 n).toNat * A059841 n

end

end A016359.P11300061769272765886

/-! ## A016359.P6759517881278841217

`A011651(A065033(n))*A059841(n)`
-/

namespace A016359.P6759517881278841217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011651 (A065033 n).toNat * A059841 n

end

end A016359.P6759517881278841217

/-! ## A016359.P4531682334772693905

`A011651(A004525(n))%A040005(n)`
-/

namespace A016359.P4531682334772693905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A011651 (A004525 n).toNat) (A040005 n)

end

end A016359.P4531682334772693905

/-!
# A016360: 221st cyclotomic polynomial.

The programs for A016360, there is no canonical definition to state claims against.
-/

/-! ## A016360.P1501330090277338152

`(-1)^n*A016412(n)`
-/

namespace A016360.P1501330090277338152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016412 n

end

end A016360.P1501330090277338152

/-! ## A016360.P8401249807147722203

`A016412(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016360.P8401249807147722203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016412 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016360.P8401249807147722203

/-! ## A016360.P4211335803631045487

`A016412(n)*A033999(n)`
-/

namespace A016360.P4211335803631045487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016412 n * A033999 n

end

end A016360.P4211335803631045487

/-! ## A016360.P8650071862245341316

`round(A016412(n)/A280560(n))`
-/

namespace A016360.P8650071862245341316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016412 n : ℚ) / (A280560 n : ℚ))

end

end A016360.P8650071862245341316

/-! ## A016360.P14406465425240215612

`A016412(n)*A062157(n+1)`
-/

namespace A016360.P14406465425240215612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016412 n * A062157 (n + 1)

end

end A016360.P14406465425240215612

/-! ## A016360.P6144496267234204825

`A016412(n)*A056594(2*n)`
-/

namespace A016360.P6144496267234204825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016412 n * A056594 (2 * n)

end

end A016360.P6144496267234204825

/-! ## A016360.P12114837487528600290

`A016412(n)*A057077(2*n)`
-/

namespace A016360.P12114837487528600290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016412 n * A057077 (2 * n)

end

end A016360.P12114837487528600290

/-! ## A016360.P14315983193387486644

`A016412(n)*A209615(2*n+1)`
-/

namespace A016360.P14315983193387486644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016412 n * A209615 (2 * n + 1)

end

end A016360.P14315983193387486644

/-! ## A016360.P6610977546827535502

`A016412(n)*A168491(n)/abs(A168491(n))`
-/

namespace A016360.P6610977546827535502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016412 n * A168491 n : ℚ) / (|A168491 n| : ℚ)

end

end A016360.P6610977546827535502

/-!
# A016361: 230th cyclotomic polynomial.

The programs for A016361, there is no canonical definition to state claims against.
-/

/-! ## A016361.P13673087790937800654

`(-1)^n*A011653(n)`
-/

namespace A016361.P13673087790937800654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011653 n

end

end A016361.P13673087790937800654

/-! ## A016361.P12889955281656691722

`A011653(n)*A033999(n)`
-/

namespace A016361.P12889955281656691722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011653 n * A033999 n

end

end A016361.P12889955281656691722

/-! ## A016361.P5912505677132889351

`round(A011653(n)/A280560(n))`
-/

namespace A016361.P5912505677132889351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A011653 n : ℚ) / (A280560 n : ℚ))

end

end A016361.P5912505677132889351

/-! ## A016361.P4186577451067676744

`A011653(n)*A253414(2*n)`
-/

namespace A016361.P4186577451067676744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011653 n * A253414 (2 * n)

end

end A016361.P4186577451067676744

/-! ## A016361.P8416114874296405466

`A011653(n)/A057428(n)^n`
-/

namespace A016361.P8416114874296405466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011653 n : ℚ) / (A057428 n ^ n : ℚ)

end

end A016361.P8416114874296405466

/-! ## A016361.P13532110441414630758

`-(A008683(-or(n, -2))*A011653(n))`
-/

namespace A016361.P13532110441414630758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A008683 (-Int.lor (n : ℤ) (-2)).toNat * A011653 n)

end

end A016361.P13532110441414630758

/-! ## A016361.P7812169818947796548

`A011653(n)/A008683(A116570(n))`
-/

namespace A016361.P7812169818947796548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011653 n : ℚ) / (A008683 (A116570 n).toNat : ℚ)

end

end A016361.P7812169818947796548

/-!
# A016362: 231st cyclotomic polynomial.

The programs for A016362, there is no canonical definition to state claims against.
-/

/-! ## A016362.P15027628473738640839

`(-1)^n*A016415(n)`
-/

namespace A016362.P15027628473738640839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016415 n

end

end A016362.P15027628473738640839

/-! ## A016362.P5607166267593176066

`A016415(n)*A033999(n)`
-/

namespace A016362.P5607166267593176066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016415 n * A033999 n

end

end A016362.P5607166267593176066

/-! ## A016362.P3417904976039784431

`round(A016415(n)/A164117(n))`
-/

namespace A016362.P3417904976039784431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016415 n : ℚ) / (A164117 n : ℚ))

end

end A016362.P3417904976039784431

/-! ## A016362.P7398798087837007953

`round(A016415(n)/A280193(n))`
-/

namespace A016362.P7398798087837007953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016415 n : ℚ) / (A280193 n : ℚ))

end

end A016362.P7398798087837007953

/-! ## A016362.P13170602895961606313

`round(A016415(n)/A280560(n))`
-/

namespace A016362.P13170602895961606313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016415 n : ℚ) / (A280560 n : ℚ))

end

end A016362.P13170602895961606313

/-! ## A016362.P4014600912758379033

`A016415(n)/A033999(n+2)`
-/

namespace A016362.P4014600912758379033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016415 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016362.P4014600912758379033

/-! ## A016362.P12578037755170558404

`A016415(n)*A056594(2*n)`
-/

namespace A016362.P12578037755170558404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016415 n * A056594 (2 * n)

end

end A016362.P12578037755170558404

/-! ## A016362.P1199245662855900671

`A016415(n)/A009001(2*n)`
-/

namespace A016362.P1199245662855900671
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016415 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016362.P1199245662855900671

/-! ## A016362.P3723529361935865277

`A016415(n)*A081729(3*n)`
-/

namespace A016362.P3723529361935865277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016415 n * A081729 (3 * n)

end

end A016362.P3723529361935865277

/-! ## A016362.P9097302256627758740

`A016415(n)*A034947(2*n+1)`
-/

namespace A016362.P9097302256627758740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016415 n * A034947 (2 * n + 1)

end

end A016362.P9097302256627758740

/-! ## A016362.P5938625832927768498

`A056594(A005408(n)-A016415(n))`
-/

namespace A016362.P5938625832927768498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016415 n).toNat

end

end A016362.P5938625832927768498

/-! ## A016362.P7257097370433762754

`A016415(n)*A076479(A001511(n+1))`
-/

namespace A016362.P7257097370433762754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016415 n * A076479 (A001511 (n + 1)).toNat

end

end A016362.P7257097370433762754

/-!
# A016363: 238th cyclotomic polynomial.

The programs for A016363, there is no canonical definition to state claims against.
-/

/-! ## A016363.P2478155069571277112

`A016419(2*n)`
-/

namespace A016363.P2478155069571277112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016419 (2 * n)

end

end A016363.P2478155069571277112

/-! ## A016363.P3658286296935822624

`(-1)^n*A011654(n)`
-/

namespace A016363.P3658286296935822624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011654 n

end

end A016363.P3658286296935822624

/-! ## A016363.P11882398529913295327

`A011654(n)*A033999(n)`
-/

namespace A016363.P11882398529913295327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011654 n * A033999 n

end

end A016363.P11882398529913295327

/-! ## A016363.P3146501457378474839

`A011654(n)*A056594(2*n)`
-/

namespace A016363.P3146501457378474839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011654 n * A056594 (2 * n)

end

end A016363.P3146501457378474839

/-! ## A016363.P11815267503146415952

`A056594(A005843(n)+1-A011654(n))`
-/

namespace A016363.P11815267503146415952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005843 n + (1 - A011654 n)).toNat

end

end A016363.P11815267503146415952

/-!
# A016364: 247th cyclotomic polynomial.

The programs for A016364, there is no canonical definition to state claims against.
-/

/-! ## A016364.P13917706831028415870

`(-1)^n*A016423(n)`
-/

namespace A016364.P13917706831028415870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016423 n

end

end A016364.P13917706831028415870

/-! ## A016364.P8916097396166976130

`A016423(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016364.P8916097396166976130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016423 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016364.P8916097396166976130

/-! ## A016364.P3621567120390179235

`A016423(n)*A033999(n)`
-/

namespace A016364.P3621567120390179235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016423 n * A033999 n

end

end A016364.P3621567120390179235

/-! ## A016364.P11216020821639061472

`round(A016423(n)/A131556(n))`
-/

namespace A016364.P11216020821639061472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016423 n : ℚ) / (A131556 n : ℚ))

end

end A016364.P11216020821639061472

/-! ## A016364.P12366820187850816786

`round(A016423(n)/A280193(n))`
-/

namespace A016364.P12366820187850816786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016423 n : ℚ) / (A280193 n : ℚ))

end

end A016364.P12366820187850816786

/-! ## A016364.P13579818109898979576

`round(A016423(n)/A280560(n))`
-/

namespace A016364.P13579818109898979576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016423 n : ℚ) / (A280560 n : ℚ))

end

end A016364.P13579818109898979576

/-! ## A016364.P17980436836843583610

`A016423(n)*A062157(n+1)`
-/

namespace A016364.P17980436836843583610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016423 n * A062157 (n + 1)

end

end A016364.P17980436836843583610

/-! ## A016364.P977163317698192541

`A016423(n)*A056594(2*n)`
-/

namespace A016364.P977163317698192541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016423 n * A056594 (2 * n)

end

end A016364.P977163317698192541

/-! ## A016364.P3887091100581514985

`A010892(A016789(n)-A016423(n))`
-/

namespace A016364.P3887091100581514985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016423 n).toNat

end

end A016364.P3887091100581514985

/-! ## A016364.P16599592529492522065

`A056594(A005408(n)-A016423(n))`
-/

namespace A016364.P16599592529492522065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016423 n).toNat

end

end A016364.P16599592529492522065

/-! ## A016364.P12041851378401312698

`-A056594(A016423(n)+A005408(n))`
-/

namespace A016364.P12041851378401312698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A056594 (A016423 n + A005408 n).toNat

end

end A016364.P12041851378401312698

/-! ## A016364.P15068807707014965230

`1-A098178(A016423(n)+A005408(n))`
-/

namespace A016364.P15068807707014965230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A098178 (A016423 n + A005408 n).toNat

end

end A016364.P15068807707014965230

/-!
# A016365: 253rd cyclotomic polynomial.

The programs for A016365, there is no canonical definition to state claims against.
-/

/-! ## A016365.P13937936635512454287

`(-1)^n*A016426(n)`
-/

namespace A016365.P13937936635512454287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016426 n

end

end A016365.P13937936635512454287

/-! ## A016365.P15683086910818437239

`A016426(xor(xor(n, n), n))/(-1)^n`
-/

namespace A016365.P15683086910818437239
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016426 (Nat.xor (Nat.xor n n) n) : ℚ) / ((-1) ^ n : ℚ)

end

end A016365.P15683086910818437239

/-! ## A016365.P1405854458346386982

`A016426(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016365.P1405854458346386982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016426 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016365.P1405854458346386982

/-! ## A016365.P137210109886631733

`A016426(n)*A033999(n)`
-/

namespace A016365.P137210109886631733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016426 n * A033999 n

end

end A016365.P137210109886631733

/-! ## A016365.P9041337195694942666

`round(A016426(n)/A164117(n))`
-/

namespace A016365.P9041337195694942666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016426 n : ℚ) / (A164117 n : ℚ))

end

end A016365.P9041337195694942666

/-! ## A016365.P16288713993689577999

`round(A016426(n)/A280193(n))`
-/

namespace A016365.P16288713993689577999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016426 n : ℚ) / (A280193 n : ℚ))

end

end A016365.P16288713993689577999

/-! ## A016365.P4188927709779243089

`A016426(n)*A062157(n+1)`
-/

namespace A016365.P4188927709779243089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016426 n * A062157 (n + 1)

end

end A016365.P4188927709779243089

/-! ## A016365.P3541831264155166686

`A016426(n)*A056594(2*n)`
-/

namespace A016365.P3541831264155166686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016426 n * A056594 (2 * n)

end

end A016365.P3541831264155166686

/-! ## A016365.P2753874714696507297

`A016426(n)*A034947(2*n+1)`
-/

namespace A016365.P2753874714696507297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016426 n * A034947 (2 * n + 1)

end

end A016365.P2753874714696507297

/-! ## A016365.P17207800457530284298

`A016426(n)*A209615(2*n+1)`
-/

namespace A016365.P17207800457530284298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016426 n * A209615 (2 * n + 1)

end

end A016365.P17207800457530284298

/-! ## A016365.P12690555293217781743

`A010892(A016789(n)-A016426(n))`
-/

namespace A016365.P12690555293217781743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016426 n).toNat

end

end A016365.P12690555293217781743

/-! ## A016365.P3728206569118794915

`A016426(n)*A197870(A000217(n))`
-/

namespace A016365.P3728206569118794915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016426 n * A197870 (A000217 n).toNat

end

end A016365.P3728206569118794915

/-!
# A016366: 255th cyclotomic polynomial.

The programs for A016366, there is no canonical definition to state claims against.
-/

/-! ## A016366.P17636858680118167404

`(-1)^n*A016427(n)`
-/

namespace A016366.P17636858680118167404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016427 n

end

end A016366.P17636858680118167404

/-! ## A016366.P18219344225251321739

`A016427(n)*A033999(n)`
-/

namespace A016366.P18219344225251321739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016427 n * A033999 n

end

end A016366.P18219344225251321739

/-! ## A016366.P11333504494973399620

`A016427(n)*A197870(∑[n])`
-/

namespace A016366.P11333504494973399620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016427 n * A197870 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016366.P11333504494973399620

/-! ## A016366.P10698422693963650576

`A016427(n)*A057077(2*n)`
-/

namespace A016366.P10698422693963650576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016427 n * A057077 (2 * n)

end

end A016366.P10698422693963650576

/-! ## A016366.P3762853832978147136

`A016427(n)/A033999(n+4)`
-/

namespace A016366.P3762853832978147136
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016427 n : ℚ) / (A033999 (n + 4) : ℚ)

end

end A016366.P3762853832978147136

/-! ## A016366.P5838815640816530457

`A016427(n)*A034947(2*n+1)`
-/

namespace A016366.P5838815640816530457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016427 n * A034947 (2 * n + 1)

end

end A016366.P5838815640816530457

/-! ## A016366.P2159494681023876307

`A016427(n)*A209615(2*n+1)`
-/

namespace A016366.P2159494681023876307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016427 n * A209615 (2 * n + 1)

end

end A016366.P2159494681023876307

/-!
# A016367: 259th cyclotomic polynomial.

The programs for A016367, there is no canonical definition to state claims against.
-/

/-! ## A016367.P7669187100567359375

`Δ[A000034(A000210(n+1)*A004776(n+1))]`
-/

namespace A016367.P7669187100567359375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A000210 (n + 1) * A004776 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016367.P7669187100567359375

/-! ## A016367.P7981023766674212692

`Δ[val(A020639(A097105(n+2)), 3)]`
-/

namespace A016367.P7981023766674212692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A020639 (A097105 (n + 2)).toNat).toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016367.P7981023766674212692

/-! ## A016367.P2606685988147239631

`or(A014016(n), A240328(A000292(n)))`
-/

namespace A016367.P2606685988147239631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014016 n) (A240328 (A000292 n).toNat)

end

end A016367.P2606685988147239631

/-! ## A016367.P6732570887797127195

`or(A016374(n), A240328(A000292(n)))`
-/

namespace A016367.P6732570887797127195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A016374 n) (A240328 (A000292 n).toNat)

end

end A016367.P6732570887797127195

/-! ## A016367.P14979650611997091126

`or(A016428(n), A240328(A000292(n)))`
-/

namespace A016367.P14979650611997091126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A016428 n) (A240328 (A000292 n).toNat)

end

end A016367.P14979650611997091126

/-!
# A016368: 260th cyclotomic polynomial.

The programs for A016368, there is no canonical definition to state claims against.
-/

/-! ## A016368.P3207026202554417275

`A016330(gcd(2*n, ceil((n-1)/gcd(2, n))))`
-/

namespace A016368.P3207026202554417275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016330 (Int.gcd (2 * n : ℤ) ⌈((n : ℤ) - 1 : ℚ) / (Nat.gcd 2 n : ℚ)⌉)

end

end A016368.P3207026202554417275

/-! ## A016368.P15378233168506146603

`A016330(A004526(n))%gcd(2, n)`
-/

namespace A016368.P15378233168506146603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016330 (A004526 n).toNat) (Nat.gcd 2 n : ℤ)

end

end A016368.P15378233168506146603

/-! ## A016368.P14959885582410007873

`char[2*n]*A016330(A025480(n))`
-/

namespace A016368.P14959885582410007873
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016330 (A025480 n).toNat

end

end A016368.P14959885582410007873

/-! ## A016368.P5781707696025296578

`(n+1)%2*A016330(A004525(n))`
-/

namespace A016368.P5781707696025296578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) % 2 : ℕ) : ℤ) * A016330 (A004525 n).toNat

end

end A016368.P5781707696025296578

/-! ## A016368.P12332378480903207546

`A016330(A004525(n))%A010131(n)`
-/

namespace A016368.P12332378480903207546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016330 (A004525 n).toNat) (A010131 n)

end

end A016368.P12332378480903207546

/-! ## A016368.P15185657978692411624

`A016330(A004526(n))%A010131(n)`
-/

namespace A016368.P15185657978692411624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016330 (A004526 n).toNat) (A010131 n)

end

end A016368.P15185657978692411624

/-! ## A016368.P16611665810406861026

`A016330(A025480(n))%A010131(n)`
-/

namespace A016368.P16611665810406861026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016330 (A025480 n).toNat) (A010131 n)

end

end A016368.P16611665810406861026

/-!
# A016369: 266th cyclotomic polynomial.

The programs for A016369, there is no canonical definition to state claims against.
-/

/-! ## A016369.P11974963658846376486

`(-1)^n*A016332(n)`
-/

namespace A016369.P11974963658846376486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016332 n

end

end A016369.P11974963658846376486

/-! ## A016369.P6829525432932939122

`A016332(n)*A033999(n)`
-/

namespace A016369.P6829525432932939122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016332 n * A033999 n

end

end A016369.P6829525432932939122

/-! ## A016369.P8783580431687209487

`round(A016332(n)/A280193(n))`
-/

namespace A016369.P8783580431687209487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016332 n : ℚ) / (A280193 n : ℚ))

end

end A016369.P8783580431687209487

/-! ## A016369.P6778903452313782092

`round(A016332(n)/A280560(n))`
-/

namespace A016369.P6778903452313782092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016332 n : ℚ) / (A280560 n : ℚ))

end

end A016369.P6778903452313782092

/-! ## A016369.P11856431367575916838

`A016332(n)*A197870(∑[n])`
-/

namespace A016369.P11856431367575916838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016332 n * A197870 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016369.P11856431367575916838

/-! ## A016369.P434861191638656821

`A016332(n)*A062157(n+1)`
-/

namespace A016369.P434861191638656821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016332 n * A062157 (n + 1)

end

end A016369.P434861191638656821

/-! ## A016369.P9152342158620522117

`A016332(n)/A033999(n+2)`
-/

namespace A016369.P9152342158620522117
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016332 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016369.P9152342158620522117

/-! ## A016369.P7621344617443668166

`A016332(n)/A009001(2*n)`
-/

namespace A016369.P7621344617443668166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016332 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016369.P7621344617443668166

/-! ## A016369.P9149837142802838268

`A016332(n)*A130595(A000217(n))`
-/

namespace A016369.P9149837142802838268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016332 n * A130595 (A000217 n).toNat

end

end A016369.P9149837142802838268

/-! ## A016369.P12804273158445577281

`A016407(A054967(n+1))*A033999(n)`
-/

namespace A016369.P12804273158445577281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016407 (A054967 (n + 1)).toNat * A033999 n

end

end A016369.P12804273158445577281

/-! ## A016369.P3070865142361600292

`A016332(n)*A094267(n²)`
-/

namespace A016369.P3070865142361600292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016332 n * A094267 (n ^ 2)

end

end A016369.P3070865142361600292

/-!
# A016371: 280th cyclotomic polynomial.

The programs for A016371, there is no canonical definition to state claims against.
-/

/-! ## A016371.P8112051138082592279

`A016389(floor(5*n/4))`
-/

namespace A016371.P8112051138082592279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 ⌊5 * ((n : ℚ) / 4)⌋.toNat

end

end A016371.P8112051138082592279

/-! ## A016371.P15923516140015394485

`A016334(gcd(n, floor(n/2)))`
-/

namespace A016371.P15923516140015394485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016334 (Int.gcd (n : ℤ) ⌊(n : ℚ) / 2⌋)

end

end A016371.P15923516140015394485

/-! ## A016371.P7391292625136316575

`A134667(A269511(n))`
-/

namespace A016371.P7391292625136316575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134667 (A269511 n).toNat

end

end A016371.P7391292625136316575

/-!
# A016373: 286th cyclotomic polynomial.

The programs for A016373, there is no canonical definition to state claims against.
-/

/-! ## A016373.P12583881609042070201

`(-1)^n*A016335(n)`
-/

namespace A016373.P12583881609042070201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016335 n

end

end A016373.P12583881609042070201

/-! ## A016373.P9924235977369719779

`A016335(n)*A033999(n)`
-/

namespace A016373.P9924235977369719779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016335 n * A033999 n

end

end A016373.P9924235977369719779

/-! ## A016373.P13826353606310194389

`round(A016335(n)/A280193(n))`
-/

namespace A016373.P13826353606310194389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016335 n : ℚ) / (A280193 n : ℚ))

end

end A016373.P13826353606310194389

/-! ## A016373.P16348650525896605517

`round(A016335(n)/A280560(n))`
-/

namespace A016373.P16348650525896605517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016335 n : ℚ) / (A280560 n : ℚ))

end

end A016373.P16348650525896605517

/-! ## A016373.P10935991303918509376

`A016335(n)*A197870(∑[n])`
-/

namespace A016373.P10935991303918509376
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016335 n * A197870 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016373.P10935991303918509376

/-! ## A016373.P15723961237745776107

`A016335(n)*A062157(n+1)`
-/

namespace A016373.P15723961237745776107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016335 n * A062157 (n + 1)

end

end A016373.P15723961237745776107

/-! ## A016373.P6228825402127537578

`A016335(n)/A033999(n+2)`
-/

namespace A016373.P6228825402127537578
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016335 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016373.P6228825402127537578

/-! ## A016373.P13730786888921407046

`A016335(n)*A056594(2*n)`
-/

namespace A016373.P13730786888921407046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016335 n * A056594 (2 * n)

end

end A016373.P13730786888921407046

/-! ## A016373.P368729775282910874

`A016335(n)/A009001(2*n)`
-/

namespace A016373.P368729775282910874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016335 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016373.P368729775282910874

/-! ## A016373.P9647785227383806657

`A016335(n)/(A004442(n)-n)`
-/

namespace A016373.P9647785227383806657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016335 n : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A016373.P9647785227383806657

/-! ## A016373.P9147706550540393656

`A128834(3*(n+1)-A016335(n))`
-/

namespace A016373.P9147706550540393656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128834 ((3 * (n + 1) : ℤ) - A016335 n).toNat

end

end A016373.P9147706550540393656

/-! ## A016373.P14524435298414011767

`A016335(n)/A008683(or(1, n+1)-n)`
-/

namespace A016373.P14524435298414011767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016335 n : ℚ) / (A008683 (Nat.lor 1 (n + 1) - n) : ℚ)

end

end A016373.P14524435298414011767

/-! ## A016373.P5478307309705558094

`A056594(A005408(n)-A016335(n))`
-/

namespace A016373.P5478307309705558094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016335 n).toNat

end

end A016373.P5478307309705558094

/-! ## A016373.P7600242030541956903

`A016335(n)*A081729(A008593(n))`
-/

namespace A016373.P7600242030541956903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016335 n * A081729 (A008593 n).toNat

end

end A016373.P7600242030541956903

/-! ## A016373.P3402840150983931175

`A016335(n)*A081729(A008595(n))`
-/

namespace A016373.P3402840150983931175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016335 n * A081729 (A008595 n).toNat

end

end A016373.P3402840150983931175

/-!
# A016374: 287th cyclotomic polynomial.

The programs for A016374, there is no canonical definition to state claims against.
-/

/-! ## A016374.P10954341248550781720

`A014016(n)+A008683(A076303(n+1)+2)`
-/

namespace A016374.P10954341248550781720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014016 n + A008683 (A076303 (n + 1) + 2).toNat

end

end A016374.P10954341248550781720

/-! ## A016374.P10493189302787683999

`A016425(n)+A008683(A076303(n+1)+2)`
-/

namespace A016374.P10493189302787683999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016425 n + A008683 (A076303 (n + 1) + 2).toNat

end

end A016374.P10493189302787683999

/-! ## A016374.P9471136189451771856

`A016425(C(n+1, 42)+n)`
-/

namespace A016374.P9471136189451771856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016425 (Nat.choose (n + 1) 42 + n)

end

end A016374.P9471136189451771856

/-! ## A016374.P17788897219089963505

`A016428(A034462(n+2)+n)`
-/

namespace A016374.P17788897219089963505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016428 (A034462 (n + 2) + (n : ℤ)).toNat

end

end A016374.P17788897219089963505

/-! ## A016374.P12769213443627466375

`A014016(n)+abs(A016369(A076303(n+1)))`
-/

namespace A016374.P12769213443627466375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014016 n + |A016369 (A076303 (n + 1)).toNat|

end

end A016374.P12769213443627466375

/-!
# A016375: 290th cyclotomic polynomial.

The programs for A016375, there is no canonical definition to state claims against.
-/

/-! ## A016375.P9114995842395696884

`(-1)^n*A016336(n)`
-/

namespace A016375.P9114995842395696884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016336 n

end

end A016375.P9114995842395696884

/-! ## A016375.P17566020230725624239

`A016336(n)*A033999(n)`
-/

namespace A016375.P17566020230725624239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016336 n * A033999 n

end

end A016375.P17566020230725624239

/-! ## A016375.P11279080766644683823

`round(A016336(n)/A280193(n))`
-/

namespace A016375.P11279080766644683823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016336 n : ℚ) / (A280193 n : ℚ))

end

end A016375.P11279080766644683823

/-! ## A016375.P17335875988089501559

`round(A016336(n)/A280560(n))`
-/

namespace A016375.P17335875988089501559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016336 n : ℚ) / (A280560 n : ℚ))

end

end A016375.P17335875988089501559

/-! ## A016375.P1980257647660474381

`A016336(n)*A062157(n+1)`
-/

namespace A016375.P1980257647660474381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016336 n * A062157 (n + 1)

end

end A016375.P1980257647660474381

/-! ## A016375.P7216369550532752206

`A016336(n)/A033999(n+2)`
-/

namespace A016375.P7216369550532752206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016336 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016375.P7216369550532752206

/-! ## A016375.P17115374462832868298

`A016336(n)*A056594(2*n)`
-/

namespace A016375.P17115374462832868298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016336 n * A056594 (2 * n)

end

end A016375.P17115374462832868298

/-! ## A016375.P8029633513965101805

`A016336(n)*A087960(2*n)`
-/

namespace A016375.P8029633513965101805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016336 n * A087960 (2 * n)

end

end A016375.P8029633513965101805

/-! ## A016375.P7069134577597609392

`A016336(n)*A158496(2*n)`
-/

namespace A016375.P7069134577597609392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016336 n * A158496 (2 * n)

end

end A016375.P7069134577597609392

/-! ## A016375.P12779252972053986272

`A016336(n)/A009001(2*n)`
-/

namespace A016375.P12779252972053986272
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016336 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016375.P12779252972053986272

/-! ## A016375.P10003235156922553801

`A016336(n)/A010892(3*n)`
-/

namespace A016375.P10003235156922553801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016336 n : ℚ) / (A010892 (3 * n) : ℚ)

end

end A016375.P10003235156922553801

/-! ## A016375.P6092919677977498953

`-(A016336(n)/(-1)^A020639(n+1))`
-/

namespace A016375.P6092919677977498953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A016336 n : ℚ) / (-1 : ℚ) ^ (A020639 (n + 1) : ℤ))

end

end A016375.P6092919677977498953

/-! ## A016375.P135637636618930500

`A056594(A005408(n)-A016336(n))`
-/

namespace A016375.P135637636618930500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016336 n).toNat

end

end A016375.P135637636618930500

/-! ## A016375.P18155029010613630109

`A010892(A008486(n)+A016336(n)-1)`
-/

namespace A016375.P18155029010613630109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A008486 n + (A016336 n - 1)).toNat

end

end A016375.P18155029010613630109

/-!
# A016376: 299th cyclotomic polynomial.

The programs for A016376, there is no canonical definition to state claims against.
-/

/-! ## A016376.P1176399721176543637

`Δ[A003982(Δ[A136117(n+1)])]`
-/

namespace A016376.P1176399721176543637
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136117 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016376.P1176399721176543637

/-! ## A016376.P12124233914246786343

`Δ[A127693(A127662(2*n+3)+1)]`
-/

namespace A016376.P12124233914246786343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127693 (A127662 (2 * n + 3) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016376.P12124233914246786343

/-! ## A016376.P18314628099262896820

`Δ[A191771(A191771(n+1))%A191774(n+1)]`
-/

namespace A016376.P18314628099262896820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A191771 (A191771 (n + 1)).toNat) (A191774 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016376.P18314628099262896820

/-! ## A016376.P556346368935363470

`Δ[char[A014777(A365081(2*n+1))]]`
-/

namespace A016376.P556346368935363470
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014777 (A365081 (2 * n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016376.P556346368935363470

/-! ## A016376.P5973738335742683783

`Δ[char[A342625(A119673(3*(n+1)))]]`
-/

namespace A016376.P5973738335742683783
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342625 (A119673 (3 * (n + 1))).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016376.P5973738335742683783

/-!
# A016377: 301st cyclotomic polynomial.

The programs for A016377, there is no canonical definition to state claims against.
-/

/-! ## A016377.P2857280315846378642

`A016425(A217761(1+n))`
-/

namespace A016377.P2857280315846378642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016425 (A217761 (1 + n)).toNat

end

end A016377.P2857280315846378642

/-! ## A016377.P8585086065691678169

`and(A008683(A076303(n+1)), A014016(n))`
-/

namespace A016377.P8585086065691678169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008683 (A076303 (n + 1)).toNat) (A014016 n)

end

end A016377.P8585086065691678169

/-!
# A016378: 308th cyclotomic polynomial.

The programs for A016378, there is no canonical definition to state claims against.
-/

/-! ## A016378.P560829375129131337

`A016338(floor(n/2))%gcd(2, n)`
-/

namespace A016378.P560829375129131337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016338 ⌊(n : ℚ) / 2⌋.toNat) (Nat.gcd 2 n : ℤ)

end

end A016378.P560829375129131337

/-! ## A016378.P13179776983146597328

`∑[(-1)^n]*A016338(floor((n+1)/2))`
-/

namespace A016378.P13179776983146597328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A016338 ⌊(n + 1 : ℚ) / 2⌋.toNat

end

end A016378.P13179776983146597328

/-! ## A016378.P8811320705479861330

`A016338(gcd(2*n, A001281(n)))`
-/

namespace A016378.P8811320705479861330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016338 (Int.gcd (2 * n : ℤ) (A001281 n))

end

end A016378.P8811320705479861330

/-! ## A016378.P15193633120817315086

`A011642(A004525(n))*A056594(n)`
-/

namespace A016378.P15193633120817315086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011642 (A004525 n).toNat * A056594 n

end

end A016378.P15193633120817315086

/-! ## A016378.P11730609282144901444

`A011642(A004526(n))*A056594(n)`
-/

namespace A016378.P11730609282144901444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011642 (A004526 n).toNat * A056594 n

end

end A016378.P11730609282144901444

/-! ## A016378.P11572971653762577997

`A016338(A004525(n))*A059841(n)`
-/

namespace A016378.P11572971653762577997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016338 (A004525 n).toNat * A059841 n

end

end A016378.P11572971653762577997

/-! ## A016378.P11284891821770861792

`A016338(A004526(n))*A059841(n)`
-/

namespace A016378.P11284891821770861792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016338 (A004526 n).toNat * A059841 n

end

end A016378.P11284891821770861792

/-! ## A016378.P1323872822960557914

`A016338(A004526(n))%A010127(n)`
-/

namespace A016378.P1323872822960557914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016338 (A004526 n).toNat) (A010127 n)

end

end A016378.P1323872822960557914

/-! ## A016378.P10515561529581251841

`A016338(A004525(n))%A040011(n)`
-/

namespace A016378.P10515561529581251841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016338 (A004525 n).toNat) (A040011 n)

end

end A016378.P10515561529581251841

/-! ## A016378.P8876959937376979492

`A011642(n-A026741(n))*A056594(n)`
-/

namespace A016378.P8876959937376979492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011642 ((n : ℤ) - A026741 n).toNat * A056594 n

end

end A016378.P8876959937376979492

/-! ## A016378.P16669161170668408822

`round(A016338(A004526(n))/A020639(n+2))`
-/

namespace A016378.P16669161170668408822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016338 (A004526 n).toNat : ℚ) / (A020639 (n + 2) : ℚ))

end

end A016378.P16669161170668408822

/-!
# A016379: 310th cyclotomic polynomial.

The programs for A016379, there is no canonical definition to state claims against.
-/

/-! ## A016379.P16717944597867233819

`(-1)^n*A016339(n)`
-/

namespace A016379.P16717944597867233819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016339 n

end

end A016379.P16717944597867233819

/-! ## A016379.P11861717660116230520

`A016339(n)*A033999(n)`
-/

namespace A016379.P11861717660116230520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 n * A033999 n

end

end A016379.P11861717660116230520

/-! ## A016379.P8997400063033552096

`round(A016339(n)/A280193(n))`
-/

namespace A016379.P8997400063033552096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016339 n : ℚ) / (A280193 n : ℚ))

end

end A016379.P8997400063033552096

/-! ## A016379.P16112953404980872641

`round(A016339(n)/A280560(n))`
-/

namespace A016379.P16112953404980872641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016339 n : ℚ) / (A280560 n : ℚ))

end

end A016379.P16112953404980872641

/-! ## A016379.P1656009640991071815

`A016339(n)*A056594(2*n)`
-/

namespace A016379.P1656009640991071815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 n * A056594 (2 * n)

end

end A016379.P1656009640991071815

/-! ## A016379.P13611447111292116494

`A016339(n)*A057077(2*n)`
-/

namespace A016379.P13611447111292116494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 n * A057077 (2 * n)

end

end A016379.P13611447111292116494

/-! ## A016379.P5542596277117393595

`A016339(n)*A034947(2*n+1)`
-/

namespace A016379.P5542596277117393595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016339 n * A034947 (2 * n + 1)

end

end A016379.P5542596277117393595

/-! ## A016379.P15855439227568239457

`A016339(n)/A016339(Δ[A004526(n)])`
-/

namespace A016379.P15855439227568239457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016339 n : ℚ) / (A016339 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A016379.P15855439227568239457

/-! ## A016379.P10592043809066927962

`A010892(A008585(n)+A016339(n)-1)`
-/

namespace A016379.P10592043809066927962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A008585 n + (A016339 n - 1)).toNat

end

end A016379.P10592043809066927962

/-!
# A016380: 315th cyclotomic polynomial.

The programs for A016380, there is no canonical definition to state claims against.
-/

/-! ## A016380.P4427600831463068747

`(-1)^n*A016406(A004396(n))`
-/

namespace A016380.P4427600831463068747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016406 (A004396 n).toNat

end

end A016380.P4427600831463068747

/-! ## A016380.P1766995267783852218

`(-1)^n*A016406(A002264(Δ[n²]))`
-/

namespace A016380.P1766995267783852218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016406 (A002264 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A016380.P1766995267783852218

/-! ## A016380.P3057122741517712446

`A016406(A004396(n))*A033999(n)`
-/

namespace A016380.P3057122741517712446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016406 (A004396 n).toNat * A033999 n

end

end A016380.P3057122741517712446

/-! ## A016380.P5510320575206921384

`A016406(A004396(n))*A131017(n)`
-/

namespace A016380.P5510320575206921384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016406 (A004396 n).toNat * A131017 n

end

end A016380.P5510320575206921384

/-! ## A016380.P1377521376772184238

`A016406(A004396(n))*A157128(n)`
-/

namespace A016380.P1377521376772184238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016406 (A004396 n).toNat * A157128 n

end

end A016380.P1377521376772184238

/-! ## A016380.P3634079191711484202

`A016406(A004396(n))/A033999(n+2)`
-/

namespace A016380.P3634079191711484202
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016406 (A004396 n).toNat : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016380.P3634079191711484202

/-! ## A016380.P15179502524903598652

`A016406(A004396(n))/A009001(2*n)`
-/

namespace A016380.P15179502524903598652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016406 (A004396 n).toNat : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016380.P15179502524903598652

/-! ## A016380.P8841883079258866150

`A016406(A002264(Δ[n²]))*A033999(n)`
-/

namespace A016380.P8841883079258866150
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016406 (A002264 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat * A033999 n

end

end A016380.P8841883079258866150

/-! ## A016380.P4044544675436290374

`A016406(A002264(Δ[n²]))*A157128(n)`
-/

namespace A016380.P4044544675436290374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016406 (A002264 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat * A157128 n

end

end A016380.P4044544675436290374

/-!
# A016381: 319th cyclotomic polynomial.

The programs for A016381, there is no canonical definition to state claims against.
-/

/-! ## A016381.P16994913899817806661

`Δ[val(A038127(A038124(n+1)), 7)]`
-/

namespace A016381.P16994913899817806661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A038127 (A038124 (n + 1)).toNat).toNat 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016381.P16994913899817806661

/-! ## A016381.P3260896285852223834

`Δ[gcd(A243078(n+1), A374629(2*(n+1)))]`
-/

namespace A016381.P3260896285852223834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A243078 (n + 1)) (A374629 (2 * (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016381.P3260896285852223834

/-! ## A016381.P1848020557759305332

`Δ[A025456(A073254(3*n+1)*A073254(n))]`
-/

namespace A016381.P1848020557759305332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025456 (A073254 (3 * n + 1) * A073254 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016381.P1848020557759305332

/-! ## A016381.P4804443763631867137

`Δ[A165430(p?[A008808(n)])]`
-/

namespace A016381.P4804443763631867137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008808 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165430 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016381.P4804443763631867137

/-! ## A016381.P15986817765526149606

`Δ[char[A133263(A182797(3*n+4))]]`
-/

namespace A016381.P15986817765526149606
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133263 (A182797 (3 * n + 4)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016381.P15986817765526149606

/-!
# A016382: 322nd cyclotomic polynomial.

The programs for A016382, there is no canonical definition to state claims against.
-/

/-! ## A016382.P6208048102477034735

`(-1)^n*A016341(n)`
-/

namespace A016382.P6208048102477034735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016341 n

end

end A016382.P6208048102477034735

/-! ## A016382.P6148613088113708848

`A016341(n)*A033999(n)`
-/

namespace A016382.P6148613088113708848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A033999 n

end

end A016382.P6148613088113708848

/-! ## A016382.P16048579233013841193

`round(A016341(n)/A280193(n))`
-/

namespace A016382.P16048579233013841193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016341 n : ℚ) / (A280193 n : ℚ))

end

end A016382.P16048579233013841193

/-! ## A016382.P4116717181457780124

`round(A016341(n)/A280560(n))`
-/

namespace A016382.P4116717181457780124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016341 n : ℚ) / (A280560 n : ℚ))

end

end A016382.P4116717181457780124

/-! ## A016382.P4642697685869076628

`A016341(n)*A130595(∑[n])`
-/

namespace A016382.P4642697685869076628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A130595 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016382.P4642697685869076628

/-! ## A016382.P16415143446760263467

`A016341(n)*A062157(n+1)`
-/

namespace A016382.P16415143446760263467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A062157 (n + 1)

end

end A016382.P16415143446760263467

/-! ## A016382.P3112745844254864038

`A016341(n)/A033999(n+2)`
-/

namespace A016382.P3112745844254864038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016341 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016382.P3112745844254864038

/-! ## A016382.P12772179975619299480

`A016341(n)*A056594(2*n)`
-/

namespace A016382.P12772179975619299480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A056594 (2 * n)

end

end A016382.P12772179975619299480

/-! ## A016382.P7287626006402174817

`A016341(n)*A087960(2*n)`
-/

namespace A016382.P7287626006402174817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A087960 (2 * n)

end

end A016382.P7287626006402174817

/-! ## A016382.P9708675230311026707

`A016341(n)*A081729(3*n)`
-/

namespace A016382.P9708675230311026707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A081729 (3 * n)

end

end A016382.P9708675230311026707

/-! ## A016382.P18254114712688912694

`A016341(n)/(A004442(n)-n)`
-/

namespace A016382.P18254114712688912694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016341 n : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A016382.P18254114712688912694

/-! ## A016382.P2966748888417212155

`A016341(n)*A034947(2*n+1)`
-/

namespace A016382.P2966748888417212155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A034947 (2 * n + 1)

end

end A016382.P2966748888417212155

/-! ## A016382.P9248792294037180317

`-(A016341(n)/(-1)^A020639(n+1))`
-/

namespace A016382.P9248792294037180317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A016341 n : ℚ) / (-1 : ℚ) ^ (A020639 (n + 1) : ℤ))

end

end A016382.P9248792294037180317

/-! ## A016382.P3252525727580623615

`A010892(A016789(n)-A016341(n))`
-/

namespace A016382.P3252525727580623615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016341 n).toNat

end

end A016382.P3252525727580623615

/-! ## A016382.P6902437061561647655

`A056594(A005408(n)-A016341(n))`
-/

namespace A016382.P6902437061561647655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016341 n).toNat

end

end A016382.P6902437061561647655

/-! ## A016382.P7617185977308433275

`A016341(n)*A165202(A008585(n))`
-/

namespace A016382.P7617185977308433275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016341 n * A165202 (A008585 n).toNat

end

end A016382.P7617185977308433275

/-!
# A016383: 323rd cyclotomic polynomial.

The programs for A016383, there is no canonical definition to state claims against.
-/

/-! ## A016383.P2616450277829014893

`Δ[A277156(record[A195019(n+1)²])]`
-/

namespace A016383.P2616450277829014893
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195019 (n + 1) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277156 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016383.P2616450277829014893

/-! ## A016383.P12244285524414597000

`or(A014020(A024656(n)), A014028(n))`
-/

namespace A016383.P12244285524414597000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014020 (A024656 n).toNat) (A014028 n)

end

end A016383.P12244285524414597000

/-! ## A016383.P14972994856873814749

`Δ[val(A322679(n+1), A016825(n)+3)]`
-/

namespace A016383.P14972994856873814749
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A322679 (n + 1)).toNat (A016825 n + 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016383.P14972994856873814749

/-! ## A016383.P14156859154539845075

`or(A014026(A051871(n)), A014028(n))`
-/

namespace A016383.P14156859154539845075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014026 (A051871 n).toNat) (A014028 n)

end

end A016383.P14156859154539845075

/-!
# A016384: 329th cyclotomic polynomial.

The programs for A016384, there is no canonical definition to state claims against.
-/

/-! ## A016384.P6367617216161823778

`A016407(n+14)+A000038(A037027(n))`
-/

namespace A016384.P6367617216161823778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016407 (n + 14) + A000038 (A037027 n).toNat

end

end A016384.P6367617216161823778

/-! ## A016384.P12432343805188452564

`A016407(n+14)+A000007(A037027(n)+1)`
-/

namespace A016384.P12432343805188452564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016407 (n + 14) + A000007 (A037027 n + 1).toNat

end

end A016384.P12432343805188452564

/-! ## A016384.P12725807449341670309

`A016407(n+14)*A083235(A037027(n)+1)`
-/

namespace A016384.P12725807449341670309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016407 (n + 14) * A083235 (A037027 n + 1).toNat

end

end A016384.P12725807449341670309

/-! ## A016384.P3377407546546929767

`A016407(n+14)^A035789(A037027(n)+1)`
-/

namespace A016384.P3377407546546929767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016407 (n + 14) : ℚ) ^ (A035789 (A037027 n + 1).toNat : ℤ)

end

end A016384.P3377407546546929767

/-! ## A016384.P17141527388714616095

`A016407(n+14)^A005408(A331132(n+1))`
-/

namespace A016384.P17141527388714616095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016407 (n + 14) : ℚ) ^ (A005408 (A331132 (n + 1)).toNat : ℤ)

end

end A016384.P17141527388714616095

/-! ## A016384.P10150342066370754717

`A016332(A028898(n))^A000290(A275681(3*n+2))`
-/

namespace A016384.P10150342066370754717
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016332 (A028898 n).toNat : ℚ) ^ (A000290 (A275681 (3 * n + 2)).toNat : ℤ)

end

end A016384.P10150342066370754717

/-! ## A016384.P15377454821539817025

`A016407(n+14)^A020639(A032917(n+1))`
-/

namespace A016384.P15377454821539817025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016407 (n + 14) : ℚ) ^ (A020639 (A032917 (n + 1)).toNat : ℤ)

end

end A016384.P15377454821539817025

/-!
# A016385: 330th cyclotomic polynomial.

The programs for A016385, there is no canonical definition to state claims against.
-/

/-! ## A016385.P12371985593145994755

`(-1)^n*A016342(n)`
-/

namespace A016385.P12371985593145994755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016342 n

end

end A016385.P12371985593145994755

/-! ## A016385.P13829231975549286758

`(-1)^n*A016424(3*n)`
-/

namespace A016385.P13829231975549286758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016424 (3 * n)

end

end A016385.P13829231975549286758

/-! ## A016385.P75649530041041088

`A016342(round(acot(n)+n))/(-1)^n`
-/

namespace A016385.P75649530041041088
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016342 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016385.P75649530041041088

/-! ## A016385.P11422536288297836478

`A016342(round(sqrt(n²+1)))/(-1)^n`
-/

namespace A016385.P11422536288297836478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016342 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat : ℚ) / ((-1) ^ n : ℚ)

end

end A016385.P11422536288297836478

/-! ## A016385.P3636542858810514550

`A016342(n)*A033999(n)`
-/

namespace A016385.P3636542858810514550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016342 n * A033999 n

end

end A016385.P3636542858810514550

/-! ## A016385.P3492474413107305115

`-(A016342(n)/(-1)^A020639(n+1))`
-/

namespace A016385.P3492474413107305115
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A016342 n : ℚ) / (-1 : ℚ) ^ (A020639 (n + 1) : ℤ))

end

end A016385.P3492474413107305115

/-! ## A016385.P13680190497572926041

`A016424(A008585(n))*A033999(n)`
-/

namespace A016385.P13680190497572926041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016424 (A008585 n).toNat * A033999 n

end

end A016385.P13680190497572926041

/-!
# A016386: 340th cyclotomic polynomial.

The programs for A016386, there is no canonical definition to state claims against.
-/

/-! ## A016386.P16593271862867830295

`log2(gcd(2, n))*A016344(floor(n/2))`
-/

namespace A016386.P16593271862867830295
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ) * (A016344 ⌊(n : ℚ) / 2⌋.toNat : ℝ)

end

end A016386.P16593271862867830295

/-! ## A016386.P9836194822980350026

`char[2*n]*A016344(∑[and(1, n)])`
-/

namespace A016386.P9836194822980350026
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016344 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A016386.P9836194822980350026

/-! ## A016386.P10041589161702098187

`A016344(ceil(C(or(1, n), n)/2)-(-1)^n)`
-/

namespace A016386.P10041589161702098187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016344 (⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉ - (-1) ^ n).toNat

end

end A016386.P10041589161702098187

/-! ## A016386.P14134430575378783561

`A016344(A004525(n))%gcd(2, n)`
-/

namespace A016386.P14134430575378783561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016344 (A004525 n).toNat) (Nat.gcd 2 n : ℤ)

end

end A016386.P14134430575378783561

/-! ## A016386.P10894425986650276353

`char[2*n]*A016344(A004526(n))`
-/

namespace A016386.P10894425986650276353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016344 (A004526 n).toNat

end

end A016386.P10894425986650276353

/-! ## A016386.P17979489845147945790

`char[2*n]*A016344(A110654(n))`
-/

namespace A016386.P17979489845147945790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016344 (A110654 n).toNat

end

end A016386.P17979489845147945790

/-! ## A016386.P13303675666129096730

`char[2*n]*A016344(A142150(n))`
-/

namespace A016386.P13303675666129096730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016344 (A142150 n).toNat

end

end A016386.P13303675666129096730

/-! ## A016386.P7447768943739273454

`A016344(∑[and(1, n)])*A059841(n)`
-/

namespace A016386.P7447768943739273454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016344 (∑ j ∈ Finset.range (n + 1), f1 j) * A059841 n

end

end A016386.P7447768943739273454

/-! ## A016386.P16429794040357266509

`A016344(A142150(n))-A000035(n)`
-/

namespace A016386.P16429794040357266509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016344 (A142150 n).toNat - A000035 n

end

end A016386.P16429794040357266509

/-! ## A016386.P15486294350012617358

`A011644(A004525(n))*A056594(n)`
-/

namespace A016386.P15486294350012617358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011644 (A004525 n).toNat * A056594 n

end

end A016386.P15486294350012617358

/-! ## A016386.P2360269566403578035

`A016344(A004525(n))*A059841(n)`
-/

namespace A016386.P2360269566403578035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016344 (A004525 n).toNat * A059841 n

end

end A016386.P2360269566403578035

/-! ## A016386.P12772310180697454050

`A016344(A004526(n))*A059841(n)`
-/

namespace A016386.P12772310180697454050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016344 (A004526 n).toNat * A059841 n

end

end A016386.P12772310180697454050

/-! ## A016386.P4172436982838662167

`A016344(A004525(n))%A010131(n)`
-/

namespace A016386.P4172436982838662167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016344 (A004525 n).toNat) (A010131 n)

end

end A016386.P4172436982838662167

/-! ## A016386.P9520114648517989143

`A016344(A004526(n))%A010131(n)`
-/

namespace A016386.P9520114648517989143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016344 (A004526 n).toNat) (A010131 n)

end

end A016386.P9520114648517989143

/-! ## A016386.P3639424700105700393

`round(A016344(A004525(n))/A020639(n+2))`
-/

namespace A016386.P3639424700105700393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016344 (A004525 n).toNat : ℚ) / (A020639 (n + 2) : ℚ))

end

end A016386.P3639424700105700393

/-!
# A016387: 341st cyclotomic polynomial.

The programs for A016387, there is no canonical definition to state claims against.
-/

/-! ## A016387.P14493806126156702660

`A016420(record[n%A305837(n)])`
-/

namespace A016387.P14493806126156702660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A305837 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016420 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A016387.P14493806126156702660

/-! ## A016387.P4336333051344856490

`Δ[A185284(n)^A110726(n)]`
-/

namespace A016387.P4336333051344856490
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A185284 n : ℚ) ^ (A110726 (n + 10) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016387.P4336333051344856490

/-!
# A016389: 350th cyclotomic polynomial.

The programs for A016389, there is no canonical definition to state claims against.
-/

/-! ## A016389.P11338203536090936102

`(-1)^n*A016346(n)`
-/

namespace A016389.P11338203536090936102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016346 n

end

end A016389.P11338203536090936102

/-! ## A016389.P11621750829889733456

`A016346(n)*A016379(n)`
-/

namespace A016389.P11621750829889733456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016346 n * A016379 n

end

end A016389.P11621750829889733456

/-! ## A016389.P8643665471943088216

`A016346(n)*A033999(n)`
-/

namespace A016389.P8643665471943088216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016346 n * A033999 n

end

end A016389.P8643665471943088216

/-! ## A016389.P15665859201194038718

`A016346(n)*A081729(n)`
-/

namespace A016389.P15665859201194038718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016346 n * A081729 n

end

end A016389.P15665859201194038718

/-! ## A016389.P17367980534983993190

`A016371(A057354(Δ[n²]))`
-/

namespace A016389.P17367980534983993190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016371 (A057354 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat).toNat

end

end A016389.P17367980534983993190

/-! ## A016389.P222180796264450270

`A016346(n)*A130595(∑[n])`
-/

namespace A016389.P222180796264450270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016346 n * A130595 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016389.P222180796264450270

/-! ## A016389.P11607713541427760620

`A016346(n)/A009001(2*n)`
-/

namespace A016389.P11607713541427760620
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016346 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016389.P11607713541427760620

/-! ## A016389.P12873948297896666455

`A016346(n)/A010892(3*n)`
-/

namespace A016389.P12873948297896666455
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016346 n : ℚ) / (A010892 (3 * n) : ℚ)

end

end A016389.P12873948297896666455

/-! ## A016389.P6174625106489401633

`A016346(n)/(A004442(n)-n)`
-/

namespace A016389.P6174625106489401633
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016346 n : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A016389.P6174625106489401633

/-!
# A016391: 364th cyclotomic polynomial.

The programs for A016391, there is no canonical definition to state claims against.
-/

/-! ## A016391.P4804729639874877753

`A016348(gcd(2*n, ceil((n-1)/gcd(2, n))))`
-/

namespace A016391.P4804729639874877753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (Int.gcd (2 * n : ℤ) ⌈((n : ℤ) - 1 : ℚ) / (Nat.gcd 2 n : ℚ)⌉)

end

end A016391.P4804729639874877753

/-! ## A016391.P15080655312595884357

`A016348(A142150(n))-n%2`
-/

namespace A016391.P15080655312595884357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A142150 n).toNat - ((n % 2 : ℕ) : ℤ)

end

end A016391.P15080655312595884357

/-! ## A016391.P8537673727617286704

`A016348(A065033(n))%gcd(2, n)`
-/

namespace A016391.P8537673727617286704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016348 (A065033 n).toNat) (Nat.gcd 2 n : ℤ)

end

end A016391.P8537673727617286704

/-! ## A016391.P5069835248298778184

`char[2*n]*A016348(A110654(n))`
-/

namespace A016391.P5069835248298778184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016348 (A110654 n).toNat

end

end A016391.P5069835248298778184

/-! ## A016391.P1453457138683279745

`A016348(A142150(n))-A000035(n)`
-/

namespace A016391.P1453457138683279745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A142150 n).toNat - A000035 n

end

end A016391.P1453457138683279745

/-! ## A016391.P5827672752184450267

`A016348(A004526(n))*A059841(n)`
-/

namespace A016391.P5827672752184450267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A004526 n).toNat * A059841 n

end

end A016391.P5827672752184450267

/-! ## A016391.P17184255052333599404

`A016348(A142150(n))-log2(A000034(n))`
-/

namespace A016391.P17184255052333599404
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A016348 (A142150 n).toNat : ℝ) - Real.logb 2 (A000034 n : ℝ)

end

end A016391.P17184255052333599404

/-! ## A016391.P9754534077272404328

`A016348(∑[A000035(n)])*A059841(n)`
-/

namespace A016391.P9754534077272404328
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A059841 n

end

end A016391.P9754534077272404328

/-! ## A016391.P15434516400677334651

`A016348(A142150(n))-Δ[A004526(n)]`
-/

namespace A016391.P15434516400677334651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A142150 n).toNat - (f1 (n + 1) - f1 n)

end

end A016391.P15434516400677334651

/-! ## A016391.P4178339315057786832

`A016348(A142150(n))-Δ[A008619(n)]`
-/

namespace A016391.P4178339315057786832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A142150 n).toNat - (f1 (n + 1) - f1 n)

end

end A016391.P4178339315057786832

/-! ## A016391.P5148906789740728102

`A016348(A142150(n))-char[A005408(n)]`
-/

namespace A016391.P5148906789740728102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016348 (A142150 n).toNat - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A016391.P5148906789740728102

/-! ## A016391.P1856989696306229989

`A000035(n+1)*A016348(A142150(n))`
-/

namespace A016391.P1856989696306229989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) * A016348 (A142150 n).toNat

end

end A016391.P1856989696306229989

/-!
# A016392: 370th cyclotomic polynomial.

The programs for A016392, there is no canonical definition to state claims against.
-/

/-! ## A016392.P17161236157393025503

`(-1)^n*A016349(n)`
-/

namespace A016392.P17161236157393025503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016349 n

end

end A016392.P17161236157393025503

/-! ## A016392.P6539108935531063160

`A016349(n)*A033999(n)`
-/

namespace A016392.P6539108935531063160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016349 n * A033999 n

end

end A016392.P6539108935531063160

/-! ## A016392.P46653629819025342

`round(A016349(n)/A131556(n))`
-/

namespace A016392.P46653629819025342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016349 n : ℚ) / (A131556 n : ℚ))

end

end A016392.P46653629819025342

/-! ## A016392.P4709537469373212649

`round(A016349(n)/A131714(n))`
-/

namespace A016392.P4709537469373212649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016349 n : ℚ) / (A131714 n : ℚ))

end

end A016392.P4709537469373212649

/-! ## A016392.P9265824067214294778

`round(A016349(n)/A280193(n))`
-/

namespace A016392.P9265824067214294778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016349 n : ℚ) / (A280193 n : ℚ))

end

end A016392.P9265824067214294778

/-! ## A016392.P13701001854851691062

`A016349(n)/A033999(n+2)`
-/

namespace A016392.P13701001854851691062
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016349 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A016392.P13701001854851691062

/-! ## A016392.P2754792046763545884

`A016349(n)/(A004442(n)-n)`
-/

namespace A016392.P2754792046763545884
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016349 n : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A016392.P2754792046763545884

/-! ## A016392.P2109012627323253943

`A016349(n)*A034947(2*n+1)`
-/

namespace A016392.P2109012627323253943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016349 n * A034947 (2 * n + 1)

end

end A016392.P2109012627323253943

/-! ## A016392.P1187172383809763497

`A010892(A016789(n)-A016349(n))`
-/

namespace A016392.P1187172383809763497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (A016789 n - A016349 n).toNat

end

end A016392.P1187172383809763497

/-! ## A016392.P13618276702338567673

`A016349(n)/A016349(Δ[A004526(n)])`
-/

namespace A016392.P13618276702338567673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016349 n : ℚ) / (A016349 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A016392.P13618276702338567673

/-! ## A016392.P17369221471698278064

`A016349(n)/A016349(Δ[A008619(n)])`
-/

namespace A016392.P17369221471698278064
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016349 n : ℚ) / (A016349 (f1 (n + 1) - f1 n).toNat : ℚ)

end

end A016392.P17369221471698278064

/-!
# A016394: 374th cyclotomic polynomial.

The programs for A016394, there is no canonical definition to state claims against.
-/

/-! ## A016394.P16737239999003290926

`(-1)^n*A016351(n)`
-/

namespace A016394.P16737239999003290926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016351 n

end

end A016394.P16737239999003290926

/-! ## A016394.P8945884783561228642

`A016351(n)*A033999(n)`
-/

namespace A016394.P8945884783561228642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016351 n * A033999 n

end

end A016394.P8945884783561228642

/-! ## A016394.P8302723677745739439

`round(A016351(n)/A280193(n))`
-/

namespace A016394.P8302723677745739439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016351 n : ℚ) / (A280193 n : ℚ))

end

end A016394.P8302723677745739439

/-! ## A016394.P17906813753177072734

`round(A016351(n)/A280560(n))`
-/

namespace A016394.P17906813753177072734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A016351 n : ℚ) / (A280560 n : ℚ))

end

end A016394.P17906813753177072734

/-! ## A016394.P18244344952300651817

`A016351(n)*A056594(2*n)`
-/

namespace A016394.P18244344952300651817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016351 n * A056594 (2 * n)

end

end A016394.P18244344952300651817

/-! ## A016394.P7302322403447389099

`A016351(n)/A009001(2*n)`
-/

namespace A016394.P7302322403447389099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016351 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A016394.P7302322403447389099

/-! ## A016394.P11435781312224549512

`A016351(n)/(A004442(n)-n)`
-/

namespace A016394.P11435781312224549512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016351 n : ℚ) / (A004442 n - (n : ℤ) : ℚ)

end

end A016394.P11435781312224549512

/-! ## A016394.P1875979220389037173

`(Δ[A020639(n+4)]*A016351(n))%2`
-/

namespace A016394.P1875979220389037173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((f1 (n + 1) - f1 n) * A016351 n) 2

end

end A016394.P1875979220389037173

/-! ## A016394.P13970012269834510600

`-(A016351(n)/(-1)^A020639(n+1))`
-/

namespace A016394.P13970012269834510600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((A016351 n : ℚ) / (-1 : ℚ) ^ (A020639 (n + 1) : ℤ))

end

end A016394.P13970012269834510600

/-! ## A016394.P9826233442314575956

`A056594(A005408(n)-A016351(n))`
-/

namespace A016394.P9826233442314575956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A005408 n - A016351 n).toNat

end

end A016394.P9826233442314575956

/-!
# A016395: 377th cyclotomic polynomial.

The programs for A016395, there is no canonical definition to state claims against.
-/

/-! ## A016395.P13424186349058316270

`Δ[val(A090223(A050967(n+1)), 10)]`
-/

namespace A016395.P13424186349058316270
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A090223 (A050967 (n + 1)).toNat).toNat 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016395.P13424186349058316270

/-! ## A016395.P13626617294844221280

`Δ[A160094(A090223(A050967(n+1)))]`
-/

namespace A016395.P13626617294844221280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160094 (A090223 (A050967 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016395.P13626617294844221280

/-! ## A016395.P4869262721130136773

`or(A014022(A051867(n)), A014038(n))`
-/

namespace A016395.P4869262721130136773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014022 (A051867 n).toNat) (A014038 n)

end

end A016395.P4869262721130136773

/-! ## A016395.P4228907142737475085

`Δ[A063438((n+10)*A072473(n+1)+5)]`
-/

namespace A016395.P4228907142737475085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063438 ((n + 10 : ℤ) * A072473 (n + 1) + 5).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016395.P4228907142737475085

/-! ## A016395.P5289817817728797598

`A016420(n)-A016420(A387385(2*(n+2)))`
-/

namespace A016395.P5289817817728797598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016420 n - A016420 (A387385 (2 * (n + 2))).toNat

end

end A016395.P5289817817728797598

/-!
# A016396: 380th cyclotomic polynomial.

The programs for A016396, there is no canonical definition to state claims against.
-/

/-! ## A016396.P7718836511650861701

`A016352(floor(n/2))%gcd(2, n)`
-/

namespace A016396.P7718836511650861701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016352 ⌊(n : ℚ) / 2⌋.toNat) (Nat.gcd 2 n : ℤ)

end

end A016396.P7718836511650861701

/-! ## A016396.P13765672076519530157

`A016352(gcd(2*n, A001281(n)))`
-/

namespace A016396.P13765672076519530157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016352 (Int.gcd (2 * n : ℤ) (A001281 n))

end

end A016396.P13765672076519530157

/-! ## A016396.P13052581481193575104

`char[2*n]*A016352(A025480(n))`
-/

namespace A016396.P13052581481193575104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016352 (A025480 n).toNat

end

end A016396.P13052581481193575104

/-! ## A016396.P9394577713421653161

`char[2*n]*A016352(A065033(n))`
-/

namespace A016396.P9394577713421653161
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016352 (A065033 n).toNat

end

end A016396.P9394577713421653161

/-! ## A016396.P9718527520199954631

`char[2*n]*A016352(A110654(n))`
-/

namespace A016396.P9718527520199954631
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016352 (A110654 n).toNat

end

end A016396.P9718527520199954631

/-! ## A016396.P16138023155262518498

`char[2*n]*A016352(∑[A000035(n)])`
-/

namespace A016396.P16138023155262518498
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) * A016352 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

end

end A016396.P16138023155262518498

/-! ## A016396.P8278741903226172330

`A011647(A004525(n))*A056594(n)`
-/

namespace A016396.P8278741903226172330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011647 (A004525 n).toNat * A056594 n

end

end A016396.P8278741903226172330

/-! ## A016396.P15013258820089244307

`A016352(A004525(n))*A059841(n)`
-/

namespace A016396.P15013258820089244307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016352 (A004525 n).toNat * A059841 n

end

end A016396.P15013258820089244307

/-! ## A016396.P4234620159653655450

`A011647(A025480(n))*A056594(n)`
-/

namespace A016396.P4234620159653655450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011647 (A025480 n).toNat * A056594 n

end

end A016396.P4234620159653655450

/-! ## A016396.P17655996291687876517

`A016352(A025480(n))*A059841(n)`
-/

namespace A016396.P17655996291687876517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016352 (A025480 n).toNat * A059841 n

end

end A016396.P17655996291687876517

/-! ## A016396.P5853429901661204986

`A016352(A004525(n))%A040011(n)`
-/

namespace A016396.P5853429901661204986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016352 (A004525 n).toNat) (A040011 n)

end

end A016396.P5853429901661204986

/-! ## A016396.P6982594191100245516

`A016352(A065033(n))%A040011(n)`
-/

namespace A016396.P6982594191100245516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016352 (A065033 n).toNat) (A040011 n)

end

end A016396.P6982594191100245516

/-! ## A016396.P9214159455083766664

`A016352(∑[A000035(n)])*A059841(n)`
-/

namespace A016396.P9214159455083766664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016352 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A059841 n

end

end A016396.P9214159455083766664

/-! ## A016396.P12509822028752297814

`A000035(n+1)*A016352(A004525(n))`
-/

namespace A016396.P12509822028752297814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (n + 1) * A016352 (A004525 n).toNat

end

end A016396.P12509822028752297814

/-! ## A016396.P16945000177744975402

`(1-A000035(n))*A016352(A004525(n))`
-/

namespace A016396.P16945000177744975402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A000035 n) * A016352 (A004525 n).toNat

end

end A016396.P16945000177744975402

/-!
# A016398: 390th cyclotomic polynomial.

The programs for A016398, there is no canonical definition to state claims against.
-/

/-! ## A016398.P2662127238265265497

`(-1)^n*A016353(n)`
-/

namespace A016398.P2662127238265265497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A016353 n

end

end A016398.P2662127238265265497

/-! ## A016398.P7499004349607797739

`A016353(n)*A033999(n)`
-/

namespace A016398.P7499004349607797739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016353 n * A033999 n

end

end A016398.P7499004349607797739

/-! ## A016398.P16704127708754805466

`A016353(n)/∑[A280560(n)]`
-/

namespace A016398.P16704127708754805466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016353 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A016398.P16704127708754805466

/-! ## A016398.P14017095113789958506

`A016353(n)*A057077(2*n)`
-/

namespace A016398.P14017095113789958506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016353 n * A057077 (2 * n)

end

end A016398.P14017095113789958506

/-! ## A016398.P11517112609479283183

`A016353(n)/A033999(n+4)`
-/

namespace A016398.P11517112609479283183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016353 n : ℚ) / (A033999 (n + 4) : ℚ)

end

end A016398.P11517112609479283183

/-! ## A016398.P16824211945518229913

`A016353(n)*A326143(∑[A280560(n)]+3)`
-/

namespace A016398.P16824211945518229913
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016353 n * A326143 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat

end

end A016398.P16824211945518229913

/-!
# A016399: 391st cyclotomic polynomial.

The programs for A016399, there is no canonical definition to state claims against.
-/

/-! ## A016399.P6463718602625198783

`Δ[A010051(A261437(n+1)+A140890(n+1))]`
-/

namespace A016399.P6463718602625198783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A261437 (n + 1) + A140890 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016399.P6463718602625198783

/-! ## A016399.P7155995164553251854

`or(A014020(A024656(n)), A014032(n))`
-/

namespace A016399.P7155995164553251854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014020 (A024656 n).toNat) (A014032 n)

end

end A016399.P7155995164553251854

/-! ## A016399.P14535692867484934223

`Δ[A401058(Δ[A133962(n+1)])]`
-/

namespace A016399.P14535692867484934223
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133962 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401058 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016399.P14535692867484934223

/-! ## A016399.P5836857531026525809

`or(A014026(A051871(n)), A014032(n))`
-/

namespace A016399.P5836857531026525809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A014026 (A051871 n).toNat) (A014032 n)

end

end A016399.P5836857531026525809

/-! ## A016399.P543670914244009716

`Δ[A262693(A318849(n+1)+A061339(n))]`
-/

namespace A016399.P543670914244009716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262693 (A318849 (n + 1) + A061339 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016399.P543670914244009716

