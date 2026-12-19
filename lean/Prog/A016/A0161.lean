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
import Seq.B000.C024
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A016100: Inverse of 2091st cyclotomic polynomial.

The programs for A016100, there is no canonical definition to state claims against.
-/

/-! ## A016100.P15664296173026528750

`A016202(n)%A282535(n+4)`
-/

namespace A016100.P15664296173026528750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016202 n) (A282535 (n + 4))

end

end A016100.P15664296173026528750

/-! ## A016100.P11973932188594609604

`A016202(n)%A260651(n+2)`
-/

namespace A016100.P11973932188594609604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A016202 n) (A260651 (n + 2))

end

end A016100.P11973932188594609604

/-!
# A016101: (n! - n)/2 for even n.

The programs for A016101, there is no canonical definition to state claims against.
-/

/-! ## A016101.P16233738585818617177

`(n+1)*(Δ[n²]!-1)`
-/

namespace A016101.P16233738585818617177
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * ((Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ) - 1)

end

end A016101.P16233738585818617177

/-! ## A016101.P14090710612117091773

`lcm(n+1, 1-Δ[n²]!)`
-/

namespace A016101.P14090710612117091773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (1 - (Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℤ))

end

end A016101.P14090710612117091773

/-! ## A016101.P11869771308962319800

`((2*n+1)!-1)*(n+1)`
-/

namespace A016101.P11869771308962319800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.factorial (2 * n + 1) : ℤ) - 1) * (n + 1 : ℤ)

end

end A016101.P11869771308962319800

/-! ## A016101.P16249918011233376758

`(n+1)*xor(-1, -(2*n+1)!)`
-/

namespace A016101.P16249918011233376758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.xor (-1) (-(Nat.factorial (2 * n + 1) : ℤ))

end

end A016101.P16249918011233376758

/-! ## A016101.P4252389403253849040

`record[-(n*a(n-1))]-(n+1)` with `a(0)=1, a(1)=0, a(2)=1`
-/

namespace A016101.P4252389403253849040
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1] fun n f1 =>
  -((n : ℤ) * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (n + 1 : ℤ)

end

end A016101.P4252389403253849040

/-!
# A016102: Inverse of 2093rd cyclotomic polynomial.

The programs for A016102, there is no canonical definition to state claims against.
-/

/-! ## A016102.P9455258586252947830

`Δ[A025441(Δ[A167887(2*(n+3))])]`
-/

namespace A016102.P9455258586252947830
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167887 (2 * (n + 3))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025441 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016102.P9455258586252947830

/-! ## A016102.P15906142327147530434

`A016377(A024661(n))`
-/

namespace A016102.P15906142327147530434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016377 (A024661 n).toNat

end

end A016102.P15906142327147530434

/-! ## A016102.P13290982939656834305

`Δ[A001822(A092789(n+1)²)]`
-/

namespace A016102.P13290982939656834305
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001822 (A092789 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016102.P13290982939656834305

/-! ## A016102.P12811027534846149846

`Δ[val(A241445(A311686(n+2)), 4)]`
-/

namespace A016102.P12811027534846149846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A241445 (A311686 (n + 2)).toNat).toNat 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A016102.P12811027534846149846

/-!
# A016103: Expansion of 1/((1-4x)(1-5x)(1-6x)).

The programs for A016103, the canonical program `A016103.P5976294777569307564` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016103 has offset 0).

The definition of A016103 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+74x^2-120x^3))` (program `A016103.P5976294777569307564`, by `A016103.P5976294777569307564.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016103.P5976294777569307564

`ogf(1/(1-15x+74x^2-120x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016103

/-- `ogf(1/(1-15x+74x^2-120x^3))` -/
def P5976294777569307564.Spec : Prop :=
  ∀ n, P5976294777569307564.a n = A016103 n

theorem P5976294777569307564.correct : P5976294777569307564.Spec := by
  intro n
  simp only [A016103]

end A016103

/-! ## A016103.P16218402845199427653

`15*a(n-1)-74*a(n-2)+120*a(n-3)` with `a(0)=1, a(1)=15, a(2)=151`
-/

namespace A016103.P16218402845199427653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15, 151] fun n a =>
  15 * a (n - 1) - 74 * a (n - 2) + 120 * a (n - 3)

end

end A016103.P16218402845199427653

namespace A016103

/-- `15*a(n-1)-74*a(n-2)+120*a(n-3)` -/
def P16218402845199427653.Spec : Prop :=
  ∀ n, P16218402845199427653.a n = A016103 n

/-- Found by the tactic `generating_function`. -/
theorem P16218402845199427653.correct : P16218402845199427653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016103, Nat.add_sub_cancel, A016103.P16218402845199427653.a, A016103.P5976294777569307564.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016103

/-! ## A016103.P13101709607438952627

`2^(3+2*n)+2^(1+n)*3^(2+n)-5^(2+n)`
-/

namespace A016103.P13101709607438952627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (3 + 2 * n) + 2 ^ (1 + n) * 3 ^ (2 + n) : ℤ) - (5 ^ (2 + n) : ℤ)

end

end A016103.P13101709607438952627

namespace A016103

/-- `2^(3+2*n)+2^(1+n)*3^(2+n)-5^(2+n)` -/
def P13101709607438952627.Spec : Prop :=
  ∀ n, P13101709607438952627.a n = A016103 n

/-- Found by the tactic `generating_function`. -/
theorem P13101709607438952627.correct : P13101709607438952627.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016103, Nat.add_sub_cancel, A016103.P13101709607438952627.a, A016103.P5976294777569307564.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016103

/-! ## A016103.P3550813233498578466

`∑{#}[floor(n/2), 5^(n-2*#)*C(n+2, n-2*#)]`
-/

namespace A016103.P3550813233498578466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (5 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ) * (Nat.choose (n + 2) ((n : ℤ) - (2 * k : ℤ)).toNat : ℚ)

end

end A016103.P3550813233498578466

namespace A016103

/-- `∑{#}[floor(n/2), 5^(n-2*#)*C(n+2, n-2*#)]` -/
def P3550813233498578466.Spec : Prop :=
  ∀ n, P3550813233498578466.a n = (A016103 n : ℚ)

end A016103

/-! ## A016103.P7976805252295898092

`A245020(2+n)/2`
-/

namespace A016103.P7976805252295898092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A245020 (2 + n) : ℚ) / 2

end

end A016103.P7976805252295898092

namespace A016103

/-- `A245020(2+n)/2` -/
def P7976805252295898092.Spec : Prop :=
  ∀ n, P7976805252295898092.a n = (A016103 n : ℚ)

end A016103

/-! ## A016103.P14534043933101569182

`Δ[A016222(n)-A016218(n)]`
-/

namespace A016103.P14534043933101569182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016222 n - A016218 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016103.P14534043933101569182

namespace A016103

/-- `Δ[A016222(n)-A016218(n)]` -/
def P14534043933101569182.Spec : Prop :=
  ∀ n, P14534043933101569182.a n = A016103 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14534043933101569182.correct : P14534043933101569182.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016103, Nat.add_sub_cancel, A016103.P14534043933101569182.f1, A016103.P14534043933101569182.a, A016103.P5976294777569307564.a, A016218, A016218.P1662710567458199228.a, A016222, A016222.P9048036607457873513.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 74, -120] [1, -10, 29, -20] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 34, -24] [1, -14, 65, -100] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -10, 29, -20] [1, -15, 74, -120] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 34, -24] [1, -14, 65, -100] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -10, 29, -20] [1, -15, 74, -120] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016103

/-! ## A016103.P690459880660529400

`Δ[A016228(n)-A016222(n)]`
-/

namespace A016103.P690459880660529400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016228 n - A016222 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016103.P690459880660529400

namespace A016103

/-- `Δ[A016228(n)-A016222(n)]` -/
def P690459880660529400.Spec : Prop :=
  ∀ n, P690459880660529400.a n = A016103 n

/-- Found by the tactic `common_recurrence`. -/
theorem P690459880660529400.correct : P690459880660529400.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016103, Nat.add_sub_cancel, A016103.P690459880660529400.f1, A016103.P690459880660529400.a, A016103.P5976294777569307564.a, A016222, A016222.P9048036607457873513.a, A016228, A016228.P16867048909392698774.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 74, -120] [1, -11, 34, -24] [1, -26, 273, -1468, 4196, -5856, 2880] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 41, -30] [1, -14, 64, -96] [1, -26, 273, -1468, 4196, -5856, 2880] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -11, 34, -24] [1, -15, 74, -120] [1, -26, 273, -1468, 4196, -5856, 2880] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -12, 41, -30] [1, -14, 64, -96] [1, -26, 273, -1468, 4196, -5856, 2880] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -11, 34, -24] [1, -15, 74, -120] [1, -26, 273, -1468, 4196, -5856, 2880] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016103

/-! ## A016103.P6265888297286520452

`Δ[(A016228(n)-A016218(n))/2]`
-/

namespace A016103.P6265888297286520452
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016228 n - A016218 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016103.P6265888297286520452

namespace A016103

/-- `Δ[(A016228(n)-A016218(n))/2]` -/
def P6265888297286520452.Spec : Prop :=
  ∀ n, P6265888297286520452.a n = (A016103 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P6265888297286520452.correct : P6265888297286520452.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016103, Nat.add_sub_cancel, A016103.P6265888297286520452.f1, A016103.P6265888297286520452.a, A016103.P5976294777569307564.a, A016218, A016218.P1662710567458199228.a, A016228, A016228.P16867048909392698774.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -15, 74, -120] [1, -10, 29, -20] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -12, 41, -30] [1, -13, 56, -80] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, -10, 29, -20] [1, -15, 74, -120] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -12, 41, -30] [1, -13, 56, -80] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -10, 29, -20] [1, -15, 74, -120] [1, -25, 253, -1315, 3646, -4960, 2400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016103

/-! ## A016103.P12002925883342165852

`A020980(n)/2^n`
-/

namespace A016103.P12002925883342165852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020980 n : ℚ) / (2 ^ n : ℚ)

end

end A016103.P12002925883342165852

namespace A016103

/-- `A020980(n)/2^n` -/
def P12002925883342165852.Spec : Prop :=
  ∀ n, P12002925883342165852.a n = (A016103 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12002925883342165852.correct : P12002925883342165852.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016103] [A016103.P12002925883342165852.a, A016103.P5976294777569307564.a] [A020980, A020980.P9511233741445216713.a]

end A016103

/-! ## A016103.P16508354125768810746

`A143496(A166136(n+1))`
-/

namespace A016103.P16508354125768810746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143496 (A166136 (n + 1)).toNat

end

end A016103.P16508354125768810746

namespace A016103

/-- `A143496(A166136(n+1))` -/
def P16508354125768810746.Spec : Prop :=
  ∀ n, P16508354125768810746.a n = A016103 n

end A016103

/-!
# A016105: Blum integers: numbers of the form p * q where p and q are distinct primes congruent to 3 (mod 4).

The programs for A016105, the canonical program `A016105.P4057351417721320231` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016105 has offset 1).

The definition of A016105 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5074 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016105.P495772957869592175

`A195758(n+1)*A195759(n+1)`
-/

namespace A016105.P495772957869592175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195758 (n + 1) * A195759 (n + 1)

end

end A016105.P495772957869592175

namespace A016105

/-- `A195758(n+1)*A195759(n+1)` -/
def P495772957869592175.Spec : Prop :=
  ∀ n, P495772957869592175.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P7325506725628985900

`filter[A057948(1+n), A008683(#)]`
-/

namespace A016105.P7325506725628985900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008683 (f1 j).toNat = 1) n)

end

end A016105.P7325506725628985900

namespace A016105

/-- `filter[A057948(1+n), A008683(#)]` -/
def P7325506725628985900.Spec : Prop :=
  ∀ n, P7325506725628985900.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P9760176569643272774

`filter[A057948(n+2), A354108(#)]`
-/

namespace A016105.P9760176569643272774
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354108 (f1 j).toNat = 1) n)

end

end A016105.P9760176569643272774

namespace A016105

/-- `filter[A057948(n+2), A354108(#)]` -/
def P9760176569643272774.Spec : Prop :=
  ∀ n, P9760176569643272774.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P1742925752082776

`filter[A057948(n+2), A354353(#)]`
-/

namespace A016105.P1742925752082776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A016105.P1742925752082776

namespace A016105

/-- `filter[A057948(n+2), A354353(#)]` -/
def P1742925752082776.Spec : Prop :=
  ∀ n, P1742925752082776.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P606247404231261810

`filter[A057948(n+2), A354819(#)]`
-/

namespace A016105.P606247404231261810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A016105.P606247404231261810

namespace A016105

/-- `filter[A057948(n+2), A354819(#)]` -/
def P606247404231261810.Spec : Prop :=
  ∀ n, P606247404231261810.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P6555366156836916148

`filter[A057948(n+2), A354927(#)]`
-/

namespace A016105.P6555366156836916148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A016105.P6555366156836916148

namespace A016105

/-- `filter[A057948(n+2), A354927(#)]` -/
def P6555366156836916148.Spec : Prop :=
  ∀ n, P6555366156836916148.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P14518156098155334600

`filter[A057948(n+2), A359156(#)]`
-/

namespace A016105.P14518156098155334600
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359156 (f1 j).toNat = 1) n)

end

end A016105.P14518156098155334600

namespace A016105

/-- `filter[A057948(n+2), A359156(#)]` -/
def P14518156098155334600.Spec : Prop :=
  ∀ n, P14518156098155334600.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P3552646148971309855

`filter[A057948(n+2), A359464(#)]`
-/

namespace A016105.P3552646148971309855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359464 (f1 j).toNat = 1) n)

end

end A016105.P3552646148971309855

namespace A016105

/-- `filter[A057948(n+2), A359464(#)]` -/
def P3552646148971309855.Spec : Prop :=
  ∀ n, P3552646148971309855.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P4057351417721320231

`filter[A176258(n+1), A354927(#)]`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A016105

/-- `filter[A176258(n+1), A354927(#)]` -/
def P4057351417721320231.Spec : Prop :=
  ∀ n, P4057351417721320231.a n = A016105 (n + 1)

theorem P4057351417721320231.correct : P4057351417721320231.Spec := by
  intro n
  simp only [A016105, Nat.add_sub_cancel]

end A016105

/-! ## A016105.P659266219252534951

`filter[A176258(n+1), A374128(#)]`
-/

namespace A016105.P659266219252534951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176258 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374128 (f1 j).toNat = 1) n)

end

end A016105.P659266219252534951

namespace A016105

/-- `filter[A176258(n+1), A374128(#)]` -/
def P659266219252534951.Spec : Prop :=
  ∀ n, P659266219252534951.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P16508255838597725813

`∩[A005117(n+1), A376543(n+1)]`
-/

namespace A016105.P16508255838597725813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376543 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016105.P16508255838597725813

namespace A016105

/-- `∩[A005117(n+1), A376543(n+1)]` -/
def P16508255838597725813.Spec : Prop :=
  ∀ n, (P16508255838597725813.a n : ℤ) = A016105 (n + 1)

end A016105

/-! ## A016105.P18317130594517372921

`filter[A084109(n+1), A354927(#)]`
-/

namespace A016105.P18317130594517372921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354927 (f1 j).toNat = 1) n)

end

end A016105.P18317130594517372921

namespace A016105

/-- `filter[A084109(n+1), A354927(#)]` -/
def P18317130594517372921.Spec : Prop :=
  ∀ n, P18317130594517372921.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P11696837717820700350

`∩[A001358(n+1), A084109(n+1)]`
-/

namespace A016105.P11696837717820700350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084109 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016105.P11696837717820700350

namespace A016105

/-- `∩[A001358(n+1), A084109(n+1)]` -/
def P11696837717820700350.Spec : Prop :=
  ∀ n, (P11696837717820700350.a n : ℤ) = A016105 (n + 1)

end A016105

/-! ## A016105.P2193976007336598905

`filter[2*n+1, A353483(#)]`
-/

namespace A016105.P2193976007336598905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353483 (f1 j) = 1) n)

end

end A016105.P2193976007336598905

namespace A016105

/-- `filter[2*n+1, A353483(#)]` -/
def P2193976007336598905.Spec : Prop :=
  ∀ n, (P2193976007336598905.a n : ℤ) = A016105 (n + 1)

end A016105

/-! ## A016105.P14743360781391318151

`filter[A084109(n+1), A064911(#)]`
-/

namespace A016105.P14743360781391318151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A016105.P14743360781391318151

namespace A016105

/-- `filter[A084109(n+1), A064911(#)]` -/
def P14743360781391318151.Spec : Prop :=
  ∀ n, P14743360781391318151.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P3305923280827777504

`filter[A084109(n+1), A101040(#)]`
-/

namespace A016105.P3305923280827777504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A016105.P3305923280827777504

namespace A016105

/-- `filter[A084109(n+1), A101040(#)]` -/
def P3305923280827777504.Spec : Prop :=
  ∀ n, P3305923280827777504.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P8770109763217806579

`filter[A084109(n+1), A123927(#)]`
-/

namespace A016105.P8770109763217806579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A123927 (f1 j).toNat = 1) n)

end

end A016105.P8770109763217806579

namespace A016105

/-- `filter[A084109(n+1), A123927(#)]` -/
def P8770109763217806579.Spec : Prop :=
  ∀ n, P8770109763217806579.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P715684186740447334

`filter[A167181(n+1), A064911(#)]`
-/

namespace A016105.P715684186740447334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167181 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A016105.P715684186740447334

namespace A016105

/-- `filter[A167181(n+1), A064911(#)]` -/
def P715684186740447334.Spec : Prop :=
  ∀ n, P715684186740447334.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P5721018266767760412

`filter[A004614(n+1), A280710(#)]`
-/

namespace A016105.P5721018266767760412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004614 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A016105.P5721018266767760412

namespace A016105

/-- `filter[A004614(n+1), A280710(#)]` -/
def P5721018266767760412.Spec : Prop :=
  ∀ n, P5721018266767760412.a n = A016105 (n + 1)

end A016105

/-! ## A016105.P6512367246021674811

`filter[A057948(n+1), A280710(#)]`
-/

namespace A016105.P6512367246021674811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057948 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A280710 (f1 j).toNat = 1) n)

end

end A016105.P6512367246021674811

namespace A016105

/-- `filter[A057948(n+1), A280710(#)]` -/
def P6512367246021674811.Spec : Prop :=
  ∀ n, P6512367246021674811.a n = A016105 (n + 1)

end A016105

/-!
# A016106: Nonpalindromic and "non-core" numbers that when squared give palindrome with odd number of digits.

The programs for A016106, there is no canonical definition to state claims against.
-/

/-! ## A016106.P3115375197248647167

`A059744(comp[A279262(n+1)])`
-/

namespace A016106.P3115375197248647167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279262 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059744 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016106.P3115375197248647167

/-! ## A016106.P6108510482402915851

`sqrt(A028818(n+1))`
-/

namespace A016106.P6108510482402915851
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A028818 (n + 1) : ℝ)

end

end A016106.P6108510482402915851

/-! ## A016106.P11395809980568513041

`∩[A028816(n+1), A059744(n+1)]`
-/

namespace A016106.P11395809980568513041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028816 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059744 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A016106.P11395809980568513041

/-! ## A016106.P9136220734593443712

`A059744(A355547(n+1))`
-/

namespace A016106.P9136220734593443712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059744 (A355547 (n + 1)).toNat

end

end A016106.P9136220734593443712

/-!
# A016108: Numbers k=3*m+1 such that 2^m == 1 (mod k).

The programs for A016108, there is no canonical definition to state claims against.
-/

/-! ## A016108.P12604780322958068365

`A014752(A028310(n))%A000217(A001248(n+1))`
-/

namespace A016108.P12604780322958068365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014752 (A028310 n).toNat) (A000217 (A001248 (n + 1)).toNat)

end

end A016108.P12604780322958068365

/-! ## A016108.P1320254207680947870

`A306787(A028310(n))%A038636(n+1)`
-/

namespace A016108.P1320254207680947870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306787 (A028310 n).toNat) (A038636 (n + 1))

end

end A016108.P1320254207680947870

/-! ## A016108.P3580264048533844300

`A306787(A065033(2*n))%A038636(n+1)`
-/

namespace A016108.P3580264048533844300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A306787 (A065033 (2 * n)).toNat) (A038636 (n + 1))

end

end A016108.P3580264048533844300

/-! ## A016108.P16070372740127503855

`A014752(A028310(n))%A008778(A008778(n))`
-/

namespace A016108.P16070372740127503855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014752 (A028310 n).toNat) (A008778 (A008778 n).toNat)

end

end A016108.P16070372740127503855

/-! ## A016108.P6922477825867300423

`A014752(A065033(2*n))%A025418(n+1)`
-/

namespace A016108.P6922477825867300423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014752 (A065033 (2 * n)).toNat) (A025418 (n + 1))

end

end A016108.P6922477825867300423

/-!
# A016109: Expansion of 1/((1-7*x)*(1-8*x)*(1-9*x)*(1-10*x)).

The programs for A016109, the canonical program `A016109.P15188837992162782543` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016109 has offset 0).

The definition of A016109 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016109.P15188837992162782543

`19*a(n-1)-90*a(n-2)+8^(n+1)-7^(n+1)` with `a(0)=1, a(1)=34`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016109

/-- `19*a(n-1)-90*a(n-2)+8^(n+1)-7^(n+1)` -/
def P15188837992162782543.Spec : Prop :=
  ∀ n, P15188837992162782543.a n = A016109 n

theorem P15188837992162782543.correct : P15188837992162782543.Spec := by
  intro n
  simp only [A016109]

end A016109

/-! ## A016109.P5120282609381429977

`(10^(n+3)-3*9^(n+3)+3*8^(n+3)-7^(n+3))/6`
-/

namespace A016109.P5120282609381429977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 3) : ℤ) - (3 * 9 ^ (n + 3) : ℤ) + (3 * 8 ^ (n + 3) : ℤ) - (7 ^ (n + 3) : ℤ) : ℚ) / 6

end

end A016109.P5120282609381429977

namespace A016109

/-- `(10^(n+3)-3*9^(n+3)+3*8^(n+3)-7^(n+3))/6` -/
def P5120282609381429977.Spec : Prop :=
  ∀ n, P5120282609381429977.a n = (A016109 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5120282609381429977.correct : P5120282609381429977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016109, Nat.add_sub_cancel, A016109.P5120282609381429977.a, A016109.P15188837992162782543.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016109, Nat.add_sub_cancel, A016109.P5120282609381429977.a, A016109.P15188837992162782543.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016109

/-! ## A016109.P8667513416860051587

`Δ[A024438(n)-A024437(n)]`
-/

namespace A016109.P8667513416860051587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024438 n - A024437 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016109.P8667513416860051587

namespace A016109

/-- `Δ[A024438(n)-A024437(n)]` -/
def P8667513416860051587.Spec : Prop :=
  ∀ n, P8667513416860051587.a n = A016109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8667513416860051587.correct : P8667513416860051587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016109] [A016109.P8667513416860051587.f1, A016109.P8667513416860051587.a, A016109.P15188837992162782543.a] [A024437, A024437.P15057122570118262864.a, A024438, A024438.P18433800153731357672.a]

end A016109

/-! ## A016109.P389195401102770710

`Δ[A024441(n)-A024438(n)]`
-/

namespace A016109.P389195401102770710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024441 n - A024438 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016109.P389195401102770710

namespace A016109

/-- `Δ[A024441(n)-A024438(n)]` -/
def P389195401102770710.Spec : Prop :=
  ∀ n, P389195401102770710.a n = A016109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P389195401102770710.correct : P389195401102770710.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016109] [A016109.P389195401102770710.f1, A016109.P389195401102770710.a, A016109.P15188837992162782543.a] [A024438, A024438.P18433800153731357672.a, A024441, A024441.P10000122638430548896.a]

end A016109

/-! ## A016109.P7461278480346470103

`2*A028155(n)-A028145(n)`
-/

namespace A016109.P7461278480346470103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028155 n - A028145 n

end

end A016109.P7461278480346470103

namespace A016109

/-- `2*A028155(n)-A028145(n)` -/
def P7461278480346470103.Spec : Prop :=
  ∀ n, P7461278480346470103.a n = A016109 n

end A016109

/-! ## A016109.P7346880144916092687

`2*A028190(n)-A028181(n)`
-/

namespace A016109.P7346880144916092687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028190 n - A028181 n

end

end A016109.P7346880144916092687

namespace A016109

/-- `2*A028190(n)-A028181(n)` -/
def P7346880144916092687.Spec : Prop :=
  ∀ n, P7346880144916092687.a n = A016109 n

end A016109

/-! ## A016109.P10339693551772627733

`2*A028204(n)-A028200(n)`
-/

namespace A016109.P10339693551772627733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028204 n - A028200 n

end

end A016109.P10339693551772627733

namespace A016109

/-- `2*A028204(n)-A028200(n)` -/
def P10339693551772627733.Spec : Prop :=
  ∀ n, P10339693551772627733.a n = A016109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10339693551772627733.correct : P10339693551772627733.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016109] [A016109.P10339693551772627733.a, A016109.P15188837992162782543.a] [A028200, A028200.P10250229952896004576.a, A028204, A028204.P9962387879513996024.a]

end A016109

/-! ## A016109.P9254649977664827677

`2*A028210(n)-A028204(n)`
-/

namespace A016109.P9254649977664827677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A028210 n - A028204 n

end

end A016109.P9254649977664827677

namespace A016109

/-- `2*A028210(n)-A028204(n)` -/
def P9254649977664827677.Spec : Prop :=
  ∀ n, P9254649977664827677.a n = A016109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9254649977664827677.correct : P9254649977664827677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016109] [A016109.P9254649977664827677.a, A016109.P15188837992162782543.a] [A028204, A028204.P9962387879513996024.a, A028210, A028210.P1955904657294203338.a]

end A016109

/-! ## A016109.P13213783187867280184

`A020838(n+1)-A020782(n+1)`
-/

namespace A016109.P13213783187867280184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020838 (n + 1) - A020782 (n + 1)

end

end A016109.P13213783187867280184

namespace A016109

/-- `A020838(n+1)-A020782(n+1)` -/
def P13213783187867280184.Spec : Prop :=
  ∀ n, P13213783187867280184.a n = A016109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13213783187867280184.correct : P13213783187867280184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016109] [A016109.P13213783187867280184.a, A016109.P15188837992162782543.a] [A020782, A020782.P5854495140395031670.a, A020838, A020838.P11018076487133169233.a]

end A016109

/-! ## A016109.P12896667830269306440

`A020976(n+1)-A020970(n+1)`
-/

namespace A016109.P12896667830269306440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020976 (n + 1) - A020970 (n + 1)

end

end A016109.P12896667830269306440

namespace A016109

/-- `A020976(n+1)-A020970(n+1)` -/
def P12896667830269306440.Spec : Prop :=
  ∀ n, P12896667830269306440.a n = A016109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12896667830269306440.correct : P12896667830269306440.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016109] [A016109.P12896667830269306440.a, A016109.P15188837992162782543.a] [A020970, A020970.P2584163790548123392.a, A020976, A020976.P7934533177074195732.a]

end A016109

/-!
# A016110: Inverse of 2101st cyclotomic polynomial.

The programs for A016110, the canonical program `A016110.P5033244634905485033` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016110 has offset 0).

The definition of A016110 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 191 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016110.P14875867157007429513

`1-∑[char[A293659(4^n)]]%3`
-/

namespace A016110.P14875867157007429513
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293659 (4 ^ n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 3 : ℕ) : ℤ)

end

end A016110.P14875867157007429513

namespace A016110

/-- `1-∑[char[A293659(4^n)]]%3` -/
def P14875867157007429513.Spec : Prop :=
  ∀ n, P14875867157007429513.a n = A016110 n

end A016110

/-! ## A016110.P5575449620636348472

`1-∑[char[A293659(A161633(n))]]`
-/

namespace A016110.P5575449620636348472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293659 (A161633 n).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016110.P5575449620636348472

namespace A016110

/-- `1-∑[char[A293659(A161633(n))]]` -/
def P5575449620636348472.Spec : Prop :=
  ∀ n, P5575449620636348472.a n = A016110 n

end A016110

/-! ## A016110.P14060511415817871711

`1-∑[char[A293659(A390756(n+1))]]`
-/

namespace A016110.P14060511415817871711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293659 (A390756 (n + 1)).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016110.P14060511415817871711

namespace A016110

/-- `1-∑[char[A293659(A390756(n+1))]]` -/
def P14060511415817871711.Spec : Prop :=
  ∀ n, P14060511415817871711.a n = A016110 n

end A016110

/-! ## A016110.P16837641670626776575

`1-∑[char[A293659(A004731(n+1)²)]]`
-/

namespace A016110.P16837641670626776575
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293659 (A004731 (n + 1) ^ 2).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016110.P16837641670626776575

namespace A016110

/-- `1-∑[char[A293659(A004731(n+1)²)]]` -/
def P16837641670626776575.Spec : Prop :=
  ∀ n, P16837641670626776575.a n = A016110 n

end A016110

/-! ## A016110.P7928522723387150743

`floor(21*34/A238896(55+n))`
-/

namespace A016110.P7928522723387150743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊21 * (34 / (A238896 (55 + n) : ℚ))⌋

end

end A016110.P7928522723387150743

namespace A016110

/-- `floor(21*34/A238896(55+n))` -/
def P7928522723387150743.Spec : Prop :=
  ∀ n, P7928522723387150743.a n = A016110 n

end A016110

/-! ## A016110.P15869964364445864751

`C(2, A160433(A368991(n)))`
-/

namespace A016110.P15869964364445864751
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A160433 (A368991 n).toNat).toNat

end

end A016110.P15869964364445864751

namespace A016110

/-- `C(2, A160433(A368991(n)))` -/
def P15869964364445864751.Spec : Prop :=
  ∀ n, (P15869964364445864751.a n : ℤ) = A016110 n

end A016110

/-! ## A016110.P17709759136355036466

`C(col(n), A398230(A398230(n)))`
-/

namespace A016110.P17709759136355036466
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) (A398230 (A398230 n).toNat).toNat

end

end A016110.P17709759136355036466

namespace A016110

/-- `C(col(n), A398230(A398230(n)))` -/
def P17709759136355036466.Spec : Prop :=
  ∀ n, (P17709759136355036466.a n : ℤ) = A016110 n

end A016110

/-! ## A016110.P15856137576085251753

`A143315(3^A191291(n+5))`
-/

namespace A016110.P15856137576085251753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143315 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A191291 (n + 5) : ℤ))).toNat

end

end A016110.P15856137576085251753

namespace A016110

/-- `A143315(3^A191291(n+5))` -/
def P15856137576085251753.Spec : Prop :=
  ∀ n, P15856137576085251753.a n = A016110 n

end A016110

/-! ## A016110.P16960998517233664536

`C(2, A072931(A118599(n+1)))`
-/

namespace A016110.P16960998517233664536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A072931 (A118599 (n + 1)).toNat).toNat

end

end A016110.P16960998517233664536

namespace A016110

/-- `C(2, A072931(A118599(n+1)))` -/
def P16960998517233664536.Spec : Prop :=
  ∀ n, (P16960998517233664536.a n : ℤ) = A016110 n

end A016110

/-! ## A016110.P14292211449277938389

`val(A118767(A262731(n+5)), 5)`
-/

namespace A016110.P14292211449277938389
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A118767 (A262731 (n + 5)).toNat).toNat 5

end

end A016110.P14292211449277938389

namespace A016110

/-- `val(A118767(A262731(n+5)), 5)` -/
def P14292211449277938389.Spec : Prop :=
  ∀ n, (P14292211449277938389.a n : ℤ) = A016110 n

end A016110

/-! ## A016110.P15144982340564803871

`C(A214210(n)+1, A026815(n))`
-/

namespace A016110.P15144982340564803871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A214210 n + 1).toNat (A026815 n).toNat

end

end A016110.P15144982340564803871

namespace A016110

/-- `C(A214210(n)+1, A026815(n))` -/
def P15144982340564803871.Spec : Prop :=
  ∀ n, (P15144982340564803871.a n : ℤ) = A016110 n

end A016110

/-! ## A016110.P16309067088514501631

`C(n, A247802(A051038(n+1)))`
-/

namespace A016110.P16309067088514501631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A247802 (A051038 (n + 1)).toNat).toNat

end

end A016110.P16309067088514501631

namespace A016110

/-- `C(n, A247802(A051038(n+1)))` -/
def P16309067088514501631.Spec : Prop :=
  ∀ n, (P16309067088514501631.a n : ℤ) = A016110 n

end A016110

/-! ## A016110.P1400321480100631853

`A131431(∑[A294927(n+1)]²)`
-/

namespace A016110.P1400321480100631853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131431 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A016110.P1400321480100631853

namespace A016110

/-- `A131431(∑[A294927(n+1)]²)` -/
def P1400321480100631853.Spec : Prop :=
  ∀ n, P1400321480100631853.a n = A016110 n

end A016110

/-! ## A016110.P5033244634905485033

`A010052(∑[A010052(3*(n+1))]!)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A016110

/-- `A010052(∑[A010052(3*(n+1))]!)` -/
def P5033244634905485033.Spec : Prop :=
  ∀ n, P5033244634905485033.a n = A016110 n

theorem P5033244634905485033.correct : P5033244634905485033.Spec := by
  intro n
  simp only [A016110]

end A016110

/-! ## A016110.P10992521880042825310

`A030308((n-1-A004762(n+3))²)`
-/

namespace A016110.P10992521880042825310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (((n : ℤ) - 1 - A004762 (n + 3)) ^ 2).toNat

end

end A016110.P10992521880042825310

namespace A016110

/-- `A030308((n-1-A004762(n+3))²)` -/
def P10992521880042825310.Spec : Prop :=
  ∀ n, P10992521880042825310.a n = A016110 n

end A016110

/-! ## A016110.P17916926731685890970

`A000007(A131981(2*n+5)*A131981(n+1))`
-/

namespace A016110.P17916926731685890970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A131981 (2 * n + 5) * A131981 (n + 1)).toNat

end

end A016110.P17916926731685890970

namespace A016110

/-- `A000007(A131981(2*n+5)*A131981(n+1))` -/
def P17916926731685890970.Spec : Prop :=
  ∀ n, P17916926731685890970.a n = A016110 n

end A016110

/-! ## A016110.P5599634948908599258

`A001221(floor(A034828(n+2)/A253647(n+1))+1)`
-/

namespace A016110.P5599634948908599258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (⌊(A034828 (n + 2) : ℚ) / (A253647 (n + 1) : ℚ)⌋ + 1).toNat

end

end A016110.P5599634948908599258

namespace A016110

/-- `A001221(floor(A034828(n+2)/A253647(n+1))+1)` -/
def P5599634948908599258.Spec : Prop :=
  ∀ n, P5599634948908599258.a n = A016110 n

end A016110

/-! ## A016110.P5444872868141475164

`A097806(∑[A000122(3*(n+1))^(A067760(n)+2)])`
-/

namespace A016110.P5444872868141475164
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000122 (3 * (n + 1)) : ℚ) ^ (A067760 n + 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A016110.P5444872868141475164

namespace A016110

/-- `A097806(∑[A000122(3*(n+1))^(A067760(n)+2)])` -/
def P5444872868141475164.Spec : Prop :=
  ∀ n, P5444872868141475164.a n = A016110 n

end A016110

/-! ## A016110.P3935675879357517587

`floor(A243932(2*(n+1))/A076919(2*(n+2)))`
-/

namespace A016110.P3935675879357517587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A243932 (2 * (n + 1)) : ℚ) / (A076919 (2 * (n + 2)) : ℚ)⌋

end

end A016110.P3935675879357517587

namespace A016110

/-- `floor(A243932(2*(n+1))/A076919(2*(n+2)))` -/
def P3935675879357517587.Spec : Prop :=
  ∀ n, P3935675879357517587.a n = A016110 n

end A016110

/-!
# A016111: Expansion of g.f. 1/((1-11*x)*(1-12*x)*(1-13*x)*(1-14*x)*(1-15*x)).

The programs for A016111, there is no canonical definition to state claims against.
-/

/-! ## A016111.P562625668728275270

`A035348(A141214(n)+7)`
-/

namespace A016111.P562625668728275270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035348 (A141214 n + 7).toNat

end

end A016111.P562625668728275270

/-!
# A016113: Numbers whose square is a palindrome with an even number of digits.

The programs for A016113, there is no canonical definition to state claims against.
-/

/-! ## A016113.P10776458161811276705

`sqrt(A027829(n+1))`
-/

namespace A016113.P10776458161811276705
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A027829 (n + 1) : ℝ)

end

end A016113.P10776458161811276705

/-!
# A016114: The smallest representative in a cycle of circular primes, where circular primes are numbers that remain prime under cyclic shifts of digits.

The programs for A016114, there is no canonical definition to state claims against.
-/

/-! ## A016114.P11547115649216947411

`A000040(A173819(n+1))`
-/

namespace A016114.P11547115649216947411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A173819 (n + 1)).toNat

end

end A016114.P11547115649216947411

/-! ## A016114.P12068090849366690171

`A008578(A173819(n+1)+1)`
-/

namespace A016114.P12068090849366690171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A173819 (n + 1) + 1).toNat

end

end A016114.P12068090849366690171

/-! ## A016114.P10697295020656459015

`A073846(2*A173819(n+1))`
-/

namespace A016114.P10697295020656459015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073846 (2 * A173819 (n + 1)).toNat

end

end A016114.P10697295020656459015

/-! ## A016114.P12313100676412406212

`A082500(2*A173819(n+1))`
-/

namespace A016114.P12313100676412406212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082500 (2 * A173819 (n + 1)).toNat

end

end A016114.P12313100676412406212

/-! ## A016114.P15342449800493088307

`A219606(2*A173819(n+1))`
-/

namespace A016114.P15342449800493088307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219606 (2 * A173819 (n + 1)).toNat

end

end A016114.P15342449800493088307

/-!
# A016115: Number of prime palindromes with n digits.

The programs for A016115, there is no canonical definition to state claims against.
-/

/-! ## A016115.P15161267348860420006

`Δ[A050251(n)]`
-/

namespace A016115.P15161267348860420006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016115.P15161267348860420006

/-! ## A016115.P11301598631364358876

`A050251(1+n)-A050251(n)`
-/

namespace A016115.P11301598631364358876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050251 (1 + n) - A050251 n

end

end A016115.P11301598631364358876

/-! ## A016115.P12658762243527269443

`A048054(n+1)-A152014(n+1)`
-/

namespace A016115.P12658762243527269443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048054 (n + 1) - A152014 (n + 1)

end

end A016115.P12658762243527269443

/-! ## A016115.P11969293999993704698

`2*A256623(n+1)-A048054(n+1)`
-/

namespace A016115.P11969293999993704698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A256623 (n + 1) - A048054 (n + 1)

end

end A016115.P11969293999993704698

/-! ## A016115.P7326522529887698739

`A256623(n+1)-A152014(n+1)/2`
-/

namespace A016115.P7326522529887698739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A256623 (n + 1) : ℚ) - (A152014 (n + 1) : ℚ) / 2

end

end A016115.P7326522529887698739

/-!
# A016116: a(n) = 2^floor(n/2).

The programs for A016116, the canonical program `A016116.P661627231399665482` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016116 has offset 0).

The definition of A016116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A016116.P6211292814120846871

`2^floor(n/2)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A016116.P6211292814120846871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A016116.P6211292814120846871

namespace A016116

/-- `2^floor(n/2)` -/
def P6211292814120846871.Spec : Prop :=
  ∀ n, P6211292814120846871.a n = (A016116 n : ℚ)

end A016116

/-! ## A016116.P7254655476162453972

`ogf((1+x)/(1-2x^2))`
-/

namespace A016116.P7254655476162453972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1] [1, 0, -2] n

end

end A016116.P7254655476162453972

namespace A016116

/-- `ogf((1+x)/(1-2x^2))` -/
def P7254655476162453972.Spec : Prop :=
  ∀ n, P7254655476162453972.a n = A016116 n

/-- Found by the tactic `generating_function`. -/
theorem P7254655476162453972.correct : P7254655476162453972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016116, Nat.add_sub_cancel, A016116.P7254655476162453972.a, A016116.P661627231399665482.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016116

/-! ## A016116.P661627231399665482

`2*a(n-2)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016116

/-- `2*a(n-2)` -/
def P661627231399665482.Spec : Prop :=
  ∀ n, (P661627231399665482.a n : ℤ) = A016116 n

theorem P661627231399665482.correct : P661627231399665482.Spec := by
  intro n
  simp only [A016116]

end A016116

/-! ## A016116.P16383667937672401333

`∑{#}[n, C(floor(n/2), #)]`
-/

namespace A016116.P16383667937672401333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), Nat.choose ⌊(n : ℚ) / 2⌋.toNat k

end

end A016116.P16383667937672401333

namespace A016116

/-- `∑{#}[n, C(floor(n/2), #)]` -/
def P16383667937672401333.Spec : Prop :=
  ∀ n, (P16383667937672401333.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P9409975953465965396

`∑{#}[n, A103633(C(n+1, 2)+#)]`
-/

namespace A016116.P9409975953465965396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A103633 (Nat.choose (n + 1) 2 + k)

end

end A016116.P9409975953465965396

namespace A016116

/-- `∑{#}[n, A103633(C(n+1, 2)+#)]` -/
def P9409975953465965396.Spec : Prop :=
  ∀ n, P9409975953465965396.a n = A016116 n

end A016116

/-! ## A016116.P13253512868090769913

`∏[gcd(2, ∏{d}[n, #])]`
-/

namespace A016116.P13253512868090769913
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (∏ d ∈ Nat.divisors (f2 n), d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P13253512868090769913

namespace A016116

/-- `∏[gcd(2, ∏{d}[n, #])]` -/
def P13253512868090769913.Spec : Prop :=
  ∀ n, (P13253512868090769913.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P5662128013926858495

`∏[gcd(4, ∏{p}[n, #])]`
-/

namespace A016116.P5662128013926858495
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 4 (∏ p ∈ Nat.primeFactors (f2 n), p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P5662128013926858495

namespace A016116

/-- `∏[gcd(4, ∏{p}[n, #])]` -/
def P5662128013926858495.Spec : Prop :=
  ∀ n, (P5662128013926858495.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P14681779022598077696

`∏[runs[∑[n%3]]]`
-/

namespace A016116.P14681779022598077696
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P14681779022598077696

namespace A016116

/-- `∏[runs[∑[n%3]]]` -/
def P14681779022598077696.Spec : Prop :=
  ∀ n, (P14681779022598077696.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P12808882021127032351

`∏[2-and(1, n)^n]`
-/

namespace A016116.P12808882021127032351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.land 1 n ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P12808882021127032351

namespace A016116

/-- `∏[2-and(1, n)^n]` -/
def P12808882021127032351.Spec : Prop :=
  ∀ n, P12808882021127032351.a n = A016116 n

end A016116

/-! ## A016116.P2833906498377999331

`∏[Δ[comp[lcm(3, n+1)]]]`
-/

namespace A016116.P2833906498377999331
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P2833906498377999331

namespace A016116

/-- `∏[Δ[comp[lcm(3, n+1)]]]` -/
def P2833906498377999331.Spec : Prop :=
  ∀ n, P2833906498377999331.a n = A016116 n

end A016116

/-! ## A016116.P2251457232712612498

`∏[runs[ceil(2*n/3)]]`
-/

namespace A016116.P2251457232712612498
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((n : ℚ) / 3)⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P2251457232712612498

namespace A016116

/-- `∏[runs[ceil(2*n/3)]]` -/
def P2251457232712612498.Spec : Prop :=
  ∀ n, (P2251457232712612498.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P3975263699339862545

`∏[Δ[abs(or(1, -n))]!]`
-/

namespace A016116.P3975263699339862545
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 (-(n : ℤ))|

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P3975263699339862545

namespace A016116

/-- `∏[Δ[abs(or(1, -n))]!]` -/
def P3975263699339862545.Spec : Prop :=
  ∀ n, (P3975263699339862545.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P1531261435355697942

`∏[3-a(n-1)]` with `a(0)=1, a(1)=1`
-/

namespace A016116.P1531261435355697942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  3 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P1531261435355697942

namespace A016116

/-- `∏[3-a(n-1)]` -/
def P1531261435355697942.Spec : Prop :=
  ∀ n, P1531261435355697942.a n = A016116 n

end A016116

/-! ## A016116.P6123610957227210254

`∏[((n-1)%2+1)!]`
-/

namespace A016116.P6123610957227210254
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.tmod ((n : ℤ) - 1) 2 + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A016116.P6123610957227210254

namespace A016116

/-- `∏[((n-1)%2+1)!]` -/
def P6123610957227210254.Spec : Prop :=
  ∀ n, (P6123610957227210254.a n : ℤ) = A016116 n

end A016116

/-! ## A016116.P10204178318378388611

`a(n-2)/sqrt(1/4)` with `a(0)=1, a(1)=1`
-/

namespace A016116.P10204178318378388611
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) / Real.sqrt ((1 : ℚ) / 4 : ℝ)

end

end A016116.P10204178318378388611

namespace A016116

/-- `a(n-2)/sqrt(1/4)` -/
def P10204178318378388611.Spec : Prop :=
  ∀ n, P10204178318378388611.a n = (A016116 n : ℝ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10204178318378388611.correct : P10204178318378388611.Spec := by
  sequence_tactic Tactics.offset_window_closers [A016116] [A016116.P10204178318378388611.a, A016116.P661627231399665482.a] []

end A016116

/-! ## A016116.P14060824834024661524

`2^∑[1-a(n-1)]` with `a(0)=0, a(1)=0`
-/

namespace A016116.P14060824834024661524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  1 - f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f1 j : ℤ)

end

end A016116.P14060824834024661524

namespace A016116

/-- `2^∑[1-a(n-1)]` -/
def P14060824834024661524.Spec : Prop :=
  ∀ n, P14060824834024661524.a n = (A016116 n : ℚ)

end A016116

/-! ## A016116.P14571696483919192544

`a(n-2)+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A016116.P14571696483919192544
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 2)

end

end A016116.P14571696483919192544

namespace A016116

/-- `a(n-2)+a(n-2)` -/
def P14571696483919192544.Spec : Prop :=
  ∀ n, (P14571696483919192544.a n : ℤ) = A016116 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14571696483919192544.correct : P14571696483919192544.Spec := by
  intro n
  simp only [A016116, Nat.add_sub_cancel, A016116.P14571696483919192544.a, A016116.P661627231399665482.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A016116

/-! ## A016116.P7895480159906877104

`1-floor(1-a(n-2)-a(n-2))` with `a(0)=1, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A016116.P7895480159906877104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 - (1 - a (n - 2) - a (n - 2))

end

end A016116.P7895480159906877104

namespace A016116

/-- `1-floor(1-a(n-2)-a(n-2))` -/
def P7895480159906877104.Spec : Prop :=
  ∀ n, P7895480159906877104.a n = A016116 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7895480159906877104.correct : P7895480159906877104.Spec := by
  sequence_tactic Tactics.keepers_merged [A016116] [A016116.P7895480159906877104.a, A016116.P661627231399665482.a] []

end A016116

/-! ## A016116.P14456689793949649804

`1+∑{#}[n-1-ceil(n/2), 2^(n-(#+ceil(n/2))-1)]`
-/

namespace A016116.P14456689793949649804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - ⌈(n : ℚ) / 2⌉

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 + ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - ((k : ℤ) + ⌈(n : ℚ) / 2⌉) - 1 : ℤ)

end

end A016116.P14456689793949649804

namespace A016116

/-- `1+∑{#}[n-1-ceil(n/2), 2^(n-(#+ceil(n/2))-1)]` -/
def P14456689793949649804.Spec : Prop :=
  ∀ n, P14456689793949649804.a n = (A016116 n : ℚ)

end A016116

/-! ## A016116.P763982035751890857

`abs(A320770(n))`
-/

namespace A016116.P763982035751890857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A320770 n|

end

end A016116.P763982035751890857

namespace A016116

/-- `abs(A320770(n))` -/
def P763982035751890857.Spec : Prop :=
  ∀ n, P763982035751890857.a n = A016116 n

end A016116

/-!
# A016117: Inverse of 2108th cyclotomic polynomial.

The programs for A016117, there is no canonical definition to state claims against.
-/

/-! ## A016117.P16044439446200199944

`A016118(A122124(1+n))`
-/

namespace A016117.P16044439446200199944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016118 (A122124 (1 + n)).toNat

end

end A016117.P16044439446200199944

/-!
# A016118: Inverse of 2109th cyclotomic polynomial.

The programs for A016118, there is no canonical definition to state claims against.
-/

/-! ## A016118.P10275313460047269092

`(-1)^n*A011652(n)`
-/

namespace A016118.P10275313460047269092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A011652 n

end

end A016118.P10275313460047269092

/-! ## A016118.P6400288736462857324

`A011646(A047562(n+1))`
-/

namespace A016118.P6400288736462857324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 (A047562 (n + 1)).toNat

end

end A016118.P6400288736462857324

/-! ## A016118.P6476644284187929304

`A011652(n)*A033999(n)`
-/

namespace A016118.P6476644284187929304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011652 n * A033999 n

end

end A016118.P6476644284187929304

/-! ## A016118.P4220530468985924938

`A011646(A047361(n+1))`
-/

namespace A016118.P4220530468985924938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 (A047361 (n + 1)).toNat

end

end A016118.P4220530468985924938

/-! ## A016118.P16795264381061052978

`A011646(A047279(n+1))`
-/

namespace A016118.P16795264381061052978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011646 (A047279 (n + 1)).toNat

end

end A016118.P16795264381061052978

/-!
# A016119: Minimal number of cosets in an orthogonal sublattice of A_n (minimal number of paths in any trellis diagram).

The programs for A016119, there is no canonical definition to state claims against.
-/

/-! ## A016119.P3370596636571031517

`A327271(n+2)/(n+2)`
-/

namespace A016119.P3370596636571031517
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327271 (n + 2) : ℚ) / (n + 2 : ℚ)

end

end A016119.P3370596636571031517

/-! ## A016119.P10631081204051372833

`A327267(2^(n+2))/(n+2)`
-/

namespace A016119.P10631081204051372833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327267 (2 ^ (n + 2)) : ℚ) / (n + 2 : ℚ)

end

end A016119.P10631081204051372833

/-! ## A016119.P6075402510901148224

`A000010(gcd(2, n+1)*lcm(n+2, a(n-1)))` with `a(0)=1`
-/

namespace A016119.P6075402510901148224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000010 (Nat.gcd 2 (n + 1) * Int.lcm (n + 2 : ℤ) (a (n - 1)))

end

end A016119.P6075402510901148224

/-! ## A016119.P14069395779237272141

`gcd(record[gcd(n, 5^n-(2^n+3^n))]!, A340111(2*(n+1)))`
-/

namespace A016119.P14069395779237272141
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) ((5 ^ n : ℤ) - (2 ^ n + 3 ^ n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Nat.factorial (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) : ℤ) (A340111 (2 * (n + 1)))

end

end A016119.P14069395779237272141

/-! ## A016119.P9592588227192175464

`gcd(A037223(n+1), A110296(n+1))`
-/

namespace A016119.P9592588227192175464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037223 (n + 1)) (A110296 (n + 1))

end

end A016119.P9592588227192175464

/-!
# A016120: Minimal number of cosets in an orthogonal sublattice of {A_n}* (minimal number of paths in any trellis diagram).

The programs for A016120, there is no canonical definition to state claims against.
-/

/-! ## A016120.P6113334109402736770

`and(A298409(n), A337881(n+3))`
-/

namespace A016120.P6113334109402736770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A298409 n) (A337881 (n + 3))

end

end A016120.P6113334109402736770

/-! ## A016120.P7872580673606906390

`gcd(record[A337881(n+3)], A161168(n))`
-/

namespace A016120.P7872580673606906390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337881 (n + 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)) (A161168 n)

end

end A016120.P7872580673606906390

/-! ## A016120.P11081214203131052240

`and(A178066(n+1), A337881(n+3))`
-/

namespace A016120.P11081214203131052240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A178066 (n + 1)) (A337881 (n + 3))

end

end A016120.P11081214203131052240

/-!
# A016121: Number of sequences (a_1, a_2, ..., a_n) of length n with a_1 = 1 satisfying a_i <= a_{i+1} <= 2*a_i.

The programs for A016121, there is no canonical definition to state claims against.
-/

/-! ## A016121.P7885240631586807589

`∑{#}[n, C(n, #)*A008934(#)]`
-/

namespace A016121.P7885240631586807589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A008934 k

end

end A016121.P7885240631586807589

/-! ## A016121.P8479367644994063039

`∑{#}[n, A097712(C(n+1, 2)+#)]`
-/

namespace A016121.P8479367644994063039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A097712 (Nat.choose (n + 1) 2 + k)

end

end A016121.P8479367644994063039

/-! ## A016121.P4805202071690611675

`∑[A125862(abs(1-n))]-2`
-/

namespace A016121.P4805202071690611675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125862 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 2

end

end A016121.P4805202071690611675

/-! ## A016121.P637325836811687225

`∑[A125862(log2(ceil(2^(n-1))))]`
-/

namespace A016121.P637325836811687225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125862 (SequenceMachineLib.roundAway (Real.logb 2 (⌈(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌉ : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016121.P637325836811687225

/-! ## A016121.P15163032185071693325

`A125862(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016121.P15163032185071693325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A125862 (n - 1) + a (n - 1)

end

end A016121.P15163032185071693325

/-!
# A016123: a(n) = (11^(n+1) - 1)/10.

The programs for A016123, the canonical program `A016123.P12151105359055444619` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016123 has offset 0).

The definition of A016123 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11^(n+1)-1)/10` (program `A016123.P16008283882812211745`, by `A016123.P16008283882812211745.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016123.P11336786026489067431

`ogf(1/(1-12x+11x^2))`
-/

namespace A016123.P11336786026489067431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -12, 11] n

end

end A016123.P11336786026489067431

namespace A016123

/-- `ogf(1/(1-12x+11x^2))` -/
def P11336786026489067431.Spec : Prop :=
  ∀ n, P11336786026489067431.a n = A016123 n

/-- Found by the tactic `generating_function`. -/
theorem P11336786026489067431.correct : P11336786026489067431.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016123, Nat.add_sub_cancel, A016123.P11336786026489067431.a, A016123.P12151105359055444619.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016123

/-! ## A016123.P16008283882812211745

`(11^(n+1)-1)/10`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A016123.P16008283882812211745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - 1 : ℚ) / 10

end

end A016123.P16008283882812211745

namespace A016123

/-- `(11^(n+1)-1)/10` -/
def P16008283882812211745.Spec : Prop :=
  ∀ n, P16008283882812211745.a n = (A016123 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P16008283882812211745.correct : P16008283882812211745.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A016123, Nat.add_sub_cancel, A016123.P16008283882812211745.a, A016123.P12151105359055444619.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A016123, Nat.add_sub_cancel, A016123.P16008283882812211745.a, A016123.P12151105359055444619.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016123

/-! ## A016123.P12151105359055444619

`1+11*a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016123

/-- `1+11*a(n-1)` -/
def P12151105359055444619.Spec : Prop :=
  ∀ n, (P12151105359055444619.a n : ℤ) = A016123 n

theorem P12151105359055444619.correct : P12151105359055444619.Spec := by
  intro n
  simp only [A016123]

end A016123

/-! ## A016123.P6927773338710196408

`∑[11^gcd(n, n)]`
-/

namespace A016123.P6927773338710196408
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ Nat.gcd n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016123.P6927773338710196408

namespace A016123

/-- `∑[11^gcd(n, n)]` -/
def P6927773338710196408.Spec : Prop :=
  ∀ n, (P6927773338710196408.a n : ℤ) = A016123 n

end A016123

/-! ## A016123.P5759052355432638530

`∑[11^and(n, n)]`
-/

namespace A016123.P5759052355432638530
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ Nat.land n n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016123.P5759052355432638530

namespace A016123

/-- `∑[11^and(n, n)]` -/
def P5759052355432638530.Spec : Prop :=
  ∀ n, (P5759052355432638530.a n : ℤ) = A016123 n

end A016123

/-! ## A016123.P4742073733942045006

`∑[record[11^col(n)]]`
-/

namespace A016123.P4742073733942045006
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  11 ^ SequenceMachineLib.triCol n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016123.P4742073733942045006

namespace A016123

/-- `∑[record[11^col(n)]]` -/
def P4742073733942045006.Spec : Prop :=
  ∀ n, (P4742073733942045006.a n : ℤ) = A016123 n

end A016123

/-! ## A016123.P10059801261265690564

`record[11*T(n-1,k-1)+1]` with `a(0)=1`
-/

namespace A016123.P10059801261265690564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  11 * SequenceMachineLib.triUpLeft f1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016123.P10059801261265690564

namespace A016123

/-- `record[11*T(n-1,k-1)+1]` -/
def P10059801261265690564.Spec : Prop :=
  ∀ n, (P10059801261265690564.a n : ℤ) = A016123 n

end A016123

/-! ## A016123.P5810619486138731348

`record[1+11*T(n-2,k)]` with `a(0)=1`
-/

namespace A016123.P5810619486138731348
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + 11 * SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016123.P5810619486138731348

namespace A016123

/-- `record[1+11*T(n-2,k)]` -/
def P5810619486138731348.Spec : Prop :=
  ∀ n, (P5810619486138731348.a n : ℤ) = A016123 n

end A016123

/-! ## A016123.P14441186881664882588

`∑[11*a(n-1)]` with `a(0)=1`
-/

namespace A016123.P14441186881664882588
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  11 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016123.P14441186881664882588

namespace A016123

/-- `∑[11*a(n-1)]` -/
def P14441186881664882588.Spec : Prop :=
  ∀ n, (P14441186881664882588.a n : ℤ) = A016123 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14441186881664882588.correct : P14441186881664882588.Spec := by
  sequence_tactic Tactics.keepers_merged [A016123] [A016123.P14441186881664882588.f1, A016123.P14441186881664882588.a, A016123.P12151105359055444619.a] []

end A016123

/-! ## A016123.P14067202462181769642

`lcm(11, a(n-1))+1` with `a(0)=1`
-/

namespace A016123.P14067202462181769642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 11 (a (n - 1)) + 1

end

end A016123.P14067202462181769642

namespace A016123

/-- `lcm(11, a(n-1))+1` -/
def P14067202462181769642.Spec : Prop :=
  ∀ n, (P14067202462181769642.a n : ℤ) = A016123 n

end A016123

/-!
# A016124: Inverse of 2115th cyclotomic polynomial.

The programs for A016124, there is no canonical definition to state claims against.
-/

/-! ## A016124.P16078459480099611262

`A015314(n)*A015335(A017877(n))`
-/

namespace A016124.P16078459480099611262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015314 n * A015335 (A017877 n).toNat

end

end A016124.P16078459480099611262

/-!
# A016125: Expansion of 1/((1-x)*(1-12*x)).

The programs for A016125, the canonical program `A016125.P3021173108386415644` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016125 has offset 0).

The definition of A016125 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+12x^2))` (program `A016125.P3021173108386415644`, by `A016125.P3021173108386415644.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016125.P13310118144162396173

`∑[12^n]`
-/

namespace A016125.P13310118144162396173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016125.P13310118144162396173

namespace A016125

/-- `∑[12^n]` -/
def P13310118144162396173.Spec : Prop :=
  ∀ n, (P13310118144162396173.a n : ℤ) = A016125 n

/-- Found by the tactic `generating_function`. -/
theorem P13310118144162396173.correct : P13310118144162396173.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016125, Nat.add_sub_cancel, A016125.P13310118144162396173.f1, A016125.P13310118144162396173.a, A016125.P3021173108386415644.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [Finset.sum_range_succ]
      try push_cast
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016125

/-! ## A016125.P3021173108386415644

`ogf(1/(1-13x+12x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016125

/-- `ogf(1/(1-13x+12x^2))` -/
def P3021173108386415644.Spec : Prop :=
  ∀ n, P3021173108386415644.a n = A016125 n

theorem P3021173108386415644.correct : P3021173108386415644.Spec := by
  intro n
  simp only [A016125]

end A016125

/-! ## A016125.P1760765616564947766

`12*a(n-1)+1` with `a(0)=1`
-/

namespace A016125.P1760765616564947766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + 1

end

end A016125.P1760765616564947766

namespace A016125

/-- `12*a(n-1)+1` -/
def P1760765616564947766.Spec : Prop :=
  ∀ n, (P1760765616564947766.a n : ℤ) = A016125 n

/-- Found by the tactic `generating_function`. -/
theorem P1760765616564947766.correct : P1760765616564947766.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016125, Nat.add_sub_cancel, A016125.P1760765616564947766.a, A016125.P3021173108386415644.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016125

/-! ## A016125.P14428438632735785980

`∑{#}[n, 11^#*C(n+1, n-#)]`
-/

namespace A016125.P14428438632735785980
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 11 ^ k * Nat.choose (n + 1) ((n : ℤ) - (k : ℤ)).toNat

end

end A016125.P14428438632735785980

namespace A016125

/-- `∑{#}[n, 11^#*C(n+1, n-#)]` -/
def P14428438632735785980.Spec : Prop :=
  ∀ n, (P14428438632735785980.a n : ℤ) = A016125 n

end A016125

/-! ## A016125.P6220463318962657891

`record[12*T(n-1,k)+1]` with `a(0)=1`
-/

namespace A016125.P6220463318962657891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  12 * SequenceMachineLib.triUp f1 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016125.P6220463318962657891

namespace A016125

/-- `record[12*T(n-1,k)+1]` -/
def P6220463318962657891.Spec : Prop :=
  ∀ n, (P6220463318962657891.a n : ℤ) = A016125 n

end A016125

/-! ## A016125.P186997161800849

`record[1+12*T(n-1,k-1)]` with `a(0)=1`
-/

namespace A016125.P186997161800849
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  1 + 12 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016125.P186997161800849

namespace A016125

/-- `record[1+12*T(n-1,k-1)]` -/
def P186997161800849.Spec : Prop :=
  ∀ n, (P186997161800849.a n : ℤ) = A016125 n

end A016125

/-! ## A016125.P7684957179822931744

`∑[12*a(n-1)]` with `a(0)=1`
-/

namespace A016125.P7684957179822931744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  12 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016125.P7684957179822931744

namespace A016125

/-- `∑[12*a(n-1)]` -/
def P7684957179822931744.Spec : Prop :=
  ∀ n, (P7684957179822931744.a n : ℤ) = A016125 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7684957179822931744.correct : P7684957179822931744.Spec := by
  sequence_tactic Tactics.keepers_merged [A016125] [A016125.P7684957179822931744.f1, A016125.P7684957179822931744.a, A016125.P3021173108386415644.a] []

end A016125

/-! ## A016125.P17254953989628412322

`record[1+12*T(n-2,k)]` with `a(0)=1, a(1)=-3`
-/

namespace A016125.P17254953989628412322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -3] fun n f1 =>
  1 + 12 * SequenceMachineLib.triUp2 f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016125.P17254953989628412322

namespace A016125

/-- `record[1+12*T(n-2,k)]` -/
def P17254953989628412322.Spec : Prop :=
  ∀ n, P17254953989628412322.a n = A016125 n

end A016125

/-! ## A016125.P10889729669482623000

`lcm(12, a(n-1))+1` with `a(0)=1`
-/

namespace A016125.P10889729669482623000
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 12 (a (n - 1)) + 1

end

end A016125.P10889729669482623000

namespace A016125

/-- `lcm(12, a(n-1))+1` -/
def P10889729669482623000.Spec : Prop :=
  ∀ n, (P10889729669482623000.a n : ℤ) = A016125 n

end A016125

/-! ## A016125.P13669766521180081323

`or(1, 12*a(n-1))` with `a(0)=1`
-/

namespace A016125.P13669766521180081323
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (12 * a (n - 1))

end

end A016125.P13669766521180081323

namespace A016125

/-- `or(1, 12*a(n-1))` -/
def P13669766521180081323.Spec : Prop :=
  ∀ n, (P13669766521180081323.a n : ℤ) = A016125 n

end A016125

/-!
# A016126: Inverse of 2117th cyclotomic polynomial.

The programs for A016126, there is no canonical definition to state claims against.
-/

/-! ## A016126.P9761065352927807317

`A016272(A244215(5*(n+4))+n)`
-/

namespace A016126.P9761065352927807317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016272 (A244215 (5 * (n + 4)) + (n : ℤ)).toNat

end

end A016126.P9761065352927807317

/-! ## A016126.P14331430538314106133

`A016068(n-A341281(3*(n+1)+1))`
-/

namespace A016126.P14331430538314106133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016068 ((n : ℤ) - A341281 (3 * (n + 1) + 1)).toNat

end

end A016126.P14331430538314106133

/-! ## A016126.P3374765039026098087

`A015546(A245120(n+1))*A016068(n)`
-/

namespace A016126.P3374765039026098087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015546 (A245120 (n + 1)).toNat * A016068 n

end

end A016126.P3374765039026098087

/-! ## A016126.P8235632999195708355

`col(C(2, A394447(n)))`
-/

namespace A016126.P8235632999195708355
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (Nat.choose 2 (A394447 n).toNat)

end

end A016126.P8235632999195708355

/-! ## A016126.P8479518419421800536

`A369669(C(2, A394447(n)))`
-/

namespace A016126.P8479518419421800536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369669 (Nat.choose 2 (A394447 n).toNat)

end

end A016126.P8479518419421800536

/-! ## A016126.P1521387043016372738

`A389672(C(2, A394447(n)))`
-/

namespace A016126.P1521387043016372738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389672 (Nat.choose 2 (A394447 n).toNat)

end

end A016126.P1521387043016372738

/-!
# A016127: Expansion of g.f. 1/((1-2*x)*(1-5*x)).

The programs for A016127, the canonical program `A016127.P11311616760606984199` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016127 has offset 0).

The definition of A016127 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-7x+10x^2))` (program `A016127.P11311616760606984199`, by `A016127.P11311616760606984199.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016127.P11311616760606984199

`ogf(1/(1-7x+10x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016127

/-- `ogf(1/(1-7x+10x^2))` -/
def P11311616760606984199.Spec : Prop :=
  ∀ n, P11311616760606984199.a n = A016127 n

theorem P11311616760606984199.correct : P11311616760606984199.Spec := by
  intro n
  simp only [A016127]

end A016127

/-! ## A016127.P13065376476729147918

`2*a(n-1)+5^n` with `a(0)=1`
-/

namespace A016127.P13065376476729147918
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 5 ^ n

end

end A016127.P13065376476729147918

namespace A016127

/-- `2*a(n-1)+5^n` -/
def P13065376476729147918.Spec : Prop :=
  ∀ n, (P13065376476729147918.a n : ℤ) = A016127 n

/-- Found by the tactic `generating_function`. -/
theorem P13065376476729147918.correct : P13065376476729147918.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P13065376476729147918.a, A016127.P11311616760606984199.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016127

/-! ## A016127.P15218288838290409925

`∑{#}[n, 2^#*5^(n-#)]`
-/

namespace A016127.P15218288838290409925
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 ^ k : ℚ) * (5 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016127.P15218288838290409925

namespace A016127

/-- `∑{#}[n, 2^#*5^(n-#)]` -/
def P15218288838290409925.Spec : Prop :=
  ∀ n, P15218288838290409925.a n = (A016127 n : ℚ)

end A016127

/-! ## A016127.P13834326493048626585

`(5^(n+1)-2^(n+1))/3`
-/

namespace A016127.P13834326493048626585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016127.P13834326493048626585

namespace A016127

/-- `(5^(n+1)-2^(n+1))/3` -/
def P13834326493048626585.Spec : Prop :=
  ∀ n, P13834326493048626585.a n = (A016127 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13834326493048626585.correct : P13834326493048626585.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P13834326493048626585.a, A016127.P11311616760606984199.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016127

/-! ## A016127.P10378670785428444183

`9*a(n-1)-24*a(n-2)+20*a(n-3)` with `a(0)=1, a(1)=7, a(2)=39`
-/

namespace A016127.P10378670785428444183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 39] fun n a =>
  9 * a (n - 1) - 24 * a (n - 2) + 20 * a (n - 3)

end

end A016127.P10378670785428444183

namespace A016127

/-- `9*a(n-1)-24*a(n-2)+20*a(n-3)` -/
def P10378670785428444183.Spec : Prop :=
  ∀ n, P10378670785428444183.a n = A016127 n

/-- Found by the tactic `generating_function`. -/
theorem P10378670785428444183.correct : P10378670785428444183.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P10378670785428444183.a, A016127.P11311616760606984199.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016127

/-! ## A016127.P1829259020093716833

`lcm(2, a(n-1))+5^n` with `a(0)=1`
-/

namespace A016127.P1829259020093716833
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 5 ^ n

end

end A016127.P1829259020093716833

namespace A016127

/-- `lcm(2, a(n-1))+5^n` -/
def P1829259020093716833.Spec : Prop :=
  ∀ n, (P1829259020093716833.a n : ℤ) = A016127 n

end A016127

/-! ## A016127.P3860463818262385951

`5^n+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016127.P3860463818262385951
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  5 ^ n + (a (n - 1) + a (n - 1))

end

end A016127.P3860463818262385951

namespace A016127

/-- `5^n+a(n-1)+a(n-1)` -/
def P3860463818262385951.Spec : Prop :=
  ∀ n, (P3860463818262385951.a n : ℤ) = A016127 n

/-- Found by the tactic `generating_function`. -/
theorem P3860463818262385951.correct : P3860463818262385951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P3860463818262385951.a, A016127.P11311616760606984199.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016127

/-! ## A016127.P16177584511164630074

`A083421(n)-a(n-1)` with `a(0)=1`
-/

namespace A016127.P16177584511164630074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A083421 n - a (n - 1)

end

end A016127.P16177584511164630074

namespace A016127

/-- `A083421(n)-a(n-1)` -/
def P16177584511164630074.Spec : Prop :=
  ∀ n, P16177584511164630074.a n = A016127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16177584511164630074.correct : P16177584511164630074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016127] [A016127.P16177584511164630074.a, A016127.P11311616760606984199.a] [A083421, A083421.P1399992890581231993.a]

end A016127

/-! ## A016127.P438241838620657033

`A000079(n)+lcm(5, a(n-1))` with `a(0)=1`
-/

namespace A016127.P438241838620657033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 n + (Int.lcm 5 (a (n - 1)) : ℤ)

end

end A016127.P438241838620657033

namespace A016127

/-- `A000079(n)+lcm(5, a(n-1))` -/
def P438241838620657033.Spec : Prop :=
  ∀ n, P438241838620657033.a n = A016127 n

end A016127

/-! ## A016127.P12074202700598256973

`a(n-1)+A000351(n)+a(n-1)` with `a(0)=1`
-/

namespace A016127.P12074202700598256973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A000351 n + a (n - 1))

end

end A016127.P12074202700598256973

namespace A016127

/-- `a(n-1)+A000351(n)+a(n-1)` -/
def P12074202700598256973.Spec : Prop :=
  ∀ n, P12074202700598256973.a n = A016127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12074202700598256973.correct : P12074202700598256973.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016127] [A016127.P12074202700598256973.a, A016127.P11311616760606984199.a] [A000351, A000351.P3157381177678935815.a]

end A016127

/-! ## A016127.P5093495919801872462

`2*A000351(n)-A247313(n)`
-/

namespace A016127.P5093495919801872462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000351 n - A247313 n

end

end A016127.P5093495919801872462

namespace A016127

/-- `2*A000351(n)-A247313(n)` -/
def P5093495919801872462.Spec : Prop :=
  ∀ n, P5093495919801872462.a n = A016127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5093495919801872462.correct : P5093495919801872462.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016127] [A016127.P5093495919801872462.a, A016127.P11311616760606984199.a] [A000351, A000351.P3157381177678935815.a, A247313, A247313.P13197956833150267392.a]

end A016127

/-! ## A016127.P8474777904626992954

`∑[A084177(n+1)+A084177(n)]`
-/

namespace A016127.P8474777904626992954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084177 (n + 1) + A084177 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016127.P8474777904626992954

namespace A016127

/-- `∑[A084177(n+1)+A084177(n)]` -/
def P8474777904626992954.Spec : Prop :=
  ∀ n, P8474777904626992954.a n = A016127 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8474777904626992954.correct : P8474777904626992954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P8474777904626992954.f1, A016127.P8474777904626992954.a, A016127.P11311616760606984199.a, A084177, A084177.P14172841219317612901.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1] [1, -7, 10] [1, -7, 9, 7, -10] [1, -14, 68, -126, 31, 140, -100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016127

/-! ## A016127.P16276166211440158874

`A084153(n+1)+A084153(n+2)`
-/

namespace A016127.P16276166211440158874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084153 (n + 1) + A084153 (n + 2)

end

end A016127.P16276166211440158874

namespace A016127

/-- `A084153(n+1)+A084153(n+2)` -/
def P16276166211440158874.Spec : Prop :=
  ∀ n, P16276166211440158874.a n = A016127 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16276166211440158874.correct : P16276166211440158874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P16276166211440158874.a, A016127.P11311616760606984199.a, A084153, A084153.P16734708585445801249.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -7, 10] [1, -6, 3, 10] [1, -13, 55, -71, -40, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1] [1, -6, 3, 10] [1, -7, 10] [1, -13, 55, -71, -40, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -6, 3, 10] [1, -7, 10] [1, -13, 55, -71, -40, 100] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016127

/-! ## A016127.P4759956953608627366

`A247313(n+1)-A000079(n+1)`
-/

namespace A016127.P4759956953608627366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247313 (n + 1) - A000079 (n + 1)

end

end A016127.P4759956953608627366

namespace A016127

/-- `A247313(n+1)-A000079(n+1)` -/
def P4759956953608627366.Spec : Prop :=
  ∀ n, P4759956953608627366.a n = A016127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4759956953608627366.correct : P4759956953608627366.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016127] [A016127.P4759956953608627366.a, A016127.P11311616760606984199.a] [A000079, A000079.P10855139691139572931.a, A247313, A247313.P13197956833150267392.a]

end A016127

/-! ## A016127.P7166548829617621161

`A276508(n+1)-A024494(n+1)`
-/

namespace A016127.P7166548829617621161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276508 (n + 1) - A024494 (n + 1)

end

end A016127.P7166548829617621161

namespace A016127

/-- `A276508(n+1)-A024494(n+1)` -/
def P7166548829617621161.Spec : Prop :=
  ∀ n, P7166548829617621161.a n = A016127 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7166548829617621161.correct : P7166548829617621161.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016127, Nat.add_sub_cancel, A016127.P7166548829617621161.a, A016127.P11311616760606984199.a, A024494, A024494.P18240106325134690937.a, A276508, A276508.P6234309613304766583.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -7, 10] [1, -3, 3, -2] [1, -10, 34, -53, 44, -20] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016127

/-! ## A016127.P1738181230028666871

`2*A015531(n+1)-A001045(n+1)`
-/

namespace A016127.P1738181230028666871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A015531 (n + 1) - A001045 (n + 1)

end

end A016127.P1738181230028666871

namespace A016127

/-- `2*A015531(n+1)-A001045(n+1)` -/
def P1738181230028666871.Spec : Prop :=
  ∀ n, P1738181230028666871.a n = A016127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1738181230028666871.correct : P1738181230028666871.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016127] [A016127.P1738181230028666871.a, A016127.P11311616760606984199.a] [A001045, A001045.P7867134490160464591.a, A015531, A015531.P2566892976177731208.a]

end A016127

/-! ## A016127.P16826996633260367708

`A074600(n+1)-2*A247313(n+1)`
-/

namespace A016127.P16826996633260367708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074600 (n + 1) - 2 * A247313 (n + 1)

end

end A016127.P16826996633260367708

namespace A016127

/-- `A074600(n+1)-2*A247313(n+1)` -/
def P16826996633260367708.Spec : Prop :=
  ∀ n, P16826996633260367708.a n = A016127 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16826996633260367708.correct : P16826996633260367708.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016127] [A016127.P16826996633260367708.a, A016127.P11311616760606984199.a] [A074600, A074600.P5556424794481818079.a, A247313, A247313.P13197956833150267392.a]

end A016127

/-!
# A016128: Inverse of 2119th cyclotomic polynomial.

The programs for A016128, the canonical program `A016128.P1838991919088230119` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016128 has offset 0).

The definition of A016128 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 163 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016128.P12046122525094209754

`round(2/(A326594(n)+2))`
-/

namespace A016128.P12046122525094209754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / (A326594 n + 2 : ℚ))

end

end A016128.P12046122525094209754

namespace A016128

/-- `round(2/(A326594(n)+2))` -/
def P12046122525094209754.Spec : Prop :=
  ∀ n, P12046122525094209754.a n = A016128 n

end A016128

/-! ## A016128.P1695547531646599554

`C(n, comp[A351291(n+1)])`
-/

namespace A016128.P1695547531646599554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351291 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016128.P1695547531646599554

namespace A016128

/-- `C(n, comp[A351291(n+1)])` -/
def P1695547531646599554.Spec : Prop :=
  ∀ n, (P1695547531646599554.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P17416674279687868117

`C(n, comp[A317711(n+1)+n+1])`
-/

namespace A016128.P17416674279687868117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317711 (n + 1) + (n + 1 : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016128.P17416674279687868117

namespace A016128

/-- `C(n, comp[A317711(n+1)+n+1])` -/
def P17416674279687868117.Spec : Prop :=
  ∀ n, (P17416674279687868117.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P14673264319062166552

`A019590(A109701(n))`
-/

namespace A016128.P14673264319062166552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (A109701 n).toNat

end

end A016128.P14673264319062166552

namespace A016128

/-- `A019590(A109701(n))` -/
def P14673264319062166552.Spec : Prop :=
  ∀ n, P14673264319062166552.a n = A016128 n

end A016128

/-! ## A016128.P938244529770454570

`A000001(C(2, A326594(n)))`
-/

namespace A016128.P938244529770454570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000001 (Nat.choose 2 (A326594 n).toNat)

end

end A016128.P938244529770454570

namespace A016128

/-- `A000001(C(2, A326594(n)))` -/
def P938244529770454570.Spec : Prop :=
  ∀ n, P938244529770454570.a n = A016128 n

end A016128

/-! ## A016128.P15771353875220490486

`A000014(C(2, A326594(n)))`
-/

namespace A016128.P15771353875220490486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000014 (Nat.choose 2 (A326594 n).toNat)

end

end A016128.P15771353875220490486

namespace A016128

/-- `A000014(C(2, A326594(n)))` -/
def P15771353875220490486.Spec : Prop :=
  ∀ n, P15771353875220490486.a n = A016128 n

end A016128

/-! ## A016128.P9776657571641422276

`A000045(C(2, A326594(n)))`
-/

namespace A016128.P9776657571641422276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (A326594 n).toNat)

end

end A016128.P9776657571641422276

namespace A016128

/-- `A000045(C(2, A326594(n)))` -/
def P9776657571641422276.Spec : Prop :=
  ∀ n, P9776657571641422276.a n = A016128 n

end A016128

/-! ## A016128.P7158441659346891190

`A000120(C(2, A326594(n)))`
-/

namespace A016128.P7158441659346891190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose 2 (A326594 n).toNat)

end

end A016128.P7158441659346891190

namespace A016128

/-- `A000120(C(2, A326594(n)))` -/
def P7158441659346891190.Spec : Prop :=
  ∀ n, P7158441659346891190.a n = A016128 n

end A016128

/-! ## A016128.P6403272743234716689

`A000311(C(2, A326594(n)))`
-/

namespace A016128.P6403272743234716689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000311 (Nat.choose 2 (A326594 n).toNat)

end

end A016128.P6403272743234716689

namespace A016128

/-- `A000311(C(2, A326594(n)))` -/
def P6403272743234716689.Spec : Prop :=
  ∀ n, P6403272743234716689.a n = A016128 n

end A016128

/-! ## A016128.P10849538844899179165

`C(A389101(n), A326594(n))`
-/

namespace A016128.P10849538844899179165
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A389101 n).toNat (A326594 n).toNat

end

end A016128.P10849538844899179165

namespace A016128

/-- `C(A389101(n), A326594(n))` -/
def P10849538844899179165.Spec : Prop :=
  ∀ n, (P10849538844899179165.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P2581558060618106289

`A036987(∑[A051516(3*n+1)]²)`
-/

namespace A016128.P2581558060618106289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051516 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A016128.P2581558060618106289

namespace A016128

/-- `A036987(∑[A051516(3*n+1)]²)` -/
def P2581558060618106289.Spec : Prop :=
  ∀ n, P2581558060618106289.a n = A016128 n

end A016128

/-! ## A016128.P10423476328098122524

`C(A218616(n), A218616(A004885(n+1)))`
-/

namespace A016128.P10423476328098122524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A218616 n).toNat (A218616 (A004885 (n + 1)).toNat).toNat

end

end A016128.P10423476328098122524

namespace A016128

/-- `C(A218616(n), A218616(A004885(n+1)))` -/
def P10423476328098122524.Spec : Prop :=
  ∀ n, (P10423476328098122524.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P1838991919088230119

`C(A051159(A096304(n+1)), A210631(n+1))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A016128

/-- `C(A051159(A096304(n+1)), A210631(n+1))` -/
def P1838991919088230119.Spec : Prop :=
  ∀ n, (P1838991919088230119.a n : ℤ) = A016128 n

theorem P1838991919088230119.correct : P1838991919088230119.Spec := by
  intro n
  simp only [A016128]

end A016128

/-! ## A016128.P16453244733394337949

`C(A231153(n+2), A269725(A231153(n+2)))`
-/

namespace A016128.P16453244733394337949
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A231153 (n + 2)).toNat (A269725 (A231153 (n + 2)).toNat).toNat

end

end A016128.P16453244733394337949

namespace A016128

/-- `C(A231153(n+2), A269725(A231153(n+2)))` -/
def P16453244733394337949.Spec : Prop :=
  ∀ n, (P16453244733394337949.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P11372863164690927942

`C(A060854(A085091(n+4)), A133854(n+1))`
-/

namespace A016128.P11372863164690927942
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A060854 (A085091 (n + 4)).toNat).toNat (A133854 (n + 1)).toNat

end

end A016128.P11372863164690927942

namespace A016128

/-- `C(A060854(A085091(n+4)), A133854(n+1))` -/
def P11372863164690927942.Spec : Prop :=
  ∀ n, (P11372863164690927942.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P242668330509764943

`C(A004526(n+3), A349144(A004526(n+3)))`
-/

namespace A016128.P242668330509764943
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A004526 (n + 3)).toNat (A349144 (A004526 (n + 3)).toNat).toNat

end

end A016128.P242668330509764943

namespace A016128

/-- `C(A004526(n+3), A349144(A004526(n+3)))` -/
def P242668330509764943.Spec : Prop :=
  ∀ n, (P242668330509764943.a n : ℤ) = A016128 n

end A016128

/-! ## A016128.P4165907710006090984

`floor(1/∑[A389755(n+1)])`
-/

namespace A016128.P4165907710006090984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389755 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)⌋

end

end A016128.P4165907710006090984

namespace A016128

/-- `floor(1/∑[A389755(n+1)])` -/
def P4165907710006090984.Spec : Prop :=
  ∀ n, P4165907710006090984.a n = A016128 n

end A016128

/-! ## A016128.P17396549193632585694

`A000120(C(2, A326593(n)))`
-/

namespace A016128.P17396549193632585694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose 2 (A326593 n).toNat)

end

end A016128.P17396549193632585694

namespace A016128

/-- `A000120(C(2, A326593(n)))` -/
def P17396549193632585694.Spec : Prop :=
  ∀ n, P17396549193632585694.a n = A016128 n

end A016128

/-! ## A016128.P7856819074121922250

`A332383(C(2, A326593(n)))`
-/

namespace A016128.P7856819074121922250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332383 (Nat.choose 2 (A326593 n).toNat)

end

end A016128.P7856819074121922250

namespace A016128

/-- `A332383(C(2, A326593(n)))` -/
def P7856819074121922250.Spec : Prop :=
  ∀ n, P7856819074121922250.a n = A016128 n

end A016128

/-!
# A016129: Expansion of 1/((1-2*x)*(1-6*x)).

The programs for A016129, the canonical program `A016129.P10937960504158751688` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016129 has offset 0).

The definition of A016129 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+12x^2))` (program `A016129.P10937960504158751688`, by `A016129.P10937960504158751688.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016129.P10937960504158751688

`ogf(1/(1-8x+12x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016129

/-- `ogf(1/(1-8x+12x^2))` -/
def P10937960504158751688.Spec : Prop :=
  ∀ n, P10937960504158751688.a n = A016129 n

theorem P10937960504158751688.correct : P10937960504158751688.Spec := by
  intro n
  simp only [A016129]

end A016129

/-! ## A016129.P7886823109637273935

`2^(n-1)*(3^(n+1)-1)`
-/

namespace A016129.P7886823109637273935
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((3 ^ (n + 1) : ℤ) - 1 : ℚ)

end

end A016129.P7886823109637273935

namespace A016129

/-- `2^(n-1)*(3^(n+1)-1)` -/
def P7886823109637273935.Spec : Prop :=
  ∀ n, P7886823109637273935.a n = (A016129 n : ℚ)

end A016129

/-! ## A016129.P5430888539380694376

`8*a(n-1)-12*a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A016129.P5430888539380694376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  8 * a (n - 1) - 12 * a (n - 2)

end

end A016129.P5430888539380694376

namespace A016129

/-- `8*a(n-1)-12*a(n-2)` -/
def P5430888539380694376.Spec : Prop :=
  ∀ n, P5430888539380694376.a n = A016129 n

/-- Found by the tactic `generating_function`. -/
theorem P5430888539380694376.correct : P5430888539380694376.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016129, Nat.add_sub_cancel, A016129.P5430888539380694376.a, A016129.P10937960504158751688.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016129

/-! ## A016129.P15065803530449053944

`A071951(C(n+2, 2)+2)`
-/

namespace A016129.P15065803530449053944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071951 (Nat.choose (n + 2) 2 + 2)

end

end A016129.P15065803530449053944

namespace A016129

/-- `A071951(C(n+2, 2)+2)` -/
def P15065803530449053944.Spec : Prop :=
  ∀ n, P15065803530449053944.a n = A016129 n

end A016129

/-! ## A016129.P5549238730456856740

`∑{#}[n, 3^#*2^n]`
-/

namespace A016129.P5549238730456856740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * 2 ^ n

end

end A016129.P5549238730456856740

namespace A016129

/-- `∑{#}[n, 3^#*2^n]` -/
def P5549238730456856740.Spec : Prop :=
  ∀ n, (P5549238730456856740.a n : ℤ) = A016129 n

end A016129

/-! ## A016129.P14896844396038844138

`2*a(n-1)+6^n` with `a(0)=1`
-/

namespace A016129.P14896844396038844138
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 6 ^ n

end

end A016129.P14896844396038844138

namespace A016129

/-- `2*a(n-1)+6^n` -/
def P14896844396038844138.Spec : Prop :=
  ∀ n, (P14896844396038844138.a n : ℤ) = A016129 n

/-- Found by the tactic `generating_function`. -/
theorem P14896844396038844138.correct : P14896844396038844138.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016129, Nat.add_sub_cancel, A016129.P14896844396038844138.a, A016129.P10937960504158751688.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016129

/-! ## A016129.P12397852014476469722

`∑[lcm(2, 3^n)/2]/2^-n`
-/

namespace A016129.P12397852014476469722
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 (3 ^ n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A016129.P12397852014476469722

namespace A016129

/-- `∑[lcm(2, 3^n)/2]/2^-n` -/
def P12397852014476469722.Spec : Prop :=
  ∀ n, P12397852014476469722.a n = (A016129 n : ℚ)

end A016129

/-! ## A016129.P6275436656734337672

`a(n-1)+a(n-1)+6^n` with `a(0)=1`
-/

namespace A016129.P6275436656734337672
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 6 ^ n)

end

end A016129.P6275436656734337672

namespace A016129

/-- `a(n-1)+a(n-1)+6^n` -/
def P6275436656734337672.Spec : Prop :=
  ∀ n, (P6275436656734337672.a n : ℤ) = A016129 n

/-- Found by the tactic `generating_function`. -/
theorem P6275436656734337672.correct : P6275436656734337672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016129, Nat.add_sub_cancel, A016129.P6275436656734337672.a, A016129.P10937960504158751688.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016129

/-! ## A016129.P6946735548445215530

`(lcm(3, floor(3^n/2))+1)/2^-n`
-/

namespace A016129.P6946735548445215530
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 ⌊(3 ^ n : ℚ) / 2⌋ + 1 : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A016129.P6946735548445215530

namespace A016129

/-- `(lcm(3, floor(3^n/2))+1)/2^-n` -/
def P6946735548445215530.Spec : Prop :=
  ∀ n, P6946735548445215530.a n = (A016129 n : ℚ)

end A016129

/-! ## A016129.P8545363273793692078

`(∑[xor(3^n, floor(acot(n)))]+1)/2^-n`
-/

namespace A016129.P8545363273793692078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (3 ^ n : ℤ) ⌊SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A016129.P8545363273793692078

namespace A016129

/-- `(∑[xor(3^n, floor(acot(n)))]+1)/2^-n` -/
def P8545363273793692078.Spec : Prop :=
  ∀ n, P8545363273793692078.a n = (A016129 n : ℚ)

end A016129

/-! ## A016129.P11815614249134387808

`∑[a(n-1)/sqrt(1/9)]/2^-n` with `a(0)=1`
-/

namespace A016129.P11815614249134387808
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) / Real.sqrt ((1 : ℚ) / 9 : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) / ((2 : ℚ) ^ (-(n : ℤ) : ℤ) : ℝ)

end

end A016129.P11815614249134387808

namespace A016129

/-- `∑[a(n-1)/sqrt(1/9)]/2^-n` -/
def P11815614249134387808.Spec : Prop :=
  ∀ n, P11815614249134387808.a n = (A016129 n : ℝ)

end A016129

/-! ## A016129.P6180276786745637296

`a(n-1)+A000400(n)+a(n-1)` with `a(0)=1`
-/

namespace A016129.P6180276786745637296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A000400 n + a (n - 1))

end

end A016129.P6180276786745637296

namespace A016129

/-- `a(n-1)+A000400(n)+a(n-1)` -/
def P6180276786745637296.Spec : Prop :=
  ∀ n, P6180276786745637296.a n = A016129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6180276786745637296.correct : P6180276786745637296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016129] [A016129.P6180276786745637296.a, A016129.P10937960504158751688.a] [A000400, A000400.P10889281521385558416.a]

end A016129

/-! ## A016129.P11877886612196061700

`A081656(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A016129.P11877886612196061700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081656 n - (a (n - 1) + a (n - 1))

end

end A016129.P11877886612196061700

namespace A016129

/-- `A081656(n)-(a(n-1)+a(n-1))` -/
def P11877886612196061700.Spec : Prop :=
  ∀ n, P11877886612196061700.a n = A016129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11877886612196061700.correct : P11877886612196061700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016129] [A016129.P11877886612196061700.a, A016129.P10937960504158751688.a] [A081656, A081656.P9561721470180942876.a]

end A016129

/-! ## A016129.P8413830449324955798

`A248216(n)+A081335(n)`
-/

namespace A016129.P8413830449324955798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248216 n + A081335 n

end

end A016129.P8413830449324955798

namespace A016129

/-- `A248216(n)+A081335(n)` -/
def P8413830449324955798.Spec : Prop :=
  ∀ n, P8413830449324955798.a n = A016129 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8413830449324955798.correct : P8413830449324955798.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016129, Nat.add_sub_cancel, A016129.P8413830449324955798.a, A016129.P10937960504158751688.a, A081335, A081335.P912104034244107122.a, A248216, A248216.P7506271375807777742.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -8, 12] [1] [1, -8, 12] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016129

/-! ## A016129.P17011538211541216091

`A154407(n)-A007283(n)`
-/

namespace A016129.P17011538211541216091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154407 n - A007283 n

end

end A016129.P17011538211541216091

namespace A016129

/-- `A154407(n)-A007283(n)` -/
def P17011538211541216091.Spec : Prop :=
  ∀ n, P17011538211541216091.a n = A016129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17011538211541216091.correct : P17011538211541216091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016129] [A016129.P17011538211541216091.a, A016129.P10937960504158751688.a] [A007283, A007283.P7218590649391847614.a, A154407, A154407.P16534753865339829573.a]

end A016129

/-! ## A016129.P4369350558129833609

`2*A090040(n)-A000079(n)`
-/

namespace A016129.P4369350558129833609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090040 n - A000079 n

end

end A016129.P4369350558129833609

namespace A016129

/-- `2*A090040(n)-A000079(n)` -/
def P4369350558129833609.Spec : Prop :=
  ∀ n, P4369350558129833609.a n = A016129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4369350558129833609.correct : P4369350558129833609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016129] [A016129.P4369350558129833609.a, A016129.P10937960504158751688.a] [A000079, A000079.P10855139691139572931.a, A090040, A090040.P6153241807243021043.a]

end A016129

/-! ## A016129.P13634173186683717309

`A241275(n+1)+∑[A000079(n)]`
-/

namespace A016129.P13634173186683717309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241275 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016129.P13634173186683717309

namespace A016129

/-- `A241275(n+1)+∑[A000079(n)]` -/
def P13634173186683717309.Spec : Prop :=
  ∀ n, P13634173186683717309.a n = A016129 n

end A016129

/-! ## A016129.P3932954402264847961

`A241275(n+1)+A000225(n+1)`
-/

namespace A016129.P3932954402264847961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241275 (n + 1) + A000225 (n + 1)

end

end A016129.P3932954402264847961

namespace A016129

/-- `A241275(n+1)+A000225(n+1)` -/
def P3932954402264847961.Spec : Prop :=
  ∀ n, P3932954402264847961.a n = A016129 n

end A016129

/-! ## A016129.P15170075541190369300

`A059945(n+2)+A003462(n+1)`
-/

namespace A016129.P15170075541190369300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059945 (n + 2) + A003462 (n + 1)

end

end A016129.P15170075541190369300

namespace A016129

/-- `A059945(n+2)+A003462(n+1)` -/
def P15170075541190369300.Spec : Prop :=
  ∀ n, P15170075541190369300.a n = A016129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15170075541190369300.correct : P15170075541190369300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016129] [A016129.P15170075541190369300.a, A016129.P10937960504158751688.a] [A003462, A003462.P13985754852886705544.a, A059945, A059945.P7512434586067567609.a]

end A016129

/-! ## A016129.P5532203629462937147

`A092803(n+1)-A000079(n+1)`
-/

namespace A016129.P5532203629462937147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092803 (n + 1) - A000079 (n + 1)

end

end A016129.P5532203629462937147

namespace A016129

/-- `A092803(n+1)-A000079(n+1)` -/
def P5532203629462937147.Spec : Prop :=
  ∀ n, P5532203629462937147.a n = A016129 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5532203629462937147.correct : P5532203629462937147.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016129] [A016129.P5532203629462937147.a, A016129.P10937960504158751688.a] [A000079, A000079.P10855139691139572931.a, A092803, A092803.P6459068907648682407.a]

end A016129

/-!
# A016130: Expansion of g.f. 1/((1-2*x)*(1-7*x)).

The programs for A016130, the canonical program `A016130.P3892296667253208942` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016130 has offset 0).

The definition of A016130 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-9x+14x^2))` (program `A016130.P3892296667253208942`, by `A016130.P3892296667253208942.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016130.P3892296667253208942

`ogf(1/(1-9x+14x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016130

/-- `ogf(1/(1-9x+14x^2))` -/
def P3892296667253208942.Spec : Prop :=
  ∀ n, P3892296667253208942.a n = A016130 n

theorem P3892296667253208942.correct : P3892296667253208942.Spec := by
  intro n
  simp only [A016130]

end A016130

/-! ## A016130.P1134822904330919760

`7*a(n-1)+2^n` with `a(0)=1`
-/

namespace A016130.P1134822904330919760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  7 * a (n - 1) + 2 ^ n

end

end A016130.P1134822904330919760

namespace A016130

/-- `7*a(n-1)+2^n` -/
def P1134822904330919760.Spec : Prop :=
  ∀ n, (P1134822904330919760.a n : ℤ) = A016130 n

/-- Found by the tactic `generating_function`. -/
theorem P1134822904330919760.correct : P1134822904330919760.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016130, Nat.add_sub_cancel, A016130.P1134822904330919760.a, A016130.P3892296667253208942.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016130

/-! ## A016130.P6219034237497507963

`(7^(n+1)-2^(n+1))/5`
-/

namespace A016130.P6219034237497507963
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 5

end

end A016130.P6219034237497507963

namespace A016130

/-- `(7^(n+1)-2^(n+1))/5` -/
def P6219034237497507963.Spec : Prop :=
  ∀ n, P6219034237497507963.a n = (A016130 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6219034237497507963.correct : P6219034237497507963.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016130, Nat.add_sub_cancel, A016130.P6219034237497507963.a, A016130.P3892296667253208942.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016130

/-! ## A016130.P11589078407353500136

`lcm(2, a(n-1))+7^n` with `a(0)=1`
-/

namespace A016130.P11589078407353500136
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 7 ^ n

end

end A016130.P11589078407353500136

namespace A016130

/-- `lcm(2, a(n-1))+7^n` -/
def P11589078407353500136.Spec : Prop :=
  ∀ n, (P11589078407353500136.a n : ℤ) = A016130 n

end A016130

/-! ## A016130.P12216212615621279077

`7^n+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016130.P12216212615621279077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  7 ^ n + (a (n - 1) + a (n - 1))

end

end A016130.P12216212615621279077

namespace A016130

/-- `7^n+a(n-1)+a(n-1)` -/
def P12216212615621279077.Spec : Prop :=
  ∀ n, (P12216212615621279077.a n : ℤ) = A016130 n

/-- Found by the tactic `generating_function`. -/
theorem P12216212615621279077.correct : P12216212615621279077.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016130, Nat.add_sub_cancel, A016130.P12216212615621279077.a, A016130.P3892296667253208942.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016130

/-! ## A016130.P659530492525289986

`∑{#}[n, C(n, #)*A061801(#)]`
-/

namespace A016130.P659530492525289986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A061801 k

end

end A016130.P659530492525289986

namespace A016130

/-- `∑{#}[n, C(n, #)*A061801(#)]` -/
def P659530492525289986.Spec : Prop :=
  ∀ n, P659530492525289986.a n = A016130 n

end A016130

/-! ## A016130.P15492454091358451380

`∑{#}[n+1, C(n+1, #)*A003464(#)]`
-/

namespace A016130.P15492454091358451380
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A003464 k

end

end A016130.P15492454091358451380

namespace A016130

/-- `∑{#}[n+1, C(n+1, #)*A003464(#)]` -/
def P15492454091358451380.Spec : Prop :=
  ∀ n, P15492454091358451380.a n = A016130 n

end A016130

/-!
# A016131: Expansion of 1/((1-2*x)*(1-8*x)).

The programs for A016131, the canonical program `A016131.P14985716557385400033` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016131 has offset 0).

The definition of A016131 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+16x^2))` (program `A016131.P14985716557385400033`, by `A016131.P14985716557385400033.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016131.P14985716557385400033

`ogf(1/(1-10x+16x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016131

/-- `ogf(1/(1-10x+16x^2))` -/
def P14985716557385400033.Spec : Prop :=
  ∀ n, P14985716557385400033.a n = A016131 n

theorem P14985716557385400033.correct : P14985716557385400033.Spec := by
  intro n
  simp only [A016131]

end A016131

/-! ## A016131.P9715253818641744306

`8*a(n-1)+2^n` with `a(0)=1`
-/

namespace A016131.P9715253818641744306
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) + 2 ^ n

end

end A016131.P9715253818641744306

namespace A016131

/-- `8*a(n-1)+2^n` -/
def P9715253818641744306.Spec : Prop :=
  ∀ n, (P9715253818641744306.a n : ℤ) = A016131 n

/-- Found by the tactic `generating_function`. -/
theorem P9715253818641744306.correct : P9715253818641744306.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016131, Nat.add_sub_cancel, A016131.P9715253818641744306.a, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016131

/-! ## A016131.P13342032184210483994

`(2^(3*n+2)-2^n)/3`
-/

namespace A016131.P13342032184210483994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ (3 * n + 2) : ℤ) - (2 ^ n : ℤ) : ℚ) / 3

end

end A016131.P13342032184210483994

namespace A016131

/-- `(2^(3*n+2)-2^n)/3` -/
def P13342032184210483994.Spec : Prop :=
  ∀ n, P13342032184210483994.a n = (A016131 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13342032184210483994.correct : P13342032184210483994.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016131, Nat.add_sub_cancel, A016131.P13342032184210483994.a, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016131

/-! ## A016131.P3289092528924925544

`A000079(n)*A002450(n+1)`
-/

namespace A016131.P3289092528924925544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A002450 (n + 1)

end

end A016131.P3289092528924925544

namespace A016131

/-- `A000079(n)*A002450(n+1)` -/
def P3289092528924925544.Spec : Prop :=
  ∀ n, P3289092528924925544.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3289092528924925544.correct : P3289092528924925544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P3289092528924925544.a, A016131.P14985716557385400033.a] [A000079, A000079.P10855139691139572931.a, A002450, A002450.P11965591501849022414.a]

end A016131

/-! ## A016131.P15298718521520357056

`C(2^(n+1)+1, 3)`
-/

namespace A016131.P15298718521520357056
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1) + 1) 3

end

end A016131.P15298718521520357056

namespace A016131

/-- `C(2^(n+1)+1, 3)` -/
def P15298718521520357056.Spec : Prop :=
  ∀ n, (P15298718521520357056.a n : ℤ) = A016131 n

/-- Found by the tactic `generating_function`. -/
theorem P15298718521520357056.correct : P15298718521520357056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016131, Nat.add_sub_cancel, A016131.P15298718521520357056.a, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016131

/-! ## A016131.P119861880572500160

`lcm(2^n, ∑[4^n])`
-/

namespace A016131.P119861880572500160
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016131.P119861880572500160

namespace A016131

/-- `lcm(2^n, ∑[4^n])` -/
def P119861880572500160.Spec : Prop :=
  ∀ n, (P119861880572500160.a n : ℤ) = A016131 n

end A016131

/-! ## A016131.P6958096791799245207

`∑{#}[n, 2^(2*#+n)]`
-/

namespace A016131.P6958096791799245207
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (2 * k + n)

end

end A016131.P6958096791799245207

namespace A016131

/-- `∑{#}[n, 2^(2*#+n)]` -/
def P6958096791799245207.Spec : Prop :=
  ∀ n, (P6958096791799245207.a n : ℤ) = A016131 n

end A016131

/-! ## A016131.P2578907066983458790

`or(2*a(n-1), 8^n)` with `a(0)=1`
-/

namespace A016131.P2578907066983458790
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * a (n - 1)) (8 ^ n)

end

end A016131.P2578907066983458790

namespace A016131

/-- `or(2*a(n-1), 8^n)` -/
def P2578907066983458790.Spec : Prop :=
  ∀ n, (P2578907066983458790.a n : ℤ) = A016131 n

end A016131

/-! ## A016131.P5083208351243722607

`xor(2*a(n-1), 8^n)` with `a(0)=1`
-/

namespace A016131.P5083208351243722607
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (2 * a (n - 1)) (8 ^ n)

end

end A016131.P5083208351243722607

namespace A016131

/-- `xor(2*a(n-1), 8^n)` -/
def P5083208351243722607.Spec : Prop :=
  ∀ n, (P5083208351243722607.a n : ℤ) = A016131 n

end A016131

/-! ## A016131.P2579751385729724778

`2*or(4*a(n-1), a(n-1))` with `a(0)=1`
-/

namespace A016131.P2579751385729724778
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * Nat.lor (4 * a (n - 1)) (a (n - 1))

end

end A016131.P2579751385729724778

namespace A016131

/-- `2*or(4*a(n-1), a(n-1))` -/
def P2579751385729724778.Spec : Prop :=
  ∀ n, (P2579751385729724778.a n : ℤ) = A016131 n

end A016131

/-! ## A016131.P11013848538316634832

`a(n-1)+a(n-1)+8^n` with `a(0)=1`
-/

namespace A016131.P11013848538316634832
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 8 ^ n)

end

end A016131.P11013848538316634832

namespace A016131

/-- `a(n-1)+a(n-1)+8^n` -/
def P11013848538316634832.Spec : Prop :=
  ∀ n, (P11013848538316634832.a n : ℤ) = A016131 n

/-- Found by the tactic `generating_function`. -/
theorem P11013848538316634832.correct : P11013848538316634832.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016131, Nat.add_sub_cancel, A016131.P11013848538316634832.a, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016131

/-! ## A016131.P2050689178417137899

`A083333(Δ[n²])`
-/

namespace A016131.P2050689178417137899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083333 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A016131.P2050689178417137899

namespace A016131

/-- `A083333(Δ[n²])` -/
def P2050689178417137899.Spec : Prop :=
  ∀ n, P2050689178417137899.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2050689178417137899.correct : P2050689178417137899.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P2050689178417137899.f1, A016131.P2050689178417137899.a, A016131.P14985716557385400033.a] [A083333, A083333.P9238128976164811416.a]

end A016131

/-! ## A016131.P2396343937654871971

`2^n*A002450(n+1)`
-/

namespace A016131.P2396343937654871971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A002450 (n + 1)

end

end A016131.P2396343937654871971

namespace A016131

/-- `2^n*A002450(n+1)` -/
def P2396343937654871971.Spec : Prop :=
  ∀ n, P2396343937654871971.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2396343937654871971.correct : P2396343937654871971.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P2396343937654871971.a, A016131.P14985716557385400033.a] [A002450, A002450.P11965591501849022414.a]

end A016131

/-! ## A016131.P2607445400483170546

`a(n-1)+A001018(n)+a(n-1)` with `a(0)=1`
-/

namespace A016131.P2607445400483170546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A001018 n + a (n - 1))

end

end A016131.P2607445400483170546

namespace A016131

/-- `a(n-1)+A001018(n)+a(n-1)` -/
def P2607445400483170546.Spec : Prop :=
  ∀ n, P2607445400483170546.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2607445400483170546.correct : P2607445400483170546.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P2607445400483170546.a, A016131.P14985716557385400033.a] [A001018, A001018.P5588564631493008987.a]

end A016131

/-! ## A016131.P17979680143160951221

`A082365(n)-A001045(n)`
-/

namespace A016131.P17979680143160951221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082365 n - A001045 n

end

end A016131.P17979680143160951221

namespace A016131

/-- `A082365(n)-A001045(n)` -/
def P17979680143160951221.Spec : Prop :=
  ∀ n, P17979680143160951221.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17979680143160951221.correct : P17979680143160951221.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P17979680143160951221.a, A016131.P14985716557385400033.a] [A001045, A001045.P7867134490160464591.a, A082365, A082365.P5652296555165269021.a, A015565, A015565.P7794760274078765809.a]

end A016131

/-! ## A016131.P5093658491606169652

`A132397(n)-A078008(n)`
-/

namespace A016131.P5093658491606169652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132397 n - A078008 n

end

end A016131.P5093658491606169652

namespace A016131

/-- `A132397(n)-A078008(n)` -/
def P5093658491606169652.Spec : Prop :=
  ∀ n, P5093658491606169652.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5093658491606169652.correct : P5093658491606169652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P5093658491606169652.a, A016131.P14985716557385400033.a] [A078008, A078008.P1209086084566211837.a, A132397, A132397.P11387017981598604836.a]

end A016131

/-! ## A016131.P5799908762701478982

`A016290(n)-A026740(n+1)`
-/

namespace A016131.P5799908762701478982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016290 n - A026740 (n + 1)

end

end A016131.P5799908762701478982

namespace A016131

/-- `A016290(n)-A026740(n+1)` -/
def P5799908762701478982.Spec : Prop :=
  ∀ n, P5799908762701478982.a n = A016131 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5799908762701478982.correct : P5799908762701478982.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016131, Nat.add_sub_cancel, A016131.P5799908762701478982.a, A016131.P14985716557385400033.a, A016290, A016290.P7348309858514203977.a, A026740, A026740.P6480507900774407034.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 16] [1, -14, 56, -64] [1, -24, 212, -848, 1536, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -14, 56, -64] [1, -10, 16] [1, -24, 212, -848, 1536, -1024] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016131

/-! ## A016131.P3730935500226498650

`2*A082311(n)-A078008(n)`
-/

namespace A016131.P3730935500226498650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A082311 n - A078008 n

end

end A016131.P3730935500226498650

namespace A016131

/-- `2*A082311(n)-A078008(n)` -/
def P3730935500226498650.Spec : Prop :=
  ∀ n, P3730935500226498650.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3730935500226498650.correct : P3730935500226498650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P3730935500226498650.a, A016131.P14985716557385400033.a] [A078008, A078008.P1209086084566211837.a, A082311, A082311.P9938439749026591625.a]

end A016131

/-! ## A016131.P784186672669536189

`A132397(n)-A230096(2*n)`
-/

namespace A016131.P784186672669536189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132397 n - A230096 (2 * n)

end

end A016131.P784186672669536189

namespace A016131

/-- `A132397(n)-A230096(2*n)` -/
def P784186672669536189.Spec : Prop :=
  ∀ n, P784186672669536189.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P784186672669536189.correct : P784186672669536189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P784186672669536189.a, A016131.P14985716557385400033.a] [A132397, A132397.P11387017981598604836.a, A230096, A230096.P6672190863429273403.a]

end A016131

/-! ## A016131.P2884412509218578549

`A000079(n)*A052992(2*n)`
-/

namespace A016131.P2884412509218578549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A052992 (2 * n)

end

end A016131.P2884412509218578549

namespace A016131

/-- `A000079(n)*A052992(2*n)` -/
def P2884412509218578549.Spec : Prop :=
  ∀ n, P2884412509218578549.a n = A016131 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2884412509218578549.correct : P2884412509218578549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016131] [A016131.P2884412509218578549.a, A016131.P14985716557385400033.a] [A000079, A000079.P10855139691139572931.a, A052992, A052992.P16930724636165562146.a]

end A016131

/-!
# A016132: Inverse of 2123rd cyclotomic polynomial.

The programs for A016132, the canonical program `A016132.P8176970911770630062` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016132 has offset 0).

The definition of A016132 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 193 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016132.P11928403046721736750

`A016176(lt[A128049(n), A034810(n+1)])`
-/

namespace A016132.P11928403046721736750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128049 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034810 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016176 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016132.P11928403046721736750

namespace A016132

/-- `A016176(lt[A128049(n), A034810(n+1)])` -/
def P11928403046721736750.Spec : Prop :=
  ∀ n, P11928403046721736750.a n = A016132 n

end A016132

/-! ## A016132.P3095933647433485681

`1-val(A061799(A055647(n+3)), 7)`
-/

namespace A016132.P3095933647433485681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.valuation (A061799 (A055647 (n + 3)).toNat).toNat 7 : ℤ)

end

end A016132.P3095933647433485681

namespace A016132

/-- `1-val(A061799(A055647(n+3)), 7)` -/
def P3095933647433485681.Spec : Prop :=
  ∀ n, P3095933647433485681.a n = A016132 n

end A016132

/-! ## A016132.P1604153929676045767

`C(n, lt[A131338(n+2), 5])`
-/

namespace A016132.P1604153929676045767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131338 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016132.P1604153929676045767

namespace A016132

/-- `C(n, lt[A131338(n+2), 5])` -/
def P1604153929676045767.Spec : Prop :=
  ∀ n, (P1604153929676045767.a n : ℤ) = A016132 n

end A016132

/-! ## A016132.P17528890424410453006

`C(A060240(n), ∑[floor(n/8)])`
-/

namespace A016132.P17528890424410453006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 8⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A060240 n).toNat (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016132.P17528890424410453006

namespace A016132

/-- `C(A060240(n), ∑[floor(n/8)])` -/
def P17528890424410453006.Spec : Prop :=
  ∀ n, (P17528890424410453006.a n : ℤ) = A016132 n

end A016132

/-! ## A016132.P14707386463644738366

`A000010(A109697(n))%2`
-/

namespace A016132.P14707386463644738366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000010 (A109697 n).toNat) 2

end

end A016132.P14707386463644738366

namespace A016132

/-- `A000010(A109697(n))%2` -/
def P14707386463644738366.Spec : Prop :=
  ∀ n, P14707386463644738366.a n = A016132 n

end A016132

/-! ## A016132.P8176970911770630062

`A187034(C(A135585(n), 2))`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A016132

/-- `A187034(C(A135585(n), 2))` -/
def P8176970911770630062.Spec : Prop :=
  ∀ n, P8176970911770630062.a n = A016132 n

theorem P8176970911770630062.correct : P8176970911770630062.Spec := by
  intro n
  simp only [A016132]

end A016132

/-! ## A016132.P3264054644379170439

`A113047(∑[∑[A031346(n)]])`
-/

namespace A016132.P3264054644379170439
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031346 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113047 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016132.P3264054644379170439

namespace A016132

/-- `A113047(∑[∑[A031346(n)]])` -/
def P3264054644379170439.Spec : Prop :=
  ∀ n, P3264054644379170439.a n = A016132 n

end A016132

/-! ## A016132.P4989085547816544137

`A301342(A062790(n+1))*a(n-1)` with `a(0)=1`
-/

namespace A016132.P4989085547816544137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A301342 (A062790 (n + 1)).toNat * a (n - 1)

end

end A016132.P4989085547816544137

namespace A016132

/-- `A301342(A062790(n+1))*a(n-1)` -/
def P4989085547816544137.Spec : Prop :=
  ∀ n, P4989085547816544137.a n = A016132 n

end A016132

/-! ## A016132.P14734285014933176026

`A388072(∏[char[A000040(3*n+5)]+1])`
-/

namespace A016132.P14734285014933176026
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (3 * n + 5)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388072 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A016132.P14734285014933176026

namespace A016132

/-- `A388072(∏[char[A000040(3*n+5)]+1])` -/
def P14734285014933176026.Spec : Prop :=
  ∀ n, P14734285014933176026.a n = A016132 n

end A016132

/-!
# A016133: Expansion of 1/((1-2*x)*(1-9*x)).

The programs for A016133, the canonical program `A016133.P5590822613162043042` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016133 has offset 0).

The definition of A016133 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+18x^2))` (program `A016133.P5590822613162043042`, by `A016133.P5590822613162043042.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016133.P5590822613162043042

`ogf(1/(1-11x+18x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016133

/-- `ogf(1/(1-11x+18x^2))` -/
def P5590822613162043042.Spec : Prop :=
  ∀ n, P5590822613162043042.a n = A016133 n

theorem P5590822613162043042.correct : P5590822613162043042.Spec := by
  intro n
  simp only [A016133]

end A016133

/-! ## A016133.P16838906782053762427

`9*a(n-1)+2^n` with `a(0)=1`
-/

namespace A016133.P16838906782053762427
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) + 2 ^ n

end

end A016133.P16838906782053762427

namespace A016133

/-- `9*a(n-1)+2^n` -/
def P16838906782053762427.Spec : Prop :=
  ∀ n, (P16838906782053762427.a n : ℤ) = A016133 n

/-- Found by the tactic `generating_function`. -/
theorem P16838906782053762427.correct : P16838906782053762427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016133, Nat.add_sub_cancel, A016133.P16838906782053762427.a, A016133.P5590822613162043042.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016133

/-! ## A016133.P2639900532340912366

`9^(n+1)/7-2^(n+1)/7`
-/

namespace A016133.P2639900532340912366
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (9 ^ (n + 1) : ℚ) / 7 - (2 ^ (n + 1) : ℚ) / 7

end

end A016133.P2639900532340912366

namespace A016133

/-- `9^(n+1)/7-2^(n+1)/7` -/
def P2639900532340912366.Spec : Prop :=
  ∀ n, P2639900532340912366.a n = (A016133 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2639900532340912366.correct : P2639900532340912366.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016133, Nat.add_sub_cancel, A016133.P2639900532340912366.a, A016133.P5590822613162043042.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016133

/-! ## A016133.P9704331560411594695

`lcm(2, a(n-1))+9^n` with `a(0)=1`
-/

namespace A016133.P9704331560411594695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 9 ^ n

end

end A016133.P9704331560411594695

namespace A016133

/-- `lcm(2, a(n-1))+9^n` -/
def P9704331560411594695.Spec : Prop :=
  ∀ n, (P9704331560411594695.a n : ℤ) = A016133 n

end A016133

/-! ## A016133.P14718381782859472232

`2^n+a(n-1)/(1/3)²` with `a(0)=1`
-/

namespace A016133.P14718381782859472232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 ^ n : ℚ) + a (n - 1) / ((1 : ℚ) / 3) ^ 2

end

end A016133.P14718381782859472232

namespace A016133

/-- `2^n+a(n-1)/(1/3)²` -/
def P14718381782859472232.Spec : Prop :=
  ∀ n, P14718381782859472232.a n = (A016133 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14718381782859472232.correct : P14718381782859472232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016133, Nat.add_sub_cancel, A016133.P14718381782859472232.a, A016133.P5590822613162043042.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016133

/-! ## A016133.P9718607062881176263

`9^n+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016133.P9718607062881176263
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  9 ^ n + a (n - 1) + a (n - 1)

end

end A016133.P9718607062881176263

namespace A016133

/-- `9^n+a(n-1)+a(n-1)` -/
def P9718607062881176263.Spec : Prop :=
  ∀ n, (P9718607062881176263.a n : ℤ) = A016133 n

/-- Found by the tactic `generating_function`. -/
theorem P9718607062881176263.correct : P9718607062881176263.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016133, Nat.add_sub_cancel, A016133.P9718607062881176263.a, A016133.P5590822613162043042.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016133

/-! ## A016133.P6935815449751620350

`A135247(2*n)`
-/

namespace A016133.P6935815449751620350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135247 (2 * n)

end

end A016133.P6935815449751620350

namespace A016133

/-- `A135247(2*n)` -/
def P6935815449751620350.Spec : Prop :=
  ∀ n, P6935815449751620350.a n = A016133 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6935815449751620350.correct : P6935815449751620350.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016133] [A016133.P6935815449751620350.a, A016133.P5590822613162043042.a] [A135247, A135247.P7324931491348887505.a]

end A016133

/-! ## A016133.P11055029604253212264

`A135247(Δ[n²])/3`
-/

namespace A016133.P11055029604253212264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A135247 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat : ℚ) / 3

end

end A016133.P11055029604253212264

namespace A016133

/-- `A135247(Δ[n²])/3` -/
def P11055029604253212264.Spec : Prop :=
  ∀ n, P11055029604253212264.a n = (A016133 n : ℚ)

end A016133

/-! ## A016133.P12942343562147561305

`∑[A000079(n)/A013708(n)]*A013708(n)`
-/

namespace A016133.P12942343562147561305
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) / (A013708 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A013708 n : ℚ)

end

end A016133.P12942343562147561305

namespace A016133

/-- `∑[A000079(n)/A013708(n)]*A013708(n)` -/
def P12942343562147561305.Spec : Prop :=
  ∀ n, P12942343562147561305.a n = (A016133 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12942343562147561305.correct : P12942343562147561305.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016133] [A016133.P12942343562147561305.f1, A016133.P12942343562147561305.a, A016133.P5590822613162043042.a] [A000079, A000079.P10855139691139572931.a, A013708, A013708.P4928709745318280073.a]

end A016133

/-! ## A016133.P5808915009927667928

`A191465(n+1)/7`
-/

namespace A016133.P5808915009927667928
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191465 (n + 1) : ℚ) / 7

end

end A016133.P5808915009927667928

namespace A016133

/-- `A191465(n+1)/7` -/
def P5808915009927667928.Spec : Prop :=
  ∀ n, P5808915009927667928.a n = (A016133 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5808915009927667928.correct : P5808915009927667928.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016133, Nat.add_sub_cancel, A016133.P5808915009927667928.a, A016133.P5590822613162043042.a, A191465, A191465.P15265810907062890771.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -11, 18] [1] [1, -11, 18] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016133

/-!
# A016134: Expansion of g.f. 1/((1-2*x)*(1-10*x)).

The programs for A016134, the canonical program `A016134.P6392671410781912586` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016134 has offset 0).

The definition of A016134 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+20x^2))` (program `A016134.P6392671410781912586`, by `A016134.P6392671410781912586.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016134.P6392671410781912586

`ogf(1/(1-12x+20x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016134

/-- `ogf(1/(1-12x+20x^2))` -/
def P6392671410781912586.Spec : Prop :=
  ∀ n, P6392671410781912586.a n = A016134 n

theorem P6392671410781912586.correct : P6392671410781912586.Spec := by
  intro n
  simp only [A016134]

end A016134

/-! ## A016134.P17539694068672124643

`(5*10^n-2^n)/4`
-/

namespace A016134.P17539694068672124643
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 10 ^ n : ℤ) - (2 ^ n : ℤ) : ℚ) / 4

end

end A016134.P17539694068672124643

namespace A016134

/-- `(5*10^n-2^n)/4` -/
def P17539694068672124643.Spec : Prop :=
  ∀ n, P17539694068672124643.a n = (A016134 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17539694068672124643.correct : P17539694068672124643.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016134, Nat.add_sub_cancel, A016134.P17539694068672124643.a, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016134

/-! ## A016134.P11493562999087993072

`a(n-1)*10+2^n` with `a(0)=1`
-/

namespace A016134.P11493562999087993072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * 10 + 2 ^ n

end

end A016134.P11493562999087993072

namespace A016134

/-- `a(n-1)*10+2^n` -/
def P11493562999087993072.Spec : Prop :=
  ∀ n, (P11493562999087993072.a n : ℤ) = A016134 n

/-- Found by the tactic `generating_function`. -/
theorem P11493562999087993072.correct : P11493562999087993072.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016134, Nat.add_sub_cancel, A016134.P11493562999087993072.a, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016134

/-! ## A016134.P2066233549097910914

`12*a(n-1)-20*a(n-2)` with `a(0)=1, a(1)=12`
-/

namespace A016134.P2066233549097910914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  12 * a (n - 1) - 20 * a (n - 2)

end

end A016134.P2066233549097910914

namespace A016134

/-- `12*a(n-1)-20*a(n-2)` -/
def P2066233549097910914.Spec : Prop :=
  ∀ n, P2066233549097910914.a n = A016134 n

/-- Found by the tactic `generating_function`. -/
theorem P2066233549097910914.correct : P2066233549097910914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016134, Nat.add_sub_cancel, A016134.P2066233549097910914.a, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016134

/-! ## A016134.P8341337600257496622

`∑{#}[n, 2^n*5^#]`
-/

namespace A016134.P8341337600257496622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ n * 5 ^ k

end

end A016134.P8341337600257496622

namespace A016134

/-- `∑{#}[n, 2^n*5^#]` -/
def P8341337600257496622.Spec : Prop :=
  ∀ n, (P8341337600257496622.a n : ℤ) = A016134 n

end A016134

/-! ## A016134.P8751298639350835680

`2*a(n-1)+10^n` with `a(0)=1`
-/

namespace A016134.P8751298639350835680
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 10 ^ n

end

end A016134.P8751298639350835680

namespace A016134

/-- `2*a(n-1)+10^n` -/
def P8751298639350835680.Spec : Prop :=
  ∀ n, (P8751298639350835680.a n : ℤ) = A016134 n

/-- Found by the tactic `generating_function`. -/
theorem P8751298639350835680.correct : P8751298639350835680.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016134, Nat.add_sub_cancel, A016134.P8751298639350835680.a, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016134

/-! ## A016134.P4050636245805415651

`a(n-1)+a(n-1)+10^n` with `a(0)=1`
-/

namespace A016134.P4050636245805415651
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) + 10 ^ n)

end

end A016134.P4050636245805415651

namespace A016134

/-- `a(n-1)+a(n-1)+10^n` -/
def P4050636245805415651.Spec : Prop :=
  ∀ n, (P4050636245805415651.a n : ℤ) = A016134 n

/-- Found by the tactic `generating_function`. -/
theorem P4050636245805415651.correct : P4050636245805415651.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016134, Nat.add_sub_cancel, A016134.P4050636245805415651.a, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016134

/-! ## A016134.P18400841811896525195

`A011557(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016134.P18400841811896525195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011557 n + 2 * a (n - 1)

end

end A016134.P18400841811896525195

namespace A016134

/-- `A011557(n)+2*a(n-1)` -/
def P18400841811896525195.Spec : Prop :=
  ∀ n, P18400841811896525195.a n = A016134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18400841811896525195.correct : P18400841811896525195.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016134] [A016134.P18400841811896525195.a, A016134.P6392671410781912586.a] [A011557, A011557.P11220211478167790856.a]

end A016134

/-! ## A016134.P16503679064526467507

`A000079(n)+10*a(n-1)` with `a(0)=1`
-/

namespace A016134.P16503679064526467507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 n + 10 * a (n - 1)

end

end A016134.P16503679064526467507

namespace A016134

/-- `A000079(n)+10*a(n-1)` -/
def P16503679064526467507.Spec : Prop :=
  ∀ n, P16503679064526467507.a n = A016134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16503679064526467507.correct : P16503679064526467507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016134] [A016134.P16503679064526467507.a, A016134.P6392671410781912586.a] [A000079, A000079.P10855139691139572931.a]

end A016134

/-! ## A016134.P2935954932607836240

`A000079(n)*A047850(n+1)-A000079(n)`
-/

namespace A016134.P2935954932607836240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A047850 (n + 1) - A000079 n

end

end A016134.P2935954932607836240

namespace A016134

/-- `A000079(n)*A047850(n+1)-A000079(n)` -/
def P2935954932607836240.Spec : Prop :=
  ∀ n, P2935954932607836240.a n = A016134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2935954932607836240.correct : P2935954932607836240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016134] [A016134.P2935954932607836240.a, A016134.P6392671410781912586.a] [A000079, A000079.P10855139691139572931.a, A047850, A047850.P4419354886793222274.a]

end A016134

/-! ## A016134.P10516029031594142026

`(A001045(n+1)+A001045(n))*A003463(n+1)`
-/

namespace A016134.P10516029031594142026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001045 (n + 1) + A001045 n) * A003463 (n + 1)

end

end A016134.P10516029031594142026

namespace A016134

/-- `(A001045(n+1)+A001045(n))*A003463(n+1)` -/
def P10516029031594142026.Spec : Prop :=
  ∀ n, P10516029031594142026.a n = A016134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10516029031594142026.correct : P10516029031594142026.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016134] [A016134.P10516029031594142026.a, A016134.P6392671410781912586.a] [A001045, A001045.P7867134490160464591.a, A003463, A003463.P9179413395597355560.a]

end A016134

/-! ## A016134.P5377496866218893629

`A003463(n+1)+A000225(n)*A003463(n+1)`
-/

namespace A016134.P5377496866218893629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 (n + 1) + A000225 n * A003463 (n + 1)

end

end A016134.P5377496866218893629

namespace A016134

/-- `A003463(n+1)+A000225(n)*A003463(n+1)` -/
def P5377496866218893629.Spec : Prop :=
  ∀ n, P5377496866218893629.a n = A016134 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5377496866218893629.correct : P5377496866218893629.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016134] [A016134.P5377496866218893629.a, A016134.P6392671410781912586.a] [A000225, A000225.P6535533121115206393.a, A003463, A003463.P9179413395597355560.a]

end A016134

/-!
# A016135: Expansion of g.f. 1/((1-2*x)*(1-11*x)).

The programs for A016135, the canonical program `A016135.P11266976335477864340` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016135 has offset 0).

The definition of A016135 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+22x^2))` (program `A016135.P11266976335477864340`, by `A016135.P11266976335477864340.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016135.P11266976335477864340

`ogf(1/(1-13x+22x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016135

/-- `ogf(1/(1-13x+22x^2))` -/
def P11266976335477864340.Spec : Prop :=
  ∀ n, P11266976335477864340.a n = A016135 n

theorem P11266976335477864340.correct : P11266976335477864340.Spec := by
  intro n
  simp only [A016135]

end A016135

/-! ## A016135.P15903905126554617716

`(11^(n+1)-2^(n+1))/9`
-/

namespace A016135.P15903905126554617716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (2 ^ (n + 1) : ℤ) : ℚ) / 9

end

end A016135.P15903905126554617716

namespace A016135

/-- `(11^(n+1)-2^(n+1))/9` -/
def P15903905126554617716.Spec : Prop :=
  ∀ n, P15903905126554617716.a n = (A016135 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15903905126554617716.correct : P15903905126554617716.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016135, Nat.add_sub_cancel, A016135.P15903905126554617716.a, A016135.P11266976335477864340.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016135

/-! ## A016135.P4891304771623436382

`13*a(n-1)-22*a(n-2)` with `a(0)=1, a(1)=13`
-/

namespace A016135.P4891304771623436382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  13 * a (n - 1) - 22 * a (n - 2)

end

end A016135.P4891304771623436382

namespace A016135

/-- `13*a(n-1)-22*a(n-2)` -/
def P4891304771623436382.Spec : Prop :=
  ∀ n, P4891304771623436382.a n = A016135 n

/-- Found by the tactic `generating_function`. -/
theorem P4891304771623436382.correct : P4891304771623436382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016135, Nat.add_sub_cancel, A016135.P4891304771623436382.a, A016135.P11266976335477864340.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016135

/-! ## A016135.P12049260565263083658

`2*a(n-1)+11^n` with `a(0)=1`
-/

namespace A016135.P12049260565263083658
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + 11 ^ n

end

end A016135.P12049260565263083658

namespace A016135

/-- `2*a(n-1)+11^n` -/
def P12049260565263083658.Spec : Prop :=
  ∀ n, (P12049260565263083658.a n : ℤ) = A016135 n

/-- Found by the tactic `generating_function`. -/
theorem P12049260565263083658.correct : P12049260565263083658.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016135, Nat.add_sub_cancel, A016135.P12049260565263083658.a, A016135.P11266976335477864340.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016135

/-! ## A016135.P16376175884904998907

`lcm(2, a(n-1))+11^n` with `a(0)=1`
-/

namespace A016135.P16376175884904998907
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (a (n - 1)) + 11 ^ n

end

end A016135.P16376175884904998907

namespace A016135

/-- `lcm(2, a(n-1))+11^n` -/
def P16376175884904998907.Spec : Prop :=
  ∀ n, (P16376175884904998907.a n : ℤ) = A016135 n

end A016135

/-! ## A016135.P4409853607415142146

`11^n+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016135.P4409853607415142146
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 ^ n + (a (n - 1) + a (n - 1))

end

end A016135.P4409853607415142146

namespace A016135

/-- `11^n+a(n-1)+a(n-1)` -/
def P4409853607415142146.Spec : Prop :=
  ∀ n, (P4409853607415142146.a n : ℤ) = A016135 n

/-- Found by the tactic `generating_function`. -/
theorem P4409853607415142146.correct : P4409853607415142146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016135, Nat.add_sub_cancel, A016135.P4409853607415142146.a, A016135.P11266976335477864340.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016135

/-! ## A016135.P1274685776039350062

`A001020(n)+2*a(n-1)` with `a(0)=1`
-/

namespace A016135.P1274685776039350062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001020 n + 2 * a (n - 1)

end

end A016135.P1274685776039350062

namespace A016135

/-- `A001020(n)+2*a(n-1)` -/
def P1274685776039350062.Spec : Prop :=
  ∀ n, P1274685776039350062.a n = A016135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1274685776039350062.correct : P1274685776039350062.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016135] [A016135.P1274685776039350062.a, A016135.P11266976335477864340.a] [A001020, A001020.P6110418391945528251.a]

end A016135

/-! ## A016135.P975951535335580367

`A000079(n)+11*a(n-1)` with `a(0)=1`
-/

namespace A016135.P975951535335580367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000079 n + 11 * a (n - 1)

end

end A016135.P975951535335580367

namespace A016135

/-- `A000079(n)+11*a(n-1)` -/
def P975951535335580367.Spec : Prop :=
  ∀ n, P975951535335580367.a n = A016135 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P975951535335580367.correct : P975951535335580367.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016135] [A016135.P975951535335580367.a, A016135.P11266976335477864340.a] [A000079, A000079.P10855139691139572931.a]

end A016135

/-!
# A016136: Expansion of 1/((1-2*x)*(1-12*x)).

The programs for A016136, the canonical program `A016136.P1139936891097867026` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016136 has offset 0).

The definition of A016136 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+24x^2))` (program `A016136.P1139936891097867026`, by `A016136.P1139936891097867026.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016136.P1139936891097867026

`ogf(1/(1-14x+24x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016136

/-- `ogf(1/(1-14x+24x^2))` -/
def P1139936891097867026.Spec : Prop :=
  ∀ n, P1139936891097867026.a n = A016136 n

theorem P1139936891097867026.correct : P1139936891097867026.Spec := by
  intro n
  simp only [A016136]

end A016136

/-! ## A016136.P13517743094927333613

`∑{#}[n, 2^(n+#)*3^#]`
-/

namespace A016136.P13517743094927333613
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ (n + k) * 3 ^ k

end

end A016136.P13517743094927333613

namespace A016136

/-- `∑{#}[n, 2^(n+#)*3^#]` -/
def P13517743094927333613.Spec : Prop :=
  ∀ n, (P13517743094927333613.a n : ℤ) = A016136 n

end A016136

/-! ## A016136.P14738534416873467134

`14*a(n-1)-24*a(n-2)` with `a(0)=1, a(1)=14`
-/

namespace A016136.P14738534416873467134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  14 * a (n - 1) - 24 * a (n - 2)

end

end A016136.P14738534416873467134

namespace A016136

/-- `14*a(n-1)-24*a(n-2)` -/
def P14738534416873467134.Spec : Prop :=
  ∀ n, P14738534416873467134.a n = A016136 n

/-- Found by the tactic `generating_function`. -/
theorem P14738534416873467134.correct : P14738534416873467134.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016136, Nat.add_sub_cancel, A016136.P14738534416873467134.a, A016136.P1139936891097867026.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016136

/-! ## A016136.P2412104561228366640

`2^n*(6^(n+1)-1)/5`
-/

namespace A016136.P2412104561228366640
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 ^ n : ℤ) * ((6 ^ (n + 1) : ℤ) - 1) : ℚ) / 5

end

end A016136.P2412104561228366640

namespace A016136

/-- `2^n*(6^(n+1)-1)/5` -/
def P2412104561228366640.Spec : Prop :=
  ∀ n, P2412104561228366640.a n = (A016136 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2412104561228366640.correct : P2412104561228366640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016136, Nat.add_sub_cancel, A016136.P2412104561228366640.a, A016136.P1139936891097867026.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016136

/-! ## A016136.P4264849868026325238

`lcm(2^n, ∑[6^n])`
-/

namespace A016136.P4264849868026325238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016136.P4264849868026325238

namespace A016136

/-- `lcm(2^n, ∑[6^n])` -/
def P4264849868026325238.Spec : Prop :=
  ∀ n, (P4264849868026325238.a n : ℤ) = A016136 n

end A016136

/-! ## A016136.P16589165560938636668

`2^n+12*a(n-1)` with `a(0)=1`
-/

namespace A016136.P16589165560938636668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 ^ n + 12 * a (n - 1)

end

end A016136.P16589165560938636668

namespace A016136

/-- `2^n+12*a(n-1)` -/
def P16589165560938636668.Spec : Prop :=
  ∀ n, (P16589165560938636668.a n : ℤ) = A016136 n

/-- Found by the tactic `generating_function`. -/
theorem P16589165560938636668.correct : P16589165560938636668.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016136, Nat.add_sub_cancel, A016136.P16589165560938636668.a, A016136.P1139936891097867026.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016136

/-! ## A016136.P8628319257097968952

`or(12*a(n-1), 2^n)` with `a(0)=1`
-/

namespace A016136.P8628319257097968952
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (12 * a (n - 1)) (2 ^ n)

end

end A016136.P8628319257097968952

namespace A016136

/-- `or(12*a(n-1), 2^n)` -/
def P8628319257097968952.Spec : Prop :=
  ∀ n, (P8628319257097968952.a n : ℤ) = A016136 n

end A016136

/-! ## A016136.P16984822041553336385

`xor(12*a(n-1), 2^n)` with `a(0)=1`
-/

namespace A016136.P16984822041553336385
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (12 * a (n - 1)) (2 ^ n)

end

end A016136.P16984822041553336385

namespace A016136

/-- `xor(12*a(n-1), 2^n)` -/
def P16984822041553336385.Spec : Prop :=
  ∀ n, (P16984822041553336385.a n : ℤ) = A016136 n

end A016136

/-! ## A016136.P5213784487675234153

`a(n-1)+A001021(n)+a(n-1)` with `a(0)=1`
-/

namespace A016136.P5213784487675234153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A001021 n + a (n - 1))

end

end A016136.P5213784487675234153

namespace A016136

/-- `a(n-1)+A001021(n)+a(n-1)` -/
def P5213784487675234153.Spec : Prop :=
  ∀ n, P5213784487675234153.a n = A016136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5213784487675234153.correct : P5213784487675234153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016136] [A016136.P5213784487675234153.a, A016136.P1139936891097867026.a] [A001021, A001021.P13459149055597848017.a]

end A016136

/-! ## A016136.P11391969186707280264

`A000079(n)*A047851(n+1)-A000079(n)`
-/

namespace A016136.P11391969186707280264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A047851 (n + 1) - A000079 n

end

end A016136.P11391969186707280264

namespace A016136

/-- `A000079(n)*A047851(n+1)-A000079(n)` -/
def P11391969186707280264.Spec : Prop :=
  ∀ n, P11391969186707280264.a n = A016136 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11391969186707280264.correct : P11391969186707280264.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016136] [A016136.P11391969186707280264.a, A016136.P1139936891097867026.a] [A000079, A000079.P10855139691139572931.a, A047851, A047851.P1255527301914215621.a]

end A016136

/-!
# A016137: Expansion of 1/((1-3*x)*(1-6*x)).

The programs for A016137, the canonical program `A016137.P7110789781281524155` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016137 has offset 0).

The definition of A016137 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-9x+18x^2))` (program `A016137.P7110789781281524155`, by `A016137.P7110789781281524155.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016137.P7110789781281524155

`ogf(1/(1-9x+18x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016137

/-- `ogf(1/(1-9x+18x^2))` -/
def P7110789781281524155.Spec : Prop :=
  ∀ n, P7110789781281524155.a n = A016137 n

theorem P7110789781281524155.correct : P7110789781281524155.Spec := by
  intro n
  simp only [A016137]

end A016137

/-! ## A016137.P6245206813600161382

`2*6^n-3^n`
-/

namespace A016137.P6245206813600161382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * 6 ^ n : ℤ) - (3 ^ n : ℤ)

end

end A016137.P6245206813600161382

namespace A016137

/-- `2*6^n-3^n` -/
def P6245206813600161382.Spec : Prop :=
  ∀ n, P6245206813600161382.a n = A016137 n

/-- Found by the tactic `generating_function`. -/
theorem P6245206813600161382.correct : P6245206813600161382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016137, Nat.add_sub_cancel, A016137.P6245206813600161382.a, A016137.P7110789781281524155.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016137

/-! ## A016137.P3876901021961899209

`∑{#}[n, A100852(C(n+1, 2)+#)]`
-/

namespace A016137.P3876901021961899209
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A100852 (Nat.choose (n + 1) 2 + k)

end

end A016137.P3876901021961899209

namespace A016137

/-- `∑{#}[n, A100852(C(n+1, 2)+#)]` -/
def P3876901021961899209.Spec : Prop :=
  ∀ n, P3876901021961899209.a n = A016137 n

end A016137

/-! ## A016137.P13731161616911600786

`9*a(n-1)-18*a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A016137.P13731161616911600786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  9 * a (n - 1) - 18 * a (n - 2)

end

end A016137.P13731161616911600786

namespace A016137

/-- `9*a(n-1)-18*a(n-2)` -/
def P13731161616911600786.Spec : Prop :=
  ∀ n, P13731161616911600786.a n = A016137 n

/-- Found by the tactic `generating_function`. -/
theorem P13731161616911600786.correct : P13731161616911600786.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016137, Nat.add_sub_cancel, A016137.P13731161616911600786.a, A016137.P7110789781281524155.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016137

/-! ## A016137.P2529443030546873180

`∑{#}[n, 2^#*3^n]`
-/

namespace A016137.P2529443030546873180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * 3 ^ n

end

end A016137.P2529443030546873180

namespace A016137

/-- `∑{#}[n, 2^#*3^n]` -/
def P2529443030546873180.Spec : Prop :=
  ∀ n, (P2529443030546873180.a n : ℤ) = A016137 n

end A016137

/-! ## A016137.P14736782126761494751

`3^n*or(1, ∑[2^n])`
-/

namespace A016137.P14736782126761494751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n * Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016137.P14736782126761494751

namespace A016137

/-- `3^n*or(1, ∑[2^n])` -/
def P14736782126761494751.Spec : Prop :=
  ∀ n, (P14736782126761494751.a n : ℤ) = A016137 n

end A016137

/-! ## A016137.P16258911301587393497

`∑[2^n]/tan(acot(3^n))`
-/

namespace A016137.P16258911301587393497
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.tan (SequenceMachineLib.acot (3 ^ n : ℝ))

end

end A016137.P16258911301587393497

namespace A016137

/-- `∑[2^n]/tan(acot(3^n))` -/
def P16258911301587393497.Spec : Prop :=
  ∀ n, P16258911301587393497.a n = (A016137 n : ℝ)

end A016137

/-! ## A016137.P16512822226014131611

`3^n*A126646(n)`
-/

namespace A016137.P16512822226014131611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A126646 n

end

end A016137.P16512822226014131611

namespace A016137

/-- `3^n*A126646(n)` -/
def P16512822226014131611.Spec : Prop :=
  ∀ n, P16512822226014131611.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16512822226014131611.correct : P16512822226014131611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P16512822226014131611.a, A016137.P7110789781281524155.a] [A126646, A126646.P3746310572697910447.a]

end A016137

/-! ## A016137.P12226462329169303050

`3^n*A000225(n+1)`
-/

namespace A016137.P12226462329169303050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A000225 (n + 1)

end

end A016137.P12226462329169303050

namespace A016137

/-- `3^n*A000225(n+1)` -/
def P12226462329169303050.Spec : Prop :=
  ∀ n, P12226462329169303050.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12226462329169303050.correct : P12226462329169303050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P12226462329169303050.a, A016137.P7110789781281524155.a] [A000225, A000225.P6535533121115206393.a]

end A016137

/-! ## A016137.P7020400659745227934

`3^n*A255047(n+1)`
-/

namespace A016137.P7020400659745227934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A255047 (n + 1)

end

end A016137.P7020400659745227934

namespace A016137

/-- `3^n*A255047(n+1)` -/
def P7020400659745227934.Spec : Prop :=
  ∀ n, P7020400659745227934.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7020400659745227934.correct : P7020400659745227934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P7020400659745227934.a, A016137.P7110789781281524155.a] [A255047, A255047.P15151361186674472798.a]

end A016137

/-! ## A016137.P16469272588141298703

`∑[A000079(n)]/3^-n`
-/

namespace A016137.P16469272588141298703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (3 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A016137.P16469272588141298703

namespace A016137

/-- `∑[A000079(n)]/3^-n` -/
def P16469272588141298703.Spec : Prop :=
  ∀ n, P16469272588141298703.a n = (A016137 n : ℚ)

end A016137

/-! ## A016137.P6894869422509135548

`∑[A025192(n)*A052549(n)]`
-/

namespace A016137.P6894869422509135548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 n * A052549 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016137.P6894869422509135548

namespace A016137

/-- `∑[A025192(n)*A052549(n)]` -/
def P6894869422509135548.Spec : Prop :=
  ∀ n, P6894869422509135548.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6894869422509135548.correct : P6894869422509135548.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P6894869422509135548.f1, A016137.P6894869422509135548.a, A016137.P7110789781281524155.a] [A025192, A025192.P8781029619259186440.a, A052549, A052549.P17972618579142578720.a]

end A016137

/-! ## A016137.P473461534709337186

`record[A098355(n)*A130330(n)]`
-/

namespace A016137.P473461534709337186
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098355 n * A130330 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016137.P473461534709337186

namespace A016137

/-- `record[A098355(n)*A130330(n)]` -/
def P473461534709337186.Spec : Prop :=
  ∀ n, P473461534709337186.a n = A016137 n

end A016137

/-! ## A016137.P224268582235989822

`record[A130330(n)*A140303(n)]`
-/

namespace A016137.P224268582235989822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130330 n * A140303 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016137.P224268582235989822

namespace A016137

/-- `record[A130330(n)*A140303(n)]` -/
def P224268582235989822.Spec : Prop :=
  ∀ n, P224268582235989822.a n = A016137 n

end A016137

/-! ## A016137.P11783439730001966008

`record[A130330(n)*A175840(n)]`
-/

namespace A016137.P11783439730001966008
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130330 n * A175840 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016137.P11783439730001966008

namespace A016137

/-- `record[A130330(n)*A175840(n)]` -/
def P11783439730001966008.Spec : Prop :=
  ∀ n, P11783439730001966008.a n = A016137 n

end A016137

/-! ## A016137.P1511449523098242787

`A000225(n+1)*A000244(n)`
-/

namespace A016137.P1511449523098242787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A000244 n

end

end A016137.P1511449523098242787

namespace A016137

/-- `A000225(n+1)*A000244(n)` -/
def P1511449523098242787.Spec : Prop :=
  ∀ n, P1511449523098242787.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1511449523098242787.correct : P1511449523098242787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P1511449523098242787.a, A016137.P7110789781281524155.a] [A000225, A000225.P6535533121115206393.a, A000244, A000244.P17162167222172810417.a]

end A016137

/-! ## A016137.P11641160674777084315

`A000244(n)*A077896(2*n)`
-/

namespace A016137.P11641160674777084315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A077896 (2 * n)

end

end A016137.P11641160674777084315

namespace A016137

/-- `A000244(n)*A077896(2*n)` -/
def P11641160674777084315.Spec : Prop :=
  ∀ n, P11641160674777084315.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11641160674777084315.correct : P11641160674777084315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P11641160674777084315.a, A016137.P7110789781281524155.a] [A000244, A000244.P17162167222172810417.a, A077896, A077896.P14909277501683933715.a]

end A016137

/-! ## A016137.P11283123114488712015

`A000225(n+1)*A038754(2*n)`
-/

namespace A016137.P11283123114488712015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A038754 (2 * n)

end

end A016137.P11283123114488712015

namespace A016137

/-- `A000225(n+1)*A038754(2*n)` -/
def P11283123114488712015.Spec : Prop :=
  ∀ n, P11283123114488712015.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11283123114488712015.correct : P11283123114488712015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P11283123114488712015.a, A016137.P7110789781281524155.a] [A000225, A000225.P6535533121115206393.a, A038754, A038754.P7116722868587840909.a]

end A016137

/-! ## A016137.P4481397606912524583

`A052955(2*n)*A133494(n+1)`
-/

namespace A016137.P4481397606912524583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052955 (2 * n) * A133494 (n + 1)

end

end A016137.P4481397606912524583

namespace A016137

/-- `A052955(2*n)*A133494(n+1)` -/
def P4481397606912524583.Spec : Prop :=
  ∀ n, P4481397606912524583.a n = A016137 n

end A016137

/-! ## A016137.P13445202554198270895

`A052551(2*n)*A182522(2*n+1)`
-/

namespace A016137.P13445202554198270895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052551 (2 * n) * A182522 (2 * n + 1)

end

end A016137.P13445202554198270895

namespace A016137

/-- `A052551(2*n)*A182522(2*n+1)` -/
def P13445202554198270895.Spec : Prop :=
  ∀ n, P13445202554198270895.a n = A016137 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13445202554198270895.correct : P13445202554198270895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016137] [A016137.P13445202554198270895.a, A016137.P7110789781281524155.a] [A052551, A052551.P12451787209951696191.a, A182522, A182522.P14682687547002529594.a]

end A016137

/-!
# A016138: Expansion of 1/((1-3*x)*(1-7*x)).

The programs for A016138, the canonical program `A016138.P16394303589190341108` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016138 has offset 0).

The definition of A016138 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+21x^2))` (program `A016138.P16394303589190341108`, by `A016138.P16394303589190341108.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016138.P16394303589190341108

`ogf(1/(1-10x+21x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016138

/-- `ogf(1/(1-10x+21x^2))` -/
def P16394303589190341108.Spec : Prop :=
  ∀ n, P16394303589190341108.a n = A016138 n

theorem P16394303589190341108.correct : P16394303589190341108.Spec := by
  intro n
  simp only [A016138]

end A016138

/-! ## A016138.P14422069641619528069

`(7^(n+1)-3^(n+1))/4`
-/

namespace A016138.P14422069641619528069
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ) : ℚ) / 4

end

end A016138.P14422069641619528069

namespace A016138

/-- `(7^(n+1)-3^(n+1))/4` -/
def P14422069641619528069.Spec : Prop :=
  ∀ n, P14422069641619528069.a n = (A016138 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14422069641619528069.correct : P14422069641619528069.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016138, Nat.add_sub_cancel, A016138.P14422069641619528069.a, A016138.P16394303589190341108.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016138

/-! ## A016138.P17527774173746458049

`10*a(n-1)-21*a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A016138.P17527774173746458049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  10 * a (n - 1) - 21 * a (n - 2)

end

end A016138.P17527774173746458049

namespace A016138

/-- `10*a(n-1)-21*a(n-2)` -/
def P17527774173746458049.Spec : Prop :=
  ∀ n, P17527774173746458049.a n = A016138 n

/-- Found by the tactic `generating_function`. -/
theorem P17527774173746458049.correct : P17527774173746458049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016138, Nat.add_sub_cancel, A016138.P17527774173746458049.a, A016138.P16394303589190341108.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016138

/-! ## A016138.P8954508207343634452

`3*a(n-1)+7^n` with `a(0)=1`
-/

namespace A016138.P8954508207343634452
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 7 ^ n

end

end A016138.P8954508207343634452

namespace A016138

/-- `3*a(n-1)+7^n` -/
def P8954508207343634452.Spec : Prop :=
  ∀ n, (P8954508207343634452.a n : ℤ) = A016138 n

/-- Found by the tactic `generating_function`. -/
theorem P8954508207343634452.correct : P8954508207343634452.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016138, Nat.add_sub_cancel, A016138.P8954508207343634452.a, A016138.P16394303589190341108.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016138

/-! ## A016138.P17307456287995202128

`lcm(3, a(n-1))+7^n` with `a(0)=1`
-/

namespace A016138.P17307456287995202128
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (a (n - 1)) + 7 ^ n

end

end A016138.P17307456287995202128

namespace A016138

/-- `lcm(3, a(n-1))+7^n` -/
def P17307456287995202128.Spec : Prop :=
  ∀ n, (P17307456287995202128.a n : ℤ) = A016138 n

end A016138

/-! ## A016138.P7225229736219263110

`∑{#}[n, 3^#*7^(n-#)]`
-/

namespace A016138.P7225229736219263110
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k : ℚ) * (7 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016138.P7225229736219263110

namespace A016138

/-- `∑{#}[n, 3^#*7^(n-#)]` -/
def P7225229736219263110.Spec : Prop :=
  ∀ n, P7225229736219263110.a n = (A016138 n : ℚ)

end A016138

/-! ## A016138.P1420465264594220451

`∑[A165147(n)]`
-/

namespace A016138.P1420465264594220451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165147 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016138.P1420465264594220451

namespace A016138

/-- `∑[A165147(n)]` -/
def P1420465264594220451.Spec : Prop :=
  ∀ n, P1420465264594220451.a n = A016138 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1420465264594220451.correct : P1420465264594220451.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016138, Nat.add_sub_cancel, A016138.P1420465264594220451.f1, A016138.P1420465264594220451.a, A016138.P16394303589190341108.a, A165147, A165147.P4868264087400839866.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -10, 21] [1, -1] [1, -11, 31, -21] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016138

/-! ## A016138.P9685610341152509322

`∑[A199417(n)-A007051(n)]`
-/

namespace A016138.P9685610341152509322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199417 n - A007051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016138.P9685610341152509322

namespace A016138

/-- `∑[A199417(n)-A007051(n)]` -/
def P9685610341152509322.Spec : Prop :=
  ∀ n, P9685610341152509322.a n = A016138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9685610341152509322.correct : P9685610341152509322.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016138] [A016138.P9685610341152509322.f1, A016138.P9685610341152509322.a, A016138.P16394303589190341108.a] [A007051, A007051.P7538091996316338365.a, A199417, A199417.P4796294185682153727.a]

end A016138

/-! ## A016138.P2612481707057918735

`∑[A000420(n)+A190541(n)/2]`
-/

namespace A016138.P2612481707057918735
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000420 n : ℚ) + (A190541 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016138.P2612481707057918735

namespace A016138

/-- `∑[A000420(n)+A190541(n)/2]` -/
def P2612481707057918735.Spec : Prop :=
  ∀ n, P2612481707057918735.a n = (A016138 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2612481707057918735.correct : P2612481707057918735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016138] [A016138.P2612481707057918735.f1, A016138.P2612481707057918735.a, A016138.P16394303589190341108.a] [A000420, A000420.P3695589171832359676.a, A190541, A190541.P13360383706899015187.a]

end A016138

/-! ## A016138.P8894307751736396163

`∑[A000420(n)/A000244(n)]*A000244(n)`
-/

namespace A016138.P8894307751736396163
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000420 n : ℚ) / (A000244 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000244 n : ℚ)

end

end A016138.P8894307751736396163

namespace A016138

/-- `∑[A000420(n)/A000244(n)]*A000244(n)` -/
def P8894307751736396163.Spec : Prop :=
  ∀ n, P8894307751736396163.a n = (A016138 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8894307751736396163.correct : P8894307751736396163.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016138] [A016138.P8894307751736396163.f1, A016138.P8894307751736396163.a, A016138.P16394303589190341108.a] [A000244, A000244.P17162167222172810417.a, A000420, A000420.P3695589171832359676.a]

end A016138

/-! ## A016138.P6893014911661956295

`A015552(n+1)+A015552(n+1)-A015518(n+1)`
-/

namespace A016138.P6893014911661956295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015552 (n + 1) + (A015552 (n + 1) - A015518 (n + 1))

end

end A016138.P6893014911661956295

namespace A016138

/-- `A015552(n+1)+A015552(n+1)-A015518(n+1)` -/
def P6893014911661956295.Spec : Prop :=
  ∀ n, P6893014911661956295.a n = A016138 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6893014911661956295.correct : P6893014911661956295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016138] [A016138.P6893014911661956295.a, A016138.P16394303589190341108.a] [A015518, A015518.P6264788535366608161.a, A015552, A015552.P4069390723954488205.a]

end A016138

/-! ## A016138.P12205459719958785526

`Δ[A346796(n+1)/2]`
-/

namespace A016138.P12205459719958785526
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A346796 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016138.P12205459719958785526

namespace A016138

/-- `Δ[A346796(n+1)/2]` -/
def P12205459719958785526.Spec : Prop :=
  ∀ n, P12205459719958785526.a n = (A016138 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12205459719958785526.correct : P12205459719958785526.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016138, Nat.add_sub_cancel, A016138.P12205459719958785526.f1, A016138.P12205459719958785526.a, A016138.P16394303589190341108.a, A346796, A346796.P6494656761709956644.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 21] [1, -11, 31, -21] [1, -21, 162, -562, 861, -441] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016138

/-! ## A016138.P12774335518578832312

`∑[abs(Δ[A190541(n)/4])]`
-/

namespace A016138.P12774335518578832312
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190541 n : ℚ) / 4

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016138.P12774335518578832312

namespace A016138

/-- `∑[abs(Δ[A190541(n)/4])]` -/
def P12774335518578832312.Spec : Prop :=
  ∀ n, P12774335518578832312.a n = (A016138 n : ℚ)

end A016138

/-!
# A016139: Inverse of 2130th cyclotomic polynomial.

The programs for A016139, there is no canonical definition to state claims against.
-/

/-! ## A016139.P14754035553528956801

`A014560(∑[A302998(n)])*A014579(n)`
-/

namespace A016139.P14754035553528956801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302998 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014560 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A014579 n

end

end A016139.P14754035553528956801

/-! ## A016139.P11966478203421465976

`A015299(lt[A364544((n+1)%3+n), A045918(n)])`
-/

namespace A016139.P11966478203421465976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364544 ((n + 1) % 3 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015299 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016139.P11966478203421465976

/-! ## A016139.P4856056057056318700

`A015299(lt[A364544(1+n), A045918(n)])`
-/

namespace A016139.P4856056057056318700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364544 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045918 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015299 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016139.P4856056057056318700

/-! ## A016139.P8562867072436134002

`A014579(n)*A014592(A325163(n+1))`
-/

namespace A016139.P8562867072436134002
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014579 n * A014592 (A325163 (n + 1)).toNat

end

end A016139.P8562867072436134002

/-!
# A016140: Expansion of 1/((1-3*x)*(1-8*x)).

The programs for A016140, the canonical program `A016140.P9756361888958634665` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016140 has offset 0).

The definition of A016140 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+24x^2))` (program `A016140.P9756361888958634665`, by `A016140.P9756361888958634665.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016140.P9756361888958634665

`ogf(1/(1-11x+24x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016140

/-- `ogf(1/(1-11x+24x^2))` -/
def P9756361888958634665.Spec : Prop :=
  ∀ n, P9756361888958634665.a n = A016140 n

theorem P9756361888958634665.correct : P9756361888958634665.Spec := by
  intro n
  simp only [A016140]

end A016140

/-! ## A016140.P2778918463246575270

`3*a(n-1)+8^n` with `a(0)=1`
-/

namespace A016140.P2778918463246575270
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 8 ^ n

end

end A016140.P2778918463246575270

namespace A016140

/-- `3*a(n-1)+8^n` -/
def P2778918463246575270.Spec : Prop :=
  ∀ n, (P2778918463246575270.a n : ℤ) = A016140 n

/-- Found by the tactic `generating_function`. -/
theorem P2778918463246575270.correct : P2778918463246575270.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016140, Nat.add_sub_cancel, A016140.P2778918463246575270.a, A016140.P9756361888958634665.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016140

/-! ## A016140.P3639311403333039293

`∑{#}[n, 3^#*8^(n-#)]`
-/

namespace A016140.P3639311403333039293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k : ℚ) * (8 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016140.P3639311403333039293

namespace A016140

/-- `∑{#}[n, 3^#*8^(n-#)]` -/
def P3639311403333039293.Spec : Prop :=
  ∀ n, P3639311403333039293.a n = (A016140 n : ℚ)

end A016140

/-! ## A016140.P4508470387027737605

`(8^(n+1)-3^(n+1))/5`
-/

namespace A016140.P4508470387027737605
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ) : ℚ) / 5

end

end A016140.P4508470387027737605

namespace A016140

/-- `(8^(n+1)-3^(n+1))/5` -/
def P4508470387027737605.Spec : Prop :=
  ∀ n, P4508470387027737605.a n = (A016140 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P4508470387027737605.correct : P4508470387027737605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016140, Nat.add_sub_cancel, A016140.P4508470387027737605.a, A016140.P9756361888958634665.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016140

/-! ## A016140.P12099420680819095093

`lcm(3, a(n-1))+8^n` with `a(0)=1`
-/

namespace A016140.P12099420680819095093
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (a (n - 1)) + 8 ^ n

end

end A016140.P12099420680819095093

namespace A016140

/-- `lcm(3, a(n-1))+8^n` -/
def P12099420680819095093.Spec : Prop :=
  ∀ n, (P12099420680819095093.a n : ℤ) = A016140 n

end A016140

/-! ## A016140.P12864924340943644095

`or(3*a(n-1), 8^n)` with `a(0)=1`
-/

namespace A016140.P12864924340943644095
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (3 * a (n - 1)) (8 ^ n)

end

end A016140.P12864924340943644095

namespace A016140

/-- `or(3*a(n-1), 8^n)` -/
def P12864924340943644095.Spec : Prop :=
  ∀ n, (P12864924340943644095.a n : ℤ) = A016140 n

end A016140

/-! ## A016140.P6579962109895357496

`xor(3*a(n-1), 8^n)` with `a(0)=1`
-/

namespace A016140.P6579962109895357496
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (3 * a (n - 1)) (8 ^ n)

end

end A016140.P6579962109895357496

namespace A016140

/-- `xor(3*a(n-1), 8^n)` -/
def P6579962109895357496.Spec : Prop :=
  ∀ n, (P6579962109895357496.a n : ℤ) = A016140 n

end A016140

/-! ## A016140.P11431700499456360582

`A001018(n)+lcm(3, a(n-1))` with `a(0)=1`
-/

namespace A016140.P11431700499456360582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001018 n + (Int.lcm 3 (a (n - 1)) : ℤ)

end

end A016140.P11431700499456360582

namespace A016140

/-- `A001018(n)+lcm(3, a(n-1))` -/
def P11431700499456360582.Spec : Prop :=
  ∀ n, P11431700499456360582.a n = A016140 n

end A016140

/-! ## A016140.P17552738604323158454

`A000244(n)+2*4*a(n-1)` with `a(0)=1`
-/

namespace A016140.P17552738604323158454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000244 n + 2 * (4 * a (n - 1))

end

end A016140.P17552738604323158454

namespace A016140

/-- `A000244(n)+2*4*a(n-1)` -/
def P17552738604323158454.Spec : Prop :=
  ∀ n, P17552738604323158454.a n = A016140 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17552738604323158454.correct : P17552738604323158454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016140] [A016140.P17552738604323158454.a, A016140.P9756361888958634665.a] [A000244, A000244.P17162167222172810417.a]

end A016140

/-! ## A016140.P1820188154648322858

`A271939(n+1)/A001018(n+1)*A001018(n)`
-/

namespace A016140.P1820188154648322858
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271939 (n + 1) : ℚ) / (A001018 (n + 1) : ℚ) * (A001018 n : ℚ)

end

end A016140.P1820188154648322858

namespace A016140

/-- `A271939(n+1)/A001018(n+1)*A001018(n)` -/
def P1820188154648322858.Spec : Prop :=
  ∀ n, P1820188154648322858.a n = (A016140 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P1820188154648322858.correct : P1820188154648322858.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016140] [A016140.P1820188154648322858.a, A016140.P9756361888958634665.a] [A001018, A001018.P5588564631493008987.a, A271939, A271939.P13032797244633498826.a]

end A016140

/-!
# A016141: Inverse of 2132nd cyclotomic polynomial.

The programs for A016141, there is no canonical definition to state claims against.
-/

/-! ## A016141.P14068310449216087664

`A121373(A008619(3*n+1)*A348553(n))`
-/

namespace A016141.P14068310449216087664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121373 (A008619 (3 * n + 1) * A348553 n).toNat

end

end A016141.P14068310449216087664

/-!
# A016142: Expansion of 1/((1-3*x)*(1-9*x)).

The programs for A016142, the canonical program `A016142.P2605436109561722732` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016142 has offset 0).

The definition of A016142 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+27x^2))` (program `A016142.P2605436109561722732`, by `A016142.P2605436109561722732.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016142.P2605436109561722732

`ogf(1/(1-12x+27x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016142

/-- `ogf(1/(1-12x+27x^2))` -/
def P2605436109561722732.Spec : Prop :=
  ∀ n, P2605436109561722732.a n = A016142 n

theorem P2605436109561722732.correct : P2605436109561722732.Spec := by
  intro n
  simp only [A016142]

end A016142

/-! ## A016142.P1745612610297386382

`12*a(n-1)-27*a(n-2)` with `a(0)=1, a(1)=12`
-/

namespace A016142.P1745612610297386382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 12] fun n a =>
  12 * a (n - 1) - 27 * a (n - 2)

end

end A016142.P1745612610297386382

namespace A016142

/-- `12*a(n-1)-27*a(n-2)` -/
def P1745612610297386382.Spec : Prop :=
  ∀ n, P1745612610297386382.a n = A016142 n

/-- Found by the tactic `generating_function`. -/
theorem P1745612610297386382.correct : P1745612610297386382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016142, Nat.add_sub_cancel, A016142.P1745612610297386382.a, A016142.P2605436109561722732.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016142

/-! ## A016142.P8506761654185243952

`(9^(n+1)-3^(n+1))/6`
-/

namespace A016142.P8506761654185243952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ) : ℚ) / 6

end

end A016142.P8506761654185243952

namespace A016142

/-- `(9^(n+1)-3^(n+1))/6` -/
def P8506761654185243952.Spec : Prop :=
  ∀ n, P8506761654185243952.a n = (A016142 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8506761654185243952.correct : P8506761654185243952.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016142, Nat.add_sub_cancel, A016142.P8506761654185243952.a, A016142.P2605436109561722732.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016142

/-! ## A016142.P8059824423307898505

`∑{#}[n, 3^(n+#)]`
-/

namespace A016142.P8059824423307898505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ (n + k)

end

end A016142.P8059824423307898505

namespace A016142

/-- `∑{#}[n, 3^(n+#)]` -/
def P8059824423307898505.Spec : Prop :=
  ∀ n, (P8059824423307898505.a n : ℤ) = A016142 n

end A016142

/-! ## A016142.P13875143699044410645

`lcm(3^n, ∑[3^n])`
-/

namespace A016142.P13875143699044410645
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (3 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016142.P13875143699044410645

namespace A016142

/-- `lcm(3^n, ∑[3^n])` -/
def P13875143699044410645.Spec : Prop :=
  ∀ n, (P13875143699044410645.a n : ℤ) = A016142 n

end A016142

/-! ## A016142.P16592535560024791610

`3^n+9*a(n-1)` with `a(0)=1`
-/

namespace A016142.P16592535560024791610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 ^ n + 9 * a (n - 1)

end

end A016142.P16592535560024791610

namespace A016142

/-- `3^n+9*a(n-1)` -/
def P16592535560024791610.Spec : Prop :=
  ∀ n, (P16592535560024791610.a n : ℤ) = A016142 n

/-- Found by the tactic `generating_function`. -/
theorem P16592535560024791610.correct : P16592535560024791610.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016142, Nat.add_sub_cancel, A016142.P16592535560024791610.a, A016142.P2605436109561722732.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016142

/-! ## A016142.P2748484671927299020

`∑[A226508(n)/3]`
-/

namespace A016142.P2748484671927299020
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A226508 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016142.P2748484671927299020

namespace A016142

/-- `∑[A226508(n)/3]` -/
def P2748484671927299020.Spec : Prop :=
  ∀ n, P2748484671927299020.a n = (A016142 n : ℚ)

end A016142

/-! ## A016142.P411208601815570788

`A167993(2*(n+1))`
-/

namespace A016142.P411208601815570788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167993 (2 * (n + 1))

end

end A016142.P411208601815570788

namespace A016142

/-- `A167993(2*(n+1))` -/
def P411208601815570788.Spec : Prop :=
  ∀ n, P411208601815570788.a n = A016142 n

end A016142

/-! ## A016142.P3486267127214810817

`3^n*A003462(n+1)`
-/

namespace A016142.P3486267127214810817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A003462 (n + 1)

end

end A016142.P3486267127214810817

namespace A016142

/-- `3^n*A003462(n+1)` -/
def P3486267127214810817.Spec : Prop :=
  ∀ n, P3486267127214810817.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3486267127214810817.correct : P3486267127214810817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P3486267127214810817.a, A016142.P2605436109561722732.a] [A003462, A003462.P13985754852886705544.a]

end A016142

/-! ## A016142.P14252102902102607717

`3^n*A261547(n+1)`
-/

namespace A016142.P14252102902102607717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A261547 (n + 1)

end

end A016142.P14252102902102607717

namespace A016142

/-- `3^n*A261547(n+1)` -/
def P14252102902102607717.Spec : Prop :=
  ∀ n, P14252102902102607717.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14252102902102607717.correct : P14252102902102607717.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P14252102902102607717.a, A016142.P2605436109561722732.a] [A261547, A261547.P10609432847933636692.a]

end A016142

/-! ## A016142.P16412411067630636727

`A001019(n)+C(3^n, 2)`
-/

namespace A016142.P16412411067630636727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 n + (Nat.choose (3 ^ n) 2 : ℤ)

end

end A016142.P16412411067630636727

namespace A016142

/-- `A001019(n)+C(3^n, 2)` -/
def P16412411067630636727.Spec : Prop :=
  ∀ n, P16412411067630636727.a n = A016142 n

end A016142

/-! ## A016142.P2720031728835355044

`Δ[A099583(2*n+1)/2]`
-/

namespace A016142.P2720031728835355044
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099583 (2 * n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016142.P2720031728835355044

namespace A016142

/-- `Δ[A099583(2*n+1)/2]` -/
def P2720031728835355044.Spec : Prop :=
  ∀ n, P2720031728835355044.a n = (A016142 n : ℚ)

end A016142

/-! ## A016142.P8041473666914142268

`A024101(n)+3*a(n-1)+1` with `a(0)=1`
-/

namespace A016142.P8041473666914142268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024101 n + (3 * a (n - 1) + 1)

end

end A016142.P8041473666914142268

namespace A016142

/-- `A024101(n)+3*a(n-1)+1` -/
def P8041473666914142268.Spec : Prop :=
  ∀ n, P8041473666914142268.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8041473666914142268.correct : P8041473666914142268.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P8041473666914142268.a, A016142.P2605436109561722732.a] [A024101, A024101.P10200110673150781070.a]

end A016142

/-! ## A016142.P4892641236377571658

`A024023(n)+9*a(n-1)+1` with `a(0)=1`
-/

namespace A016142.P4892641236377571658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024023 n + (9 * a (n - 1) + 1)

end

end A016142.P4892641236377571658

namespace A016142

/-- `A024023(n)+9*a(n-1)+1` -/
def P4892641236377571658.Spec : Prop :=
  ∀ n, P4892641236377571658.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4892641236377571658.correct : P4892641236377571658.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P4892641236377571658.a, A016142.P2605436109561722732.a] [A024023, A024023.P3457506902639293536.a]

end A016142

/-! ## A016142.P14394887874598212494

`A051407(n)-A000244(n)`
-/

namespace A016142.P14394887874598212494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051407 n - A000244 n

end

end A016142.P14394887874598212494

namespace A016142

/-- `A051407(n)-A000244(n)` -/
def P14394887874598212494.Spec : Prop :=
  ∀ n, P14394887874598212494.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14394887874598212494.correct : P14394887874598212494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P14394887874598212494.a, A016142.P2605436109561722732.a] [A000244, A000244.P17162167222172810417.a, A051407, A051407.P9205569096708780831.a]

end A016142

/-! ## A016142.P6923517542449849012

`A199560(n)-A007051(n)`
-/

namespace A016142.P6923517542449849012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199560 n - A007051 n

end

end A016142.P6923517542449849012

namespace A016142

/-- `A199560(n)-A007051(n)` -/
def P6923517542449849012.Spec : Prop :=
  ∀ n, P6923517542449849012.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6923517542449849012.correct : P6923517542449849012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P6923517542449849012.a, A016142.P2605436109561722732.a] [A007051, A007051.P7538091996316338365.a, A199560, A199560.P13149101358202543068.a]

end A016142

/-! ## A016142.P16102743770884492652

`A067771(2*n)-A115098(n)`
-/

namespace A016142.P16102743770884492652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067771 (2 * n) - A115098 n

end

end A016142.P16102743770884492652

namespace A016142

/-- `A067771(2*n)-A115098(n)` -/
def P16102743770884492652.Spec : Prop :=
  ∀ n, P16102743770884492652.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16102743770884492652.correct : P16102743770884492652.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P16102743770884492652.a, A016142.P2605436109561722732.a] [A067771, A067771.P15536293959813524838.a, A115098, A115098.P17482726207794591744.a]

end A016142

/-! ## A016142.P7317041113106733796

`A000244(n)*A094025(2*n)`
-/

namespace A016142.P7317041113106733796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A094025 (2 * n)

end

end A016142.P7317041113106733796

namespace A016142

/-- `A000244(n)*A094025(2*n)` -/
def P7317041113106733796.Spec : Prop :=
  ∀ n, P7317041113106733796.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7317041113106733796.correct : P7317041113106733796.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P7317041113106733796.a, A016142.P2605436109561722732.a] [A000244, A000244.P17162167222172810417.a, A094025, A094025.P4926854721233051331.a]

end A016142

/-! ## A016142.P11809278325061066479

`A003462(n+1)*A133494(n+1)`
-/

namespace A016142.P11809278325061066479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1) * A133494 (n + 1)

end

end A016142.P11809278325061066479

namespace A016142

/-- `A003462(n+1)*A133494(n+1)` -/
def P11809278325061066479.Spec : Prop :=
  ∀ n, P11809278325061066479.a n = A016142 n

end A016142

/-! ## A016142.P12068790349720941081

`A001444(2*n+1)-A000244(n)`
-/

namespace A016142.P12068790349720941081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001444 (2 * n + 1) - A000244 n

end

end A016142.P12068790349720941081

namespace A016142

/-- `A001444(2*n+1)-A000244(n)` -/
def P12068790349720941081.Spec : Prop :=
  ∀ n, P12068790349720941081.a n = A016142 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12068790349720941081.correct : P12068790349720941081.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016142] [A016142.P12068790349720941081.a, A016142.P2605436109561722732.a] [A000244, A000244.P17162167222172810417.a, A001444, A001444.P8713415588681568015.a]

end A016142

/-!
# A016143: Inverse of 2134th cyclotomic polynomial.

The programs for A016143, there is no canonical definition to state claims against.
-/

/-! ## A016143.P9790814206598353913

`A015076(n)*A033999(n)`
-/

namespace A016143.P9790814206598353913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015076 n * A033999 n

end

end A016143.P9790814206598353913

/-! ## A016143.P2008627104064955222

`A286707(n+4)*a(n-1)` with `a(0)=1`
-/

namespace A016143.P2008627104064955222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A286707 (n + 4) * a (n - 1)

end

end A016143.P2008627104064955222

/-! ## A016143.P1059471869080947442

`round((-1)^n/root(A304521(n+1), 8))`
-/

namespace A016143.P1059471869080947442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((-1) ^ n : ℝ) / (A304521 (n + 1) : ℝ) ^ (1 / (8 : ℝ)))

end

end A016143.P1059471869080947442

/-!
# A016145: Expansion of g.f. 1/((1-3*x)*(1-10*x)).

The programs for A016145, the canonical program `A016145.P7602505323060837533` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016145 has offset 0).

The definition of A016145 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+30x^2))` (program `A016145.P7602505323060837533`, by `A016145.P7602505323060837533.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016145.P7602505323060837533

`ogf(1/(1-13x+30x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016145

/-- `ogf(1/(1-13x+30x^2))` -/
def P7602505323060837533.Spec : Prop :=
  ∀ n, P7602505323060837533.a n = A016145 n

theorem P7602505323060837533.correct : P7602505323060837533.Spec := by
  intro n
  simp only [A016145]

end A016145

/-! ## A016145.P8112690832788272695

`3*a(n-1)+10^n` with `a(0)=1`
-/

namespace A016145.P8112690832788272695
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + 10 ^ n

end

end A016145.P8112690832788272695

namespace A016145

/-- `3*a(n-1)+10^n` -/
def P8112690832788272695.Spec : Prop :=
  ∀ n, (P8112690832788272695.a n : ℤ) = A016145 n

/-- Found by the tactic `generating_function`. -/
theorem P8112690832788272695.correct : P8112690832788272695.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016145, Nat.add_sub_cancel, A016145.P8112690832788272695.a, A016145.P7602505323060837533.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016145

/-! ## A016145.P10145388181292177353

`(10^(n+1)-3^(n+1))/7`
-/

namespace A016145.P10145388181292177353
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ) : ℚ) / 7

end

end A016145.P10145388181292177353

namespace A016145

/-- `(10^(n+1)-3^(n+1))/7` -/
def P10145388181292177353.Spec : Prop :=
  ∀ n, P10145388181292177353.a n = (A016145 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10145388181292177353.correct : P10145388181292177353.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016145, Nat.add_sub_cancel, A016145.P10145388181292177353.a, A016145.P7602505323060837533.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016145

/-! ## A016145.P2643546244690493170

`lcm(3, a(n-1))+10^n` with `a(0)=1`
-/

namespace A016145.P2643546244690493170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (a (n - 1)) + 10 ^ n

end

end A016145.P2643546244690493170

namespace A016145

/-- `lcm(3, a(n-1))+10^n` -/
def P2643546244690493170.Spec : Prop :=
  ∀ n, (P2643546244690493170.a n : ℤ) = A016145 n

end A016145

/-! ## A016145.P17336423370798205564

`∑{#}[n, 10^(n-#)*3^#]`
-/

namespace A016145.P17336423370798205564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (10 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (3 ^ k : ℚ)

end

end A016145.P17336423370798205564

namespace A016145

/-- `∑{#}[n, 10^(n-#)*3^#]` -/
def P17336423370798205564.Spec : Prop :=
  ∀ n, P17336423370798205564.a n = (A016145 n : ℚ)

end A016145

/-! ## A016145.P11621059244688211281

`10^n+a(n-1)+a(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A016145.P11621059244688211281
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 ^ n + (a (n - 1) + (a (n - 1) + a (n - 1)))

end

end A016145.P11621059244688211281

namespace A016145

/-- `10^n+a(n-1)+a(n-1)+a(n-1)` -/
def P11621059244688211281.Spec : Prop :=
  ∀ n, (P11621059244688211281.a n : ℤ) = A016145 n

/-- Found by the tactic `generating_function`. -/
theorem P11621059244688211281.correct : P11621059244688211281.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016145, Nat.add_sub_cancel, A016145.P11621059244688211281.a, A016145.P7602505323060837533.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016145

/-! ## A016145.P18439671530062218832

`A011557(n)+lcm(3, a(n-1))` with `a(0)=1`
-/

namespace A016145.P18439671530062218832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011557 n + (Int.lcm 3 (a (n - 1)) : ℤ)

end

end A016145.P18439671530062218832

namespace A016145

/-- `A011557(n)+lcm(3, a(n-1))` -/
def P18439671530062218832.Spec : Prop :=
  ∀ n, P18439671530062218832.a n = A016145 n

end A016145

/-! ## A016145.P10089552211024801886

`A000244(n)+5*2*a(n-1)` with `a(0)=1`
-/

namespace A016145.P10089552211024801886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000244 n + 5 * (2 * a (n - 1))

end

end A016145.P10089552211024801886

namespace A016145

/-- `A000244(n)+5*2*a(n-1)` -/
def P10089552211024801886.Spec : Prop :=
  ∀ n, P10089552211024801886.a n = A016145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10089552211024801886.correct : P10089552211024801886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016145] [A016145.P10089552211024801886.a, A016145.P7602505323060837533.a] [A000244, A000244.P17162167222172810417.a]

end A016145

/-! ## A016145.P13651402399306414905

`Δ[A115098(n)]+5*2*a(n-1)` with `a(0)=1`
-/

namespace A016145.P13651402399306414905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115098 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 5 * (2 * a (n - 1))

end

end A016145.P13651402399306414905

namespace A016145

/-- `Δ[A115098(n)]+5*2*a(n-1)` -/
def P13651402399306414905.Spec : Prop :=
  ∀ n, P13651402399306414905.a n = A016145 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13651402399306414905.correct : P13651402399306414905.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016145] [A016145.P13651402399306414905.f1, A016145.P13651402399306414905.a, A016145.P7602505323060837533.a] [A115098, A115098.P17482726207794591744.a]

end A016145

/-!
# A016146: Expansion of g.f. 1/((1-3*x)*(1-11*x)).

The programs for A016146, the canonical program `A016146.P3732498993138726248` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016146 has offset 0).

The definition of A016146 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+33x^2))` (program `A016146.P3732498993138726248`, by `A016146.P3732498993138726248.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016146.P3732498993138726248

`ogf(1/(1-14x+33x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016146

/-- `ogf(1/(1-14x+33x^2))` -/
def P3732498993138726248.Spec : Prop :=
  ∀ n, P3732498993138726248.a n = A016146 n

theorem P3732498993138726248.correct : P3732498993138726248.Spec := by
  intro n
  simp only [A016146]

end A016146

/-! ## A016146.P1222709863407533344

`14*a(n-1)-33*a(n-2)` with `a(0)=1, a(1)=14`
-/

namespace A016146.P1222709863407533344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 14] fun n a =>
  14 * a (n - 1) - 33 * a (n - 2)

end

end A016146.P1222709863407533344

namespace A016146

/-- `14*a(n-1)-33*a(n-2)` -/
def P1222709863407533344.Spec : Prop :=
  ∀ n, P1222709863407533344.a n = A016146 n

/-- Found by the tactic `generating_function`. -/
theorem P1222709863407533344.correct : P1222709863407533344.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016146, Nat.add_sub_cancel, A016146.P1222709863407533344.a, A016146.P3732498993138726248.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016146

/-! ## A016146.P9819696086387044051

`A139741(n+1)/8`
-/

namespace A016146.P9819696086387044051
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A139741 (n + 1) : ℚ) / 8

end

end A016146.P9819696086387044051

namespace A016146

/-- `A139741(n+1)/8` -/
def P9819696086387044051.Spec : Prop :=
  ∀ n, P9819696086387044051.a n = (A016146 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P9819696086387044051.correct : P9819696086387044051.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016146, Nat.add_sub_cancel, A016146.P9819696086387044051.a, A016146.P3732498993138726248.a, A139741, A139741.P17176577733514973666.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -14, 33] [1] [1, -14, 33] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016146

/-! ## A016146.P15250251811688340398

`3^n+11*a(n-1)` with `a(0)=1`
-/

namespace A016146.P15250251811688340398
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 ^ n + 11 * a (n - 1)

end

end A016146.P15250251811688340398

namespace A016146

/-- `3^n+11*a(n-1)` -/
def P15250251811688340398.Spec : Prop :=
  ∀ n, (P15250251811688340398.a n : ℤ) = A016146 n

/-- Found by the tactic `generating_function`. -/
theorem P15250251811688340398.correct : P15250251811688340398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016146, Nat.add_sub_cancel, A016146.P15250251811688340398.a, A016146.P3732498993138726248.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016146

/-! ## A016146.P15326600410813348492

`lcm(11, a(n-1))+3^n` with `a(0)=1`
-/

namespace A016146.P15326600410813348492
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 11 (a (n - 1)) + 3 ^ n

end

end A016146.P15326600410813348492

namespace A016146

/-- `lcm(11, a(n-1))+3^n` -/
def P15326600410813348492.Spec : Prop :=
  ∀ n, (P15326600410813348492.a n : ℤ) = A016146 n

end A016146

/-! ## A016146.P7301565209407030155

`∑{#}[n, 3^#*11^(n-#)]`
-/

namespace A016146.P7301565209407030155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ k : ℚ) * (11 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016146.P7301565209407030155

namespace A016146

/-- `∑{#}[n, 3^#*11^(n-#)]` -/
def P7301565209407030155.Spec : Prop :=
  ∀ n, P7301565209407030155.a n = (A016146 n : ℚ)

end A016146

/-! ## A016146.P10119745727661624948

`(11^(n+1)-3^(n+1))/8`
-/

namespace A016146.P10119745727661624948
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (3 ^ (n + 1) : ℤ) : ℚ) / 8

end

end A016146.P10119745727661624948

namespace A016146

/-- `(11^(n+1)-3^(n+1))/8` -/
def P10119745727661624948.Spec : Prop :=
  ∀ n, P10119745727661624948.a n = (A016146 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10119745727661624948.correct : P10119745727661624948.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016146, Nat.add_sub_cancel, A016146.P10119745727661624948.a, A016146.P3732498993138726248.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016146

/-! ## A016146.P7066563114083941865

`3*a(n-1)+A226737(n)-n` with `a(0)=1`
-/

namespace A016146.P7066563114083941865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + (A226737 n - (n : ℤ))

end

end A016146.P7066563114083941865

namespace A016146

/-- `3*a(n-1)+A226737(n)-n` -/
def P7066563114083941865.Spec : Prop :=
  ∀ n, P7066563114083941865.a n = A016146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7066563114083941865.correct : P7066563114083941865.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016146] [A016146.P7066563114083941865.a, A016146.P3732498993138726248.a] [A226737, A226737.P863771708348360538.a]

end A016146

/-! ## A016146.P15024665643129674238

`11*a(n-1)-(A000007(n)-3^n)` with `a(0)=1`
-/

namespace A016146.P15024665643129674238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) - (A000007 n - (3 ^ n : ℤ))

end

end A016146.P15024665643129674238

namespace A016146

/-- `11*a(n-1)-(A000007(n)-3^n)` -/
def P15024665643129674238.Spec : Prop :=
  ∀ n, P15024665643129674238.a n = A016146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15024665643129674238.correct : P15024665643129674238.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016146] [A016146.P15024665643129674238.a, A016146.P3732498993138726248.a] [A000007, A000007.P6599383543502402472.a]

end A016146

/-! ## A016146.P12466757609587326371

`3*a(n-1)+A001020(n)*A057427(n)` with `a(0)=1`
-/

namespace A016146.P12466757609587326371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) + A001020 n * A057427 n

end

end A016146.P12466757609587326371

namespace A016146

/-- `3*a(n-1)+A001020(n)*A057427(n)` -/
def P12466757609587326371.Spec : Prop :=
  ∀ n, P12466757609587326371.a n = A016146 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12466757609587326371.correct : P12466757609587326371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016146] [A016146.P12466757609587326371.a, A016146.P3732498993138726248.a] [A001020, A001020.P6110418391945528251.a, A057427, A057427.P17645173493419391152.a]

end A016146

/-!
# A016147: Expansion of 1/((1-3*x)*(1-12*x)).

The programs for A016147, the canonical program `A016147.P10969337429018647893` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016147 has offset 0).

The definition of A016147 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+36x^2))` (program `A016147.P10969337429018647893`, by `A016147.P10969337429018647893.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016147.P10969337429018647893

`ogf(1/(1-15x+36x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016147

/-- `ogf(1/(1-15x+36x^2))` -/
def P10969337429018647893.Spec : Prop :=
  ∀ n, P10969337429018647893.a n = A016147 n

theorem P10969337429018647893.correct : P10969337429018647893.Spec := by
  intro n
  simp only [A016147]

end A016147

/-! ## A016147.P9874228668526521773

`(4*12^n-3^n)/3`
-/

namespace A016147.P9874228668526521773
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * 12 ^ n : ℤ) - (3 ^ n : ℤ) : ℚ) / 3

end

end A016147.P9874228668526521773

namespace A016147

/-- `(4*12^n-3^n)/3` -/
def P9874228668526521773.Spec : Prop :=
  ∀ n, P9874228668526521773.a n = (A016147 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9874228668526521773.correct : P9874228668526521773.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016147, Nat.add_sub_cancel, A016147.P9874228668526521773.a, A016147.P10969337429018647893.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016147

/-! ## A016147.P1128574679245797249

`15*a(n-1)-36*a(n-2)` with `a(0)=1, a(1)=15`
-/

namespace A016147.P1128574679245797249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  15 * a (n - 1) - 36 * a (n - 2)

end

end A016147.P1128574679245797249

namespace A016147

/-- `15*a(n-1)-36*a(n-2)` -/
def P1128574679245797249.Spec : Prop :=
  ∀ n, P1128574679245797249.a n = A016147 n

/-- Found by the tactic `generating_function`. -/
theorem P1128574679245797249.correct : P1128574679245797249.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016147, Nat.add_sub_cancel, A016147.P1128574679245797249.a, A016147.P10969337429018647893.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016147

/-! ## A016147.P11082554805803287518

`∑{#}[n, 3^n*4^#]`
-/

namespace A016147.P11082554805803287518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ n * 4 ^ k

end

end A016147.P11082554805803287518

namespace A016147

/-- `∑{#}[n, 3^n*4^#]` -/
def P11082554805803287518.Spec : Prop :=
  ∀ n, (P11082554805803287518.a n : ℤ) = A016147 n

end A016147

/-! ## A016147.P9828220098501494390

`3^n+12*a(n-1)` with `a(0)=1`
-/

namespace A016147.P9828220098501494390
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  3 ^ n + 12 * a (n - 1)

end

end A016147.P9828220098501494390

namespace A016147

/-- `3^n+12*a(n-1)` -/
def P9828220098501494390.Spec : Prop :=
  ∀ n, (P9828220098501494390.a n : ℤ) = A016147 n

/-- Found by the tactic `generating_function`. -/
theorem P9828220098501494390.correct : P9828220098501494390.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016147, Nat.add_sub_cancel, A016147.P9828220098501494390.a, A016147.P10969337429018647893.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016147

/-! ## A016147.P8527701349585860475

`3^n*A002450(n+1)`
-/

namespace A016147.P8527701349585860475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A002450 (n + 1)

end

end A016147.P8527701349585860475

namespace A016147

/-- `3^n*A002450(n+1)` -/
def P8527701349585860475.Spec : Prop :=
  ∀ n, P8527701349585860475.a n = A016147 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8527701349585860475.correct : P8527701349585860475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016147] [A016147.P8527701349585860475.a, A016147.P10969337429018647893.a] [A002450, A002450.P11965591501849022414.a]

end A016147

/-! ## A016147.P18006892696545320534

`A002450(n+1)*A140429(n+1)`
-/

namespace A016147.P18006892696545320534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 (n + 1) * A140429 (n + 1)

end

end A016147.P18006892696545320534

namespace A016147

/-- `A002450(n+1)*A140429(n+1)` -/
def P18006892696545320534.Spec : Prop :=
  ∀ n, P18006892696545320534.a n = A016147 n

end A016147

/-! ## A016147.P9606066300057873350

`A000244(n)*A000975(2*n+1)`
-/

namespace A016147.P9606066300057873350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A000975 (2 * n + 1)

end

end A016147.P9606066300057873350

namespace A016147

/-- `A000244(n)*A000975(2*n+1)` -/
def P9606066300057873350.Spec : Prop :=
  ∀ n, P9606066300057873350.a n = A016147 n

end A016147

/-! ## A016147.P4803813643209973969

`A000244(n)*A092809(2*n+1)`
-/

namespace A016147.P4803813643209973969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 n * A092809 (2 * n + 1)

end

end A016147.P4803813643209973969

namespace A016147

/-- `A000244(n)*A092809(2*n+1)` -/
def P4803813643209973969.Spec : Prop :=
  ∀ n, P4803813643209973969.a n = A016147 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4803813643209973969.correct : P4803813643209973969.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016147] [A016147.P4803813643209973969.a, A016147.P10969337429018647893.a] [A000244, A000244.P17162167222172810417.a, A092809, A092809.P15273478173038559794.a]

end A016147

/-! ## A016147.P17893827319877613495

`A038754(2*n)*A092809(2*n+1)`
-/

namespace A016147.P17893827319877613495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038754 (2 * n) * A092809 (2 * n + 1)

end

end A016147.P17893827319877613495

namespace A016147

/-- `A038754(2*n)*A092809(2*n+1)` -/
def P17893827319877613495.Spec : Prop :=
  ∀ n, P17893827319877613495.a n = A016147 n

end A016147

/-!
# A016148: Inverse of 2139th cyclotomic polynomial.

The programs for A016148, there is no canonical definition to state claims against.
-/

/-! ## A016148.P301434962112514663

`A049347(lt[1-floor(n/(xor(n, n+1)+1))+n, 20])`
-/

namespace A016148.P301434962112514663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + (n : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  20

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016148.P301434962112514663

/-!
# A016149: Expansion of g.f. 1/((1 - 4*x)*(1 - 6*x)).

The programs for A016149, the canonical program `A016149.P6860525270807941389` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016149 has offset 0).

The definition of A016149 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-10x+24x^2))` (program `A016149.P6860525270807941389`, by `A016149.P6860525270807941389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016149.P6860525270807941389

`ogf(1/(1-10x+24x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016149

/-- `ogf(1/(1-10x+24x^2))` -/
def P6860525270807941389.Spec : Prop :=
  ∀ n, P6860525270807941389.a n = A016149 n

theorem P6860525270807941389.correct : P6860525270807941389.Spec := by
  intro n
  simp only [A016149]

end A016149

/-! ## A016149.P10178784293530560821

`∑{#}[n, 6^#*4^(n-#)]`
-/

namespace A016149.P10178784293530560821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (6 ^ k : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016149.P10178784293530560821

namespace A016149

/-- `∑{#}[n, 6^#*4^(n-#)]` -/
def P10178784293530560821.Spec : Prop :=
  ∀ n, P10178784293530560821.a n = (A016149 n : ℚ)

end A016149

/-! ## A016149.P13917986305145929095

`(6^(n+1)-4^(n+1))/2`
-/

namespace A016149.P13917986305145929095
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((6 ^ (n + 1) : ℤ) - (4 ^ (n + 1) : ℤ) : ℚ) / 2

end

end A016149.P13917986305145929095

namespace A016149

/-- `(6^(n+1)-4^(n+1))/2` -/
def P13917986305145929095.Spec : Prop :=
  ∀ n, P13917986305145929095.a n = (A016149 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P13917986305145929095.correct : P13917986305145929095.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016149, Nat.add_sub_cancel, A016149.P13917986305145929095.a, A016149.P6860525270807941389.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016149

/-! ## A016149.P16027144309782875915

`10*a(n-1)-24*a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A016149.P16027144309782875915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  10 * a (n - 1) - 24 * a (n - 2)

end

end A016149.P16027144309782875915

namespace A016149

/-- `10*a(n-1)-24*a(n-2)` -/
def P16027144309782875915.Spec : Prop :=
  ∀ n, P16027144309782875915.a n = A016149 n

/-- Found by the tactic `generating_function`. -/
theorem P16027144309782875915.correct : P16027144309782875915.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016149, Nat.add_sub_cancel, A016149.P16027144309782875915.a, A016149.P6860525270807941389.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016149

/-! ## A016149.P5355268727341140973

`A081199(n+1)`
-/

namespace A016149.P5355268727341140973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081199 (n + 1)

end

end A016149.P5355268727341140973

namespace A016149

/-- `A081199(n+1)` -/
def P5355268727341140973.Spec : Prop :=
  ∀ n, P5355268727341140973.a n = A016149 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5355268727341140973.correct : P5355268727341140973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016149, Nat.add_sub_cancel, A016149.P5355268727341140973.a, A016149.P6860525270807941389.a, A081199, A081199.P13504535584202629676.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -10, 24] [1] [1, -10, 24] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016149

/-! ## A016149.P3744516484922906906

`4^n+6*a(n-1)` with `a(0)=1`
-/

namespace A016149.P3744516484922906906
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  4 ^ n + 6 * a (n - 1)

end

end A016149.P3744516484922906906

namespace A016149

/-- `4^n+6*a(n-1)` -/
def P3744516484922906906.Spec : Prop :=
  ∀ n, (P3744516484922906906.a n : ℤ) = A016149 n

/-- Found by the tactic `generating_function`. -/
theorem P3744516484922906906.correct : P3744516484922906906.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016149, Nat.add_sub_cancel, A016149.P3744516484922906906.a, A016149.P6860525270807941389.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016149

/-! ## A016149.P5558805859660143549

`∑[abs(Δ[A081199(n)])]`
-/

namespace A016149.P5558805859660143549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081199 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016149.P5558805859660143549

namespace A016149

/-- `∑[abs(Δ[A081199(n)])]` -/
def P5558805859660143549.Spec : Prop :=
  ∀ n, P5558805859660143549.a n = A016149 n

end A016149

/-! ## A016149.P9024569958806857199

`record[A081199(abs(1-n))]`
-/

namespace A016149.P9024569958806857199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081199 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016149.P9024569958806857199

namespace A016149

/-- `record[A081199(abs(1-n))]` -/
def P9024569958806857199.Spec : Prop :=
  ∀ n, P9024569958806857199.a n = A016149 n

end A016149

/-! ## A016149.P14477479686216676150

`Δ[∑[A248337(n)]/2]`
-/

namespace A016149.P14477479686216676150
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248337 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016149.P14477479686216676150

namespace A016149

/-- `Δ[∑[A248337(n)]/2]` -/
def P14477479686216676150.Spec : Prop :=
  ∀ n, P14477479686216676150.a n = (A016149 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14477479686216676150.correct : P14477479686216676150.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016149] [A016149.P14477479686216676150.f2, A016149.P14477479686216676150.f1, A016149.P14477479686216676150.a, A016149.P6860525270807941389.a] [A248337, A248337.P11960930676899951942.a]

end A016149

/-! ## A016149.P13542118172076105315

`floor(A155627(n+1)/2)`
-/

namespace A016149.P13542118172076105315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155627 (n + 1) : ℚ) / 2⌋

end

end A016149.P13542118172076105315

namespace A016149

/-- `floor(A155627(n+1)/2)` -/
def P13542118172076105315.Spec : Prop :=
  ∀ n, P13542118172076105315.a n = A016149 n

end A016149

/-! ## A016149.P16991740113246331631

`2^n*A001047(n+1)`
-/

namespace A016149.P16991740113246331631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001047 (n + 1)

end

end A016149.P16991740113246331631

namespace A016149

/-- `2^n*A001047(n+1)` -/
def P16991740113246331631.Spec : Prop :=
  ∀ n, P16991740113246331631.a n = A016149 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16991740113246331631.correct : P16991740113246331631.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016149] [A016149.P16991740113246331631.a, A016149.P6860525270807941389.a] [A001047, A001047.P13659031121335709313.a]

end A016149

/-! ## A016149.P9234095787316542295

`a(n-1)+A081626(n)+a(n-1)` with `a(0)=1`
-/

namespace A016149.P9234095787316542295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A081626 n + a (n - 1))

end

end A016149.P9234095787316542295

namespace A016149

/-- `a(n-1)+A081626(n)+a(n-1)` -/
def P9234095787316542295.Spec : Prop :=
  ∀ n, P9234095787316542295.a n = A016149 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9234095787316542295.correct : P9234095787316542295.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016149] [A016149.P9234095787316542295.a, A016149.P6860525270807941389.a] [A081626, A081626.P782236688567834801.a]

end A016149

/-! ## A016149.P8228177769519588271

`lcm(∑[A027649(n)], A122803(n))`
-/

namespace A016149.P8228177769519588271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A122803 n)

end

end A016149.P8228177769519588271

namespace A016149

/-- `lcm(∑[A027649(n)], A122803(n))` -/
def P8228177769519588271.Spec : Prop :=
  ∀ n, (P8228177769519588271.a n : ℤ) = A016149 n

end A016149

/-! ## A016149.P15375358553615059402

`A081341(n+1)-A004171(n)`
-/

namespace A016149.P15375358553615059402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081341 (n + 1) - A004171 n

end

end A016149.P15375358553615059402

namespace A016149

/-- `A081341(n+1)-A004171(n)` -/
def P15375358553615059402.Spec : Prop :=
  ∀ n, P15375358553615059402.a n = A016149 n

end A016149

/-! ## A016149.P4818232562445733846

`A169604(n)-2*A000302(n)`
-/

namespace A016149.P4818232562445733846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169604 n - 2 * A000302 n

end

end A016149.P4818232562445733846

namespace A016149

/-- `A169604(n)-2*A000302(n)` -/
def P4818232562445733846.Spec : Prop :=
  ∀ n, P4818232562445733846.a n = A016149 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4818232562445733846.correct : P4818232562445733846.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016149] [A016149.P4818232562445733846.a, A016149.P6860525270807941389.a] [A000302, A000302.P5166485833484575275.a, A169604, A169604.P2454332461179498099.a]

end A016149

/-! ## A016149.P9110365656880164849

`Δ[Δ[A016283(n)]]-A016283(n)`
-/

namespace A016149.P9110365656880164849
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016283 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A016283 n

end

end A016149.P9110365656880164849

namespace A016149

/-- `Δ[Δ[A016283(n)]]-A016283(n)` -/
def P9110365656880164849.Spec : Prop :=
  ∀ n, P9110365656880164849.a n = A016149 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9110365656880164849.correct : P9110365656880164849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016149, Nat.add_sub_cancel, A016149.P9110365656880164849.f2, A016149.P9110365656880164849.f1, A016149.P9110365656880164849.a, A016149.P6860525270807941389.a, A016283, A016283.P1849661586854718766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -10, 24] [1, -12, 44, -48] [1, -22, 188, -776, 1536, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1] [1, -12, 44, -48] [1, -10, 24] [1, -22, 188, -776, 1536, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, -12, 44, -48] [1, -10, 24] [1, -22, 188, -776, 1536, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1] [1, -12, 44, -48] [1, -10, 24] [1, -22, 188, -776, 1536, -1152] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016149

/-! ## A016149.P14933461835989514010

`∑[(A257286(n)+A257285(n))/2]`
-/

namespace A016149.P14933461835989514010
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A257286 n + A257285 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016149.P14933461835989514010

namespace A016149

/-- `∑[(A257286(n)+A257285(n))/2]` -/
def P14933461835989514010.Spec : Prop :=
  ∀ n, P14933461835989514010.a n = (A016149 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14933461835989514010.correct : P14933461835989514010.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016149, Nat.add_sub_cancel, A016149.P14933461835989514010.f1, A016149.P14933461835989514010.a, A016149.P6860525270807941389.a, A257285, A257285.P2550582451569983230.a, A257286, A257286.P16793242784399166819.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -10, 24] [1, -1] [1, -11, 34, -24] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016149

/-! ## A016149.P14283181496716703615

`A081341(n+1)-A081294(n+1)`
-/

namespace A016149.P14283181496716703615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081341 (n + 1) - A081294 (n + 1)

end

end A016149.P14283181496716703615

namespace A016149

/-- `A081341(n+1)-A081294(n+1)` -/
def P14283181496716703615.Spec : Prop :=
  ∀ n, P14283181496716703615.a n = A016149 n

end A016149

/-! ## A016149.P18425638332334393480

`A001047(n+1)*A011782(n+1)`
-/

namespace A016149.P18425638332334393480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1) * A011782 (n + 1)

end

end A016149.P18425638332334393480

namespace A016149

/-- `A001047(n+1)*A011782(n+1)` -/
def P18425638332334393480.Spec : Prop :=
  ∀ n, P18425638332334393480.a n = A016149 n

end A016149

/-! ## A016149.P12473916915452188915

`A001047(n+1)*A098293(2*n)`
-/

namespace A016149.P12473916915452188915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1) * A098293 (2 * n)

end

end A016149.P12473916915452188915

namespace A016149

/-- `A001047(n+1)*A098293(2*n)` -/
def P12473916915452188915.Spec : Prop :=
  ∀ n, P12473916915452188915.a n = A016149 n

end A016149

/-!
# A016150: Expansion of g.f. 1/((1-4*x)*(1-7*x)).

The programs for A016150, the canonical program `A016150.P12149897730432912728` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016150 has offset 0).

The definition of A016150 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-11x+28x^2))` (program `A016150.P12149897730432912728`, by `A016150.P12149897730432912728.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016150.P12149897730432912728

`ogf(1/(1-11x+28x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016150

/-- `ogf(1/(1-11x+28x^2))` -/
def P12149897730432912728.Spec : Prop :=
  ∀ n, P12149897730432912728.a n = A016150 n

theorem P12149897730432912728.correct : P12149897730432912728.Spec := by
  intro n
  simp only [A016150]

end A016150

/-! ## A016150.P11563384912292575255

`∑{#}[n, 7^#*4^(n-#)]`
-/

namespace A016150.P11563384912292575255
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (7 ^ k : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016150.P11563384912292575255

namespace A016150

/-- `∑{#}[n, 7^#*4^(n-#)]` -/
def P11563384912292575255.Spec : Prop :=
  ∀ n, P11563384912292575255.a n = (A016150 n : ℚ)

end A016150

/-! ## A016150.P8732376625710350657

`(7^(n+1)-4^(n+1))/3`
-/

namespace A016150.P8732376625710350657
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 1) : ℤ) - (4 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016150.P8732376625710350657

namespace A016150

/-- `(7^(n+1)-4^(n+1))/3` -/
def P8732376625710350657.Spec : Prop :=
  ∀ n, P8732376625710350657.a n = (A016150 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8732376625710350657.correct : P8732376625710350657.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016150, Nat.add_sub_cancel, A016150.P8732376625710350657.a, A016150.P12149897730432912728.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016150

/-! ## A016150.P11114964904556306822

`11*a(n-1)-28*a(n-2)` with `a(0)=1, a(1)=11`
-/

namespace A016150.P11114964904556306822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 11] fun n a =>
  11 * a (n - 1) - 28 * a (n - 2)

end

end A016150.P11114964904556306822

namespace A016150

/-- `11*a(n-1)-28*a(n-2)` -/
def P11114964904556306822.Spec : Prop :=
  ∀ n, P11114964904556306822.a n = A016150 n

/-- Found by the tactic `generating_function`. -/
theorem P11114964904556306822.correct : P11114964904556306822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016150, Nat.add_sub_cancel, A016150.P11114964904556306822.a, A016150.P12149897730432912728.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016150

/-! ## A016150.P13238232056632064524

`4*a(n-1)+7^n` with `a(0)=1`
-/

namespace A016150.P13238232056632064524
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + 7 ^ n

end

end A016150.P13238232056632064524

namespace A016150

/-- `4*a(n-1)+7^n` -/
def P13238232056632064524.Spec : Prop :=
  ∀ n, (P13238232056632064524.a n : ℤ) = A016150 n

/-- Found by the tactic `generating_function`. -/
theorem P13238232056632064524.correct : P13238232056632064524.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016150, Nat.add_sub_cancel, A016150.P13238232056632064524.a, A016150.P12149897730432912728.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016150

/-! ## A016150.P18261819657727143872

`lcm(4, a(n-1))+7^n` with `a(0)=1`
-/

namespace A016150.P18261819657727143872
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 4 (a (n - 1)) + 7 ^ n

end

end A016150.P18261819657727143872

namespace A016150

/-- `lcm(4, a(n-1))+7^n` -/
def P18261819657727143872.Spec : Prop :=
  ∀ n, (P18261819657727143872.a n : ℤ) = A016150 n

end A016150

/-! ## A016150.P1053402328891856446

`Δ[∑[A190542(n)]/3]`
-/

namespace A016150.P1053402328891856446
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190542 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016150.P1053402328891856446

namespace A016150

/-- `Δ[∑[A190542(n)]/3]` -/
def P1053402328891856446.Spec : Prop :=
  ∀ n, P1053402328891856446.a n = (A016150 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1053402328891856446.correct : P1053402328891856446.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016150] [A016150.P1053402328891856446.f2, A016150.P1053402328891856446.f1, A016150.P1053402328891856446.a, A016150.P12149897730432912728.a] [A190542, A190542.P17243396524375904518.a]

end A016150

/-! ## A016150.P9046410106567340520

`∑[A109808(n+1)-4^n]`
-/

namespace A016150.P9046410106567340520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109808 (n + 1) - (4 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016150.P9046410106567340520

namespace A016150

/-- `∑[A109808(n+1)-4^n]` -/
def P9046410106567340520.Spec : Prop :=
  ∀ n, P9046410106567340520.a n = A016150 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9046410106567340520.correct : P9046410106567340520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016150] [A016150.P9046410106567340520.f1, A016150.P9046410106567340520.a, A016150.P12149897730432912728.a] [A109808, A109808.P10761423487218282710.a]

end A016150

/-! ## A016150.P1717626628965370556

`∑[A155628(n)+7^n-1]`
-/

namespace A016150.P1717626628965370556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155628 n + ((7 ^ n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016150.P1717626628965370556

namespace A016150

/-- `∑[A155628(n)+7^n-1]` -/
def P1717626628965370556.Spec : Prop :=
  ∀ n, P1717626628965370556.a n = A016150 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1717626628965370556.correct : P1717626628965370556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016150, Nat.add_sub_cancel, A016150.P1717626628965370556.f1, A016150.P1717626628965370556.a, A016150.P12149897730432912728.a, A155628, A155628.P17536054583565940502.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -11, 28] [1, -1] [1, -12, 39, -28] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016150

/-! ## A016150.P17702141120788752825

`A125725(n+2)-∑[A122803(n)²]`
-/

namespace A016150.P17702141120788752825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125725 (n + 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016150.P17702141120788752825

namespace A016150

/-- `A125725(n+2)-∑[A122803(n)²]` -/
def P17702141120788752825.Spec : Prop :=
  ∀ n, P17702141120788752825.a n = A016150 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17702141120788752825.correct : P17702141120788752825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016150] [A016150.P17702141120788752825.f1, A016150.P17702141120788752825.a, A016150.P12149897730432912728.a] [A122803, A122803.P220057073400853330.a, A125725, A125725.P5826183713211194758.a]

end A016150

/-! ## A016150.P14926242402881616916

`A125725(n+2)-∑[A122803(2*n)]`
-/

namespace A016150.P14926242402881616916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122803 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125725 (n + 2) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016150.P14926242402881616916

namespace A016150

/-- `A125725(n+2)-∑[A122803(2*n)]` -/
def P14926242402881616916.Spec : Prop :=
  ∀ n, P14926242402881616916.a n = A016150 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14926242402881616916.correct : P14926242402881616916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016150] [A016150.P14926242402881616916.f1, A016150.P14926242402881616916.a, A016150.P12149897730432912728.a] [A122803, A122803.P220057073400853330.a, A125725, A125725.P5826183713211194758.a]

end A016150

/-! ## A016150.P17073836784116510005

`2*A023000(n+1)-A002450(n+1)`
-/

namespace A016150.P17073836784116510005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A023000 (n + 1) - A002450 (n + 1)

end

end A016150.P17073836784116510005

namespace A016150

/-- `2*A023000(n+1)-A002450(n+1)` -/
def P17073836784116510005.Spec : Prop :=
  ∀ n, P17073836784116510005.a n = A016150 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17073836784116510005.correct : P17073836784116510005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016150] [A016150.P17073836784116510005.a, A016150.P12149897730432912728.a] [A002450, A002450.P11965591501849022414.a, A023000, A023000.P211291010459174643.a]

end A016150

/-! ## A016150.P2471235188847392607

`A125725(n+2)+A077925(2*n+1)`
-/

namespace A016150.P2471235188847392607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125725 (n + 2) + A077925 (2 * n + 1)

end

end A016150.P2471235188847392607

namespace A016150

/-- `A125725(n+2)+A077925(2*n+1)` -/
def P2471235188847392607.Spec : Prop :=
  ∀ n, P2471235188847392607.a n = A016150 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2471235188847392607.correct : P2471235188847392607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016150] [A016150.P2471235188847392607.a, A016150.P12149897730432912728.a] [A077925, A077925.P10800266129172453191.a, A125725, A125725.P5826183713211194758.a]

end A016150

/-! ## A016150.P6284530369214362237

`A125725(n+2)-A000975(2*n+1)`
-/

namespace A016150.P6284530369214362237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125725 (n + 2) - A000975 (2 * n + 1)

end

end A016150.P6284530369214362237

namespace A016150

/-- `A125725(n+2)-A000975(2*n+1)` -/
def P6284530369214362237.Spec : Prop :=
  ∀ n, P6284530369214362237.a n = A016150 n

end A016150

/-! ## A016150.P6203298089495797554

`2*A016157(n)-A016181(n)`
-/

namespace A016150.P6203298089495797554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016157 n - A016181 n

end

end A016150.P6203298089495797554

namespace A016150

/-- `2*A016157(n)-A016181(n)` -/
def P6203298089495797554.Spec : Prop :=
  ∀ n, P6203298089495797554.a n = A016150 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6203298089495797554.correct : P6203298089495797554.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016150, Nat.add_sub_cancel, A016150.P6203298089495797554.a, A016150.P12149897730432912728.a, A016157, A016157.P11380677636563309721.a, A016181, A016181.P17332339650957561193.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -11, 28] [1, -14, 40] [1, -25, 222, -832, 1120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -17, 70] [1, -8, 16] [1, -25, 222, -832, 1120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 40] [1, -11, 28] [1, -25, 222, -832, 1120] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016150

/-!
# A016151: Inverse of 2142nd cyclotomic polynomial.

The programs for A016151, there is no canonical definition to state claims against.
-/

/-! ## A016151.P13947717637432035845

`A015437(round(2*n/3))`
-/

namespace A016151.P13947717637432035845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015437 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))).toNat

end

end A016151.P13947717637432035845

/-! ## A016151.P5937703170445587043

`A010892(n)*A015080(n)`
-/

namespace A016151.P5937703170445587043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 n * A015080 n

end

end A016151.P5937703170445587043

/-! ## A016151.P9413370035055420381

`A015080(n)*A033999(n)`
-/

namespace A016151.P9413370035055420381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015080 n * A033999 n

end

end A016151.P9413370035055420381

/-! ## A016151.P3781645744047382325

`A015080(n)*A016350(n)`
-/

namespace A016151.P3781645744047382325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015080 n * A016350 n

end

end A016151.P3781645744047382325

/-! ## A016151.P17283704489587674136

`A015206(n)*A033999(A000695(3*n+2))`
-/

namespace A016151.P17283704489587674136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015206 n * A033999 (A000695 (3 * n + 2)).toNat

end

end A016151.P17283704489587674136

/-!
# A016152: a(n) = 4^(n-1)*(2^n-1).

The programs for A016152, the canonical program `A016152.P12719847848793856673` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016152 has offset 0).

The definition of A016152 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4^(n-1)*(2^n-1)` (program `A016152.P10367909734497555378`, by `A016152.P10367909734497555378.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016152.P11372876875154821374

`ogf(x/(1-12x+32x^2))`
-/

namespace A016152.P11372876875154821374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -12, 32] n

end

end A016152.P11372876875154821374

namespace A016152

/-- `ogf(x/(1-12x+32x^2))` -/
def P11372876875154821374.Spec : Prop :=
  ∀ n, P11372876875154821374.a n = A016152 n

/-- Found by the tactic `generating_function`. -/
theorem P11372876875154821374.correct : P11372876875154821374.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016152, Nat.add_sub_cancel, A016152.P11372876875154821374.a, A016152.P12719847848793856673.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016152

/-! ## A016152.P10367909734497555378

`4^(n-1)*(2^n-1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A016152.P10367909734497555378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((2 ^ n : ℤ) - 1 : ℚ)

end

end A016152.P10367909734497555378

namespace A016152

/-- `4^(n-1)*(2^n-1)` -/
def P10367909734497555378.Spec : Prop :=
  ∀ n, P10367909734497555378.a n = (A016152 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P10367909734497555378.correct : P10367909734497555378.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016152, Nat.add_sub_cancel, A016152.P10367909734497555378.a, A016152.P12719847848793856673.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016152, Nat.add_sub_cancel, A016152.P10367909734497555378.a, A016152.P12719847848793856673.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A016152

/-! ## A016152.P12719847848793856673

`12*a(n-1)-32*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016152

/-- `12*a(n-1)-32*a(n-2)` -/
def P12719847848793856673.Spec : Prop :=
  ∀ n, P12719847848793856673.a n = A016152 n

theorem P12719847848793856673.correct : P12719847848793856673.Spec := by
  intro n
  simp only [A016152]

end A016152

/-! ## A016152.P5539242571362573098

`2^n*C(2^n, 2)/2`
-/

namespace A016152.P5539242571362573098
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n * Nat.choose (2 ^ n) 2 : ℚ) / 2

end

end A016152.P5539242571362573098

namespace A016152

/-- `2^n*C(2^n, 2)/2` -/
def P5539242571362573098.Spec : Prop :=
  ∀ n, P5539242571362573098.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P13462832903260152834

`lcm(2^n-1, floor(4^(n-1)))`
-/

namespace A016152.P13462832903260152834
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((2 ^ n : ℤ) - 1) ⌊(4 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A016152.P13462832903260152834

namespace A016152

/-- `lcm(2^n-1, floor(4^(n-1)))` -/
def P13462832903260152834.Spec : Prop :=
  ∀ n, (P13462832903260152834.a n : ℤ) = A016152 n

end A016152

/-! ## A016152.P8427846206459859667

`A000225(n)/4^(1-n)`
-/

namespace A016152.P8427846206459859667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 n : ℚ) / (4 : ℚ) ^ (1 - (n : ℤ) : ℤ)

end

end A016152.P8427846206459859667

namespace A016152

/-- `A000225(n)/4^(1-n)` -/
def P8427846206459859667.Spec : Prop :=
  ∀ n, P8427846206459859667.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P15774896534034646585

`C(2^n, 2)*A000079(n)/2`
-/

namespace A016152.P15774896534034646585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (2 ^ n) 2 : ℤ) * A000079 n : ℚ) / 2

end

end A016152.P15774896534034646585

namespace A016152

/-- `C(2^n, 2)*A000079(n)/2` -/
def P15774896534034646585.Spec : Prop :=
  ∀ n, P15774896534034646585.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P5359402024557977030

`(A081189(n)-A081187(n))/2`
-/

namespace A016152.P5359402024557977030
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A081189 n - A081187 n : ℚ) / 2

end

end A016152.P5359402024557977030

namespace A016152

/-- `(A081189(n)-A081187(n))/2` -/
def P5359402024557977030.Spec : Prop :=
  ∀ n, P5359402024557977030.a n = (A016152 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5359402024557977030.correct : P5359402024557977030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016152] [A016152.P5359402024557977030.a, A016152.P12719847848793856673.a] [A081187, A081187.P15459874817352552864.a, A081189, A081189.P3226669651347905204.a]

end A016152

/-! ## A016152.P1546648986414214507

`lcm(A006516(n), A081294(n))/2`
-/

namespace A016152.P1546648986414214507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm (A006516 n) (A081294 n) : ℚ) / 2

end

end A016152.P1546648986414214507

namespace A016152

/-- `lcm(A006516(n), A081294(n))/2` -/
def P1546648986414214507.Spec : Prop :=
  ∀ n, P1546648986414214507.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P15640666032835982609

`A006516(n)*A011782(n+1)/2`
-/

namespace A016152.P15640666032835982609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006516 n * A011782 (n + 1) : ℚ) / 2

end

end A016152.P15640666032835982609

namespace A016152

/-- `A006516(n)*A011782(n+1)/2` -/
def P15640666032835982609.Spec : Prop :=
  ∀ n, P15640666032835982609.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P7332032524550980294

`A011782(2*n)*A000225(n)/2`
-/

namespace A016152.P7332032524550980294
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (2 * n) * A000225 n : ℚ) / 2

end

end A016152.P7332032524550980294

namespace A016152

/-- `A011782(2*n)*A000225(n)/2` -/
def P7332032524550980294.Spec : Prop :=
  ∀ n, P7332032524550980294.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P2156396189731881804

`A000225(n)*A131577(2*n)/2`
-/

namespace A016152.P2156396189731881804
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 n * A131577 (2 * n) : ℚ) / 2

end

end A016152.P2156396189731881804

namespace A016152

/-- `A000225(n)*A131577(2*n)/2` -/
def P2156396189731881804.Spec : Prop :=
  ∀ n, P2156396189731881804.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P4147750119571958000

`C(A000079(n), 2)*Δ[A000225(n)]/2`
-/

namespace A016152.P4147750119571958000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.choose (A000079 n).toNat 2 : ℤ) * (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A016152.P4147750119571958000

namespace A016152

/-- `C(A000079(n), 2)*Δ[A000225(n)]/2` -/
def P4147750119571958000.Spec : Prop :=
  ∀ n, P4147750119571958000.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P15063218514295470044

`(A098657(2*n)-A098657(2*n+1))/2`
-/

namespace A016152.P15063218514295470044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098657 (2 * n) - A098657 (2 * n + 1) : ℚ) / 2

end

end A016152.P15063218514295470044

namespace A016152

/-- `(A098657(2*n)-A098657(2*n+1))/2` -/
def P15063218514295470044.Spec : Prop :=
  ∀ n, P15063218514295470044.a n = (A016152 n : ℚ)

end A016152

/-! ## A016152.P16327351439412046462

`A291779(A110654(record[A019426(n)]))`
-/

namespace A016152.P16327351439412046462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019426 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291779 (A110654 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat).toNat

end

end A016152.P16327351439412046462

namespace A016152

/-- `A291779(A110654(record[A019426(n)]))` -/
def P16327351439412046462.Spec : Prop :=
  ∀ n, P16327351439412046462.a n = A016152 n

end A016152

/-! ## A016152.P10744046525800765931

`A006516(n)*A094373(n)-A006516(n)`
-/

namespace A016152.P10744046525800765931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 n * A094373 n - A006516 n

end

end A016152.P10744046525800765931

namespace A016152

/-- `A006516(n)*A094373(n)-A006516(n)` -/
def P10744046525800765931.Spec : Prop :=
  ∀ n, P10744046525800765931.a n = A016152 n

end A016152

/-! ## A016152.P8575116906406051764

`A059409(n)/4`
-/

namespace A016152.P8575116906406051764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A059409 n : ℚ) / 4

end

end A016152.P8575116906406051764

namespace A016152

/-- `A059409(n)/4` -/
def P8575116906406051764.Spec : Prop :=
  ∀ n, P8575116906406051764.a n = (A016152 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P8575116906406051764.correct : P8575116906406051764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016152, Nat.add_sub_cancel, A016152.P8575116906406051764.a, A016152.P12719847848793856673.a, A059409, A059409.P13303064921923202936.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016152, Nat.add_sub_cancel, A016152.P8575116906406051764.a, A016152.P12719847848793856673.a, A059409, A059409.P13303064921923202936.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A016152

/-! ## A016152.P5288915411923424611

`(A155629(n)-1)/4`
-/

namespace A016152.P5288915411923424611
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155629 n - 1 : ℚ) / 4

end

end A016152.P5288915411923424611

namespace A016152

/-- `(A155629(n)-1)/4` -/
def P5288915411923424611.Spec : Prop :=
  ∀ n, P5288915411923424611.a n = (A016152 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P5288915411923424611.correct : P5288915411923424611.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016152, Nat.add_sub_cancel, A016152.P5288915411923424611.a, A016152.P12719847848793856673.a, A155629, A155629.P17056317773748712834.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016152, Nat.add_sub_cancel, A016152.P5288915411923424611.a, A016152.P12719847848793856673.a, A155629, A155629.P17056317773748712834.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A016152

/-! ## A016152.P15688751138932970162

`A291779(3*n)/4`
-/

namespace A016152.P15688751138932970162
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291779 (3 * n) : ℚ) / 4

end

end A016152.P15688751138932970162

namespace A016152

/-- `A291779(3*n)/4` -/
def P15688751138932970162.Spec : Prop :=
  ∀ n, P15688751138932970162.a n = (A016152 n : ℚ)

end A016152

/-!
# A016153: a(n) = (9^n-4^n)/5.

The programs for A016153, the canonical program `A016153.P16641770497363213505` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016153 has offset 0).

The definition of A016153 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(9^n-4^n)/5` (program `A016153.P1977689316804805999`, by `A016153.P1977689316804805999.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016153.P13532845234906945756

`ogf(x/(1-13x+36x^2))`
-/

namespace A016153.P13532845234906945756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -13, 36] n

end

end A016153.P13532845234906945756

namespace A016153

/-- `ogf(x/(1-13x+36x^2))` -/
def P13532845234906945756.Spec : Prop :=
  ∀ n, P13532845234906945756.a n = A016153 n

/-- Found by the tactic `generating_function`. -/
theorem P13532845234906945756.correct : P13532845234906945756.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016153, Nat.add_sub_cancel, A016153.P13532845234906945756.a, A016153.P16641770497363213505.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016153

/-! ## A016153.P16641770497363213505

`13*a(n-1)-36*a(n-2)` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016153

/-- `13*a(n-1)-36*a(n-2)` -/
def P16641770497363213505.Spec : Prop :=
  ∀ n, P16641770497363213505.a n = A016153 n

theorem P16641770497363213505.correct : P16641770497363213505.Spec := by
  intro n
  simp only [A016153]

end A016153

/-! ## A016153.P14556308368945138064

`A015441(2*n)`
-/

namespace A016153.P14556308368945138064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 (2 * n)

end

end A016153.P14556308368945138064

namespace A016153

/-- `A015441(2*n)` -/
def P14556308368945138064.Spec : Prop :=
  ∀ n, P14556308368945138064.a n = A016153 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14556308368945138064.correct : P14556308368945138064.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016153] [A016153.P14556308368945138064.a, A016153.P16641770497363213505.a] [A015441, A015441.P2265288869096009654.a]

end A016153

/-! ## A016153.P1977689316804805999

`(9^n-4^n)/5`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A016153.P1977689316804805999
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ n : ℤ) - (4 ^ n : ℤ) : ℚ) / 5

end

end A016153.P1977689316804805999

namespace A016153

/-- `(9^n-4^n)/5` -/
def P1977689316804805999.Spec : Prop :=
  ∀ n, P1977689316804805999.a n = (A016153 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1977689316804805999.correct : P1977689316804805999.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016153, Nat.add_sub_cancel, A016153.P1977689316804805999.a, A016153.P16641770497363213505.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016153, Nat.add_sub_cancel, A016153.P1977689316804805999.a, A016153.P16641770497363213505.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016153

/-! ## A016153.P3808676273227761092

`4^(n-1)+9*a(n-1)` with `a(0)=0`
-/

namespace A016153.P3808676273227761092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0] fun n a =>
  (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 9 * a (n - 1)

end

end A016153.P3808676273227761092

namespace A016153

/-- `4^(n-1)+9*a(n-1)` -/
def P3808676273227761092.Spec : Prop :=
  ∀ n, P3808676273227761092.a n = (A016153 n : ℚ)

end A016153

/-! ## A016153.P12229819555294877711

`A167910(2*n)`
-/

namespace A016153.P12229819555294877711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167910 (2 * n)

end

end A016153.P12229819555294877711

namespace A016153

/-- `A167910(2*n)` -/
def P12229819555294877711.Spec : Prop :=
  ∀ n, P12229819555294877711.a n = A016153 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12229819555294877711.correct : P12229819555294877711.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016153] [A016153.P12229819555294877711.a, A016153.P16641770497363213505.a] [A167910, A167910.P1736445513397883246.a]

end A016153

/-! ## A016153.P10724280832302762545

`record[-A091005(n)]`
-/

namespace A016153.P10724280832302762545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A091005 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016153.P10724280832302762545

namespace A016153

/-- `record[-A091005(n)]` -/
def P10724280832302762545.Spec : Prop :=
  ∀ n, P10724280832302762545.a n = A016153 n

end A016153

/-! ## A016153.P361732721849722227

`abs(A091005(Δ[n²]))`
-/

namespace A016153.P361732721849722227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A091005 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat|

end

end A016153.P361732721849722227

namespace A016153

/-- `abs(A091005(Δ[n²]))` -/
def P361732721849722227.Spec : Prop :=
  ∀ n, P361732721849722227.a n = A016153 n

end A016153

/-! ## A016153.P11649246948054484345

`record[A015441(A014681(n))]`
-/

namespace A016153.P11649246948054484345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015441 (A014681 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016153.P11649246948054484345

namespace A016153

/-- `record[A015441(A014681(n))]` -/
def P11649246948054484345.Spec : Prop :=
  ∀ n, P11649246948054484345.a n = A016153 n

end A016153

/-! ## A016153.P2522054150514758400

`lcm(A015441(n), A087451(n))`
-/

namespace A016153.P2522054150514758400
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A015441 n) (A087451 n)

end

end A016153.P2522054150514758400

namespace A016153

/-- `lcm(A015441(n), A087451(n))` -/
def P2522054150514758400.Spec : Prop :=
  ∀ n, (P2522054150514758400.a n : ℤ) = A016153 n

end A016153

/-! ## A016153.P18327803491655014387

`2*A015577(n)-A015521(n)`
-/

namespace A016153.P18327803491655014387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A015577 n - A015521 n

end

end A016153.P18327803491655014387

namespace A016153

/-- `2*A015577(n)-A015521(n)` -/
def P18327803491655014387.Spec : Prop :=
  ∀ n, P18327803491655014387.a n = A016153 n

end A016153

/-! ## A016153.P5124035126383412471

`A096951(n)-A102901(2*n)`
-/

namespace A016153.P5124035126383412471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096951 n - A102901 (2 * n)

end

end A016153.P5124035126383412471

namespace A016153

/-- `A096951(n)-A102901(2*n)` -/
def P5124035126383412471.Spec : Prop :=
  ∀ n, P5124035126383412471.a n = A016153 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P5124035126383412471.correct : P5124035126383412471.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016153] [A016153.P5124035126383412471.a, A016153.P16641770497363213505.a] [A096951, A096951.P3902693748175041984.a, A102901, A102901.P7368539146466770005.a, A015441, A015441.P2265288869096009654.a]

end A016153

/-! ## A016153.P18300071382864794108

`A232015(2*n)-A122803(n)²`
-/

namespace A016153.P18300071382864794108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232015 (2 * n) - A122803 n ^ 2

end

end A016153.P18300071382864794108

namespace A016153

/-- `A232015(2*n)-A122803(n)²` -/
def P18300071382864794108.Spec : Prop :=
  ∀ n, P18300071382864794108.a n = A016153 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18300071382864794108.correct : P18300071382864794108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016153] [A016153.P18300071382864794108.a, A016153.P16641770497363213505.a] [A122803, A122803.P220057073400853330.a, A232015, A232015.P12034488493438073734.a]

end A016153

/-! ## A016153.P15180742149509957001

`record[gcd(A167910(n+1), A167910(n))]`
-/

namespace A016153.P15180742149509957001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A167910 (n + 1)) (A167910 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016153.P15180742149509957001

namespace A016153

/-- `record[gcd(A167910(n+1), A167910(n))]` -/
def P15180742149509957001.Spec : Prop :=
  ∀ n, (P15180742149509957001.a n : ℤ) = A016153 n

end A016153

/-! ## A016153.P13681792950416990366

`∑[A102901(n)]²-A102901(n)²`
-/

namespace A016153.P13681792950416990366
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - A102901 n ^ 2

end

end A016153.P13681792950416990366

namespace A016153

/-- `∑[A102901(n)]²-A102901(n)²` -/
def P13681792950416990366.Spec : Prop :=
  ∀ n, P13681792950416990366.a n = A016153 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13681792950416990366.correct : P13681792950416990366.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016153] [A016153.P13681792950416990366.f1, A016153.P13681792950416990366.a, A016153.P16641770497363213505.a] [A102901, A102901.P7368539146466770005.a]

end A016153

/-! ## A016153.P2052012321338280746

`A091002(2*n)+A091001(2*n)`
-/

namespace A016153.P2052012321338280746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091002 (2 * n) + A091001 (2 * n)

end

end A016153.P2052012321338280746

namespace A016153

/-- `A091002(2*n)+A091001(2*n)` -/
def P2052012321338280746.Spec : Prop :=
  ∀ n, P2052012321338280746.a n = A016153 n

end A016153

/-! ## A016153.P11634144989081353641

`A232015(2*n)-A099430(2*n)`
-/

namespace A016153.P11634144989081353641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232015 (2 * n) - A099430 (2 * n)

end

end A016153.P11634144989081353641

namespace A016153

/-- `A232015(2*n)-A099430(2*n)` -/
def P11634144989081353641.Spec : Prop :=
  ∀ n, P11634144989081353641.a n = A016153 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11634144989081353641.correct : P11634144989081353641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016153] [A016153.P11634144989081353641.a, A016153.P16641770497363213505.a] [A099430, A099430.P5657682657797432528.a, A232015, A232015.P12034488493438073734.a]

end A016153

/-! ## A016153.P16603691255647529437

`A102901(2*n)-A232015(2*n)`
-/

namespace A016153.P16603691255647529437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102901 (2 * n) - A232015 (2 * n)

end

end A016153.P16603691255647529437

namespace A016153

/-- `A102901(2*n)-A232015(2*n)` -/
def P16603691255647529437.Spec : Prop :=
  ∀ n, P16603691255647529437.a n = A016153 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16603691255647529437.correct : P16603691255647529437.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016153] [A016153.P16603691255647529437.a, A016153.P16641770497363213505.a] [A102901, A102901.P7368539146466770005.a, A232015, A232015.P12034488493438073734.a]

end A016153

/-! ## A016153.P3956435637299654338

`A232015(2*n)-A122803(2*n)`
-/

namespace A016153.P3956435637299654338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232015 (2 * n) - A122803 (2 * n)

end

end A016153.P3956435637299654338

namespace A016153

/-- `A232015(2*n)-A122803(2*n)` -/
def P3956435637299654338.Spec : Prop :=
  ∀ n, P3956435637299654338.a n = A016153 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3956435637299654338.correct : P3956435637299654338.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016153] [A016153.P3956435637299654338.a, A016153.P16641770497363213505.a] [A122803, A122803.P220057073400853330.a, A232015, A232015.P12034488493438073734.a]

end A016153

/-!
# A016155: Inverse of 2146th cyclotomic polynomial.

The programs for A016155, there is no canonical definition to state claims against.
-/

/-! ## A016155.P11188970047978236331

`A015082(n)*A033999(n)`
-/

namespace A016155.P11188970047978236331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015082 n * A033999 n

end

end A016155.P11188970047978236331

/-! ## A016155.P2574322227541790299

`A016068(n)/A033999(∑[A139250(n)])`
-/

namespace A016155.P2574322227541790299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139250 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016068 n : ℚ) / (A033999 (∑ j ∈ Finset.range (n + 1), f1 j).toNat : ℚ)

end

end A016155.P2574322227541790299

/-! ## A016155.P6370133108770868305

`-1%A069892(2*n+3)*a(n-1)` with `a(0)=1`
-/

namespace A016155.P6370133108770868305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (-1) (A069892 (2 * n + 3)) * a (n - 1)

end

end A016155.P6370133108770868305

/-! ## A016155.P18255818133778580113

`(-A016068(n)^A355295(n))^n`
-/

namespace A016155.P18255818133778580113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-((A016068 n : ℚ) ^ (A355295 n : ℤ))) ^ n

end

end A016155.P18255818133778580113

/-!
# A016156: Inverse of 2147th cyclotomic polynomial.

The programs for A016156, the canonical program `A016156.P1939154745242253673` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016156 has offset 0).

The definition of A016156 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 113 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016156.P6028357803915320125

`C(2, A262669(A000700(n)))`
-/

namespace A016156.P6028357803915320125
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A262669 (A000700 n).toNat).toNat

end

end A016156.P6028357803915320125

namespace A016156

/-- `C(2, A262669(A000700(n)))` -/
def P6028357803915320125.Spec : Prop :=
  ∀ n, (P6028357803915320125.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P2203575458898893491

`C(2, A289207(A308977(n)))`
-/

namespace A016156.P2203575458898893491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A289207 (A308977 n).toNat).toNat

end

end A016156.P2203575458898893491

namespace A016156

/-- `C(2, A289207(A308977(n)))` -/
def P2203575458898893491.Spec : Prop :=
  ∀ n, (P2203575458898893491.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P1939154745242253673

`A154272(A111897(n+1)!)`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A016156

/-- `A154272(A111897(n+1)!)` -/
def P1939154745242253673.Spec : Prop :=
  ∀ n, P1939154745242253673.a n = A016156 n

theorem P1939154745242253673.correct : P1939154745242253673.Spec := by
  intro n
  simp only [A016156]

end A016156

/-! ## A016156.P9004439393887570482

`A365073(∑[A374092(n)])%2`
-/

namespace A016156.P9004439393887570482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A365073 (∑ j ∈ Finset.range (n + 1), f1 j).toNat) 2

end

end A016156.P9004439393887570482

namespace A016156

/-- `A365073(∑[A374092(n)])%2` -/
def P9004439393887570482.Spec : Prop :=
  ∀ n, P9004439393887570482.a n = A016156 n

end A016156

/-! ## A016156.P9042270351305923059

`C(2, ∑[A393082(A347470(n))])`
-/

namespace A016156.P9042270351305923059
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393082 (A347470 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016156.P9042270351305923059

namespace A016156

/-- `C(2, ∑[A393082(A347470(n))])` -/
def P9042270351305923059.Spec : Prop :=
  ∀ n, (P9042270351305923059.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P17977637176101525074

`A250120(A071809(n+5))%2`
-/

namespace A016156.P17977637176101525074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A250120 (A071809 (n + 5)).toNat) 2

end

end A016156.P17977637176101525074

namespace A016156

/-- `A250120(A071809(n+5))%2` -/
def P17977637176101525074.Spec : Prop :=
  ∀ n, P17977637176101525074.a n = A016156 n

end A016156

/-! ## A016156.P4683931558895438019

`A000007(floor(Δ[A000009(n)]/10))`
-/

namespace A016156.P4683931558895438019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 ⌊(f1 (n + 1) - f1 n : ℚ) / 10⌋.toNat

end

end A016156.P4683931558895438019

namespace A016156

/-- `A000007(floor(Δ[A000009(n)]/10))` -/
def P4683931558895438019.Spec : Prop :=
  ∀ n, P4683931558895438019.a n = A016156 n

end A016156

/-! ## A016156.P12114658456366675682

`C(n+1, A178334(A253170(n+1))+n)`
-/

namespace A016156.P12114658456366675682
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (A178334 (A253170 (n + 1)).toNat + (n : ℤ)).toNat

end

end A016156.P12114658456366675682

namespace A016156

/-- `C(n+1, A178334(A253170(n+1))+n)` -/
def P12114658456366675682.Spec : Prop :=
  ∀ n, (P12114658456366675682.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P9618117335701463287

`C(A001285(n), A130520(A195852(n)))`
-/

namespace A016156.P9618117335701463287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001285 n).toNat (A130520 (A195852 n).toNat).toNat

end

end A016156.P9618117335701463287

namespace A016156

/-- `C(A001285(n), A130520(A195852(n)))` -/
def P9618117335701463287.Spec : Prop :=
  ∀ n, (P9618117335701463287.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P6432622205743609352

`C(A316826(n), A130520(A195852(n)))`
-/

namespace A016156.P6432622205743609352
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A316826 n).toNat (A130520 (A195852 n).toNat).toNat

end

end A016156.P6432622205743609352

namespace A016156

/-- `C(A316826(n), A130520(A195852(n)))` -/
def P6432622205743609352.Spec : Prop :=
  ∀ n, (P6432622205743609352.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P8516764056626968630

`C(A317189(n), A130520(A195852(n)))`
-/

namespace A016156.P8516764056626968630
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A317189 n).toNat (A130520 (A195852 n).toNat).toNat

end

end A016156.P8516764056626968630

namespace A016156

/-- `C(A317189(n), A130520(A195852(n)))` -/
def P8516764056626968630.Spec : Prop :=
  ∀ n, (P8516764056626968630.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P6919195773151753632

`C(A000010(A175782(n)), A175782(n+1))`
-/

namespace A016156.P6919195773151753632
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000010 (A175782 n).toNat).toNat (A175782 (n + 1)).toNat

end

end A016156.P6919195773151753632

namespace A016156

/-- `C(A000010(A175782(n)), A175782(n+1))` -/
def P6919195773151753632.Spec : Prop :=
  ∀ n, (P6919195773151753632.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P5565560953691296403

`C(n, lt[A141605(n+3), 3])`
-/

namespace A016156.P5565560953691296403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141605 (n + 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A016156.P5565560953691296403

namespace A016156

/-- `C(n, lt[A141605(n+3), 3])` -/
def P5565560953691296403.Spec : Prop :=
  ∀ n, (P5565560953691296403.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P17089985997472879589

`C(A100063(n), A326542(n))`
-/

namespace A016156.P17089985997472879589
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A100063 n).toNat (A326542 n).toNat

end

end A016156.P17089985997472879589

namespace A016156

/-- `C(A100063(n), A326542(n))` -/
def P17089985997472879589.Spec : Prop :=
  ∀ n, (P17089985997472879589.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P11401810851332890266

`C(runs[A284391(2*(n+2))], A326542(n))`
-/

namespace A016156.P11401810851332890266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284391 (2 * (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) (A326542 n).toNat

end

end A016156.P11401810851332890266

namespace A016156

/-- `C(runs[A284391(2*(n+2))], A326542(n))` -/
def P11401810851332890266.Spec : Prop :=
  ∀ n, (P11401810851332890266.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P11798599055500549707

`C(A210851(n), A005843(A326542(n)))`
-/

namespace A016156.P11798599055500549707
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A210851 n).toNat (A005843 (A326542 n).toNat).toNat

end

end A016156.P11798599055500549707

namespace A016156

/-- `C(A210851(n), A005843(A326542(n)))` -/
def P11798599055500549707.Spec : Prop :=
  ∀ n, (P11798599055500549707.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P16032787999674743536

`C(A035188(A000203(n+1)), A326542(n))`
-/

namespace A016156.P16032787999674743536
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A035188 (A000203 (n + 1)).toNat).toNat (A326542 n).toNat

end

end A016156.P16032787999674743536

namespace A016156

/-- `C(A035188(A000203(n+1)), A326542(n))` -/
def P16032787999674743536.Spec : Prop :=
  ∀ n, (P16032787999674743536.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P17167868662929428334

`C(A072911(A290843(n+1)), A326542(n))`
-/

namespace A016156.P17167868662929428334
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A072911 (A290843 (n + 1)).toNat).toNat (A326542 n).toNat

end

end A016156.P17167868662929428334

namespace A016156

/-- `C(A072911(A290843(n+1)), A326542(n))` -/
def P17167868662929428334.Spec : Prop :=
  ∀ n, (P17167868662929428334.a n : ℤ) = A016156 n

end A016156

/-! ## A016156.P3673411727281841987

`A353682(3^A236241(n+1)+2)`
-/

namespace A016156.P3673411727281841987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353682 (SequenceMachineLib.roundAway ((3 : ℚ) ^ (A236241 (n + 1) : ℤ) + 2)).toNat

end

end A016156.P3673411727281841987

namespace A016156

/-- `A353682(3^A236241(n+1)+2)` -/
def P3673411727281841987.Spec : Prop :=
  ∀ n, P3673411727281841987.a n = A016156 n

end A016156

/-! ## A016156.P12501466051522991991

`A094497(n)^A345166(A065033(n))`
-/

namespace A016156.P12501466051522991991
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094497 n : ℚ) ^ (A345166 (A065033 n).toNat : ℤ)

end

end A016156.P12501466051522991991

namespace A016156

/-- `A094497(n)^A345166(A065033(n))` -/
def P12501466051522991991.Spec : Prop :=
  ∀ n, P12501466051522991991.a n = (A016156 n : ℚ)

end A016156

/-!
# A016157: Expansion of g.f. 1/((1-4*x)*(1-10*x)).

The programs for A016157, the canonical program `A016157.P11380677636563309721` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016157 has offset 0).

The definition of A016157 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+40x^2))` (program `A016157.P11380677636563309721`, by `A016157.P11380677636563309721.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016157.P11380677636563309721

`ogf(1/(1-14x+40x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016157

/-- `ogf(1/(1-14x+40x^2))` -/
def P11380677636563309721.Spec : Prop :=
  ∀ n, P11380677636563309721.a n = A016157 n

theorem P11380677636563309721.correct : P11380677636563309721.Spec := by
  intro n
  simp only [A016157]

end A016157

/-! ## A016157.P98442681734758247

`4*a(n-1)+10^n` with `a(0)=1`
-/

namespace A016157.P98442681734758247
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  4 * a (n - 1) + 10 ^ n

end

end A016157.P98442681734758247

namespace A016157

/-- `4*a(n-1)+10^n` -/
def P98442681734758247.Spec : Prop :=
  ∀ n, (P98442681734758247.a n : ℤ) = A016157 n

/-- Found by the tactic `generating_function`. -/
theorem P98442681734758247.correct : P98442681734758247.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016157, Nat.add_sub_cancel, A016157.P98442681734758247.a, A016157.P11380677636563309721.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016157

/-! ## A016157.P8885346988822432038

`(5*10^n-2*4^n)/3`
-/

namespace A016157.P8885346988822432038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * 10 ^ n : ℤ) - (2 * 4 ^ n : ℤ) : ℚ) / 3

end

end A016157.P8885346988822432038

namespace A016157

/-- `(5*10^n-2*4^n)/3` -/
def P8885346988822432038.Spec : Prop :=
  ∀ n, P8885346988822432038.a n = (A016157 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P8885346988822432038.correct : P8885346988822432038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016157, Nat.add_sub_cancel, A016157.P8885346988822432038.a, A016157.P11380677636563309721.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016157

/-! ## A016157.P6709293701017898040

`10^n+a(n-1)/(1/2)²` with `a(0)=1`
-/

namespace A016157.P6709293701017898040
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (10 ^ n : ℚ) + a (n - 1) / ((1 : ℚ) / 2) ^ 2

end

end A016157.P6709293701017898040

namespace A016157

/-- `10^n+a(n-1)/(1/2)²` -/
def P6709293701017898040.Spec : Prop :=
  ∀ n, P6709293701017898040.a n = (A016157 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6709293701017898040.correct : P6709293701017898040.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016157, Nat.add_sub_cancel, A016157.P6709293701017898040.a, A016157.P11380677636563309721.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016157

/-! ## A016157.P9528142866104186501

`2^n*A016127(n)`
-/

namespace A016157.P9528142866104186501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016127 n

end

end A016157.P9528142866104186501

namespace A016157

/-- `2^n*A016127(n)` -/
def P9528142866104186501.Spec : Prop :=
  ∀ n, P9528142866104186501.a n = A016157 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9528142866104186501.correct : P9528142866104186501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016157] [A016157.P9528142866104186501.a, A016157.P11380677636563309721.a] [A016127, A016127.P11311616760606984199.a]

end A016157

/-! ## A016157.P10292224320217359118

`A011557(n)+4*a(n-1)` with `a(0)=1`
-/

namespace A016157.P10292224320217359118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011557 n + 4 * a (n - 1)

end

end A016157.P10292224320217359118

namespace A016157

/-- `A011557(n)+4*a(n-1)` -/
def P10292224320217359118.Spec : Prop :=
  ∀ n, P10292224320217359118.a n = A016157 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10292224320217359118.correct : P10292224320217359118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016157] [A016157.P10292224320217359118.a, A016157.P11380677636563309721.a] [A011557, A011557.P11220211478167790856.a]

end A016157

/-! ## A016157.P15815084797439182170

`lcm(A016127(n), A122803(n))`
-/

namespace A016157.P15815084797439182170
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A016127 n) (A122803 n)

end

end A016157.P15815084797439182170

namespace A016157

/-- `lcm(A016127(n), A122803(n))` -/
def P15815084797439182170.Spec : Prop :=
  ∀ n, (P15815084797439182170.a n : ℤ) = A016157 n

end A016157

/-! ## A016157.P2575928193503319057

`A016127(n)+A000225(n)*A016127(n)`
-/

namespace A016157.P2575928193503319057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016127 n + A000225 n * A016127 n

end

end A016157.P2575928193503319057

namespace A016157

/-- `A016127(n)+A000225(n)*A016127(n)` -/
def P2575928193503319057.Spec : Prop :=
  ∀ n, P2575928193503319057.a n = A016157 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2575928193503319057.correct : P2575928193503319057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016157] [A016157.P2575928193503319057.a, A016157.P11380677636563309721.a] [A000225, A000225.P6535533121115206393.a, A016127, A016127.P11311616760606984199.a]

end A016157

/-! ## A016157.P4778333396010297273

`A000051(n)*A016127(n)-A016127(n)`
-/

namespace A016157.P4778333396010297273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A016127 n - A016127 n

end

end A016157.P4778333396010297273

namespace A016157

/-- `A000051(n)*A016127(n)-A016127(n)` -/
def P4778333396010297273.Spec : Prop :=
  ∀ n, P4778333396010297273.a n = A016157 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4778333396010297273.correct : P4778333396010297273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016157] [A016157.P4778333396010297273.a, A016157.P11380677636563309721.a] [A000051, A000051.P14067217022188782580.a, A016127, A016127.P11311616760606984199.a]

end A016157

/-!
# A016158: Expansion of g.f. 1/((1-4*x)*(1-11*x)).

The programs for A016158, the canonical program `A016158.P1170342684443735014` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016158 has offset 0).

The definition of A016158 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+44x^2))` (program `A016158.P1170342684443735014`, by `A016158.P1170342684443735014.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016158.P1170342684443735014

`ogf(1/(1-15x+44x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016158

/-- `ogf(1/(1-15x+44x^2))` -/
def P1170342684443735014.Spec : Prop :=
  ∀ n, P1170342684443735014.a n = A016158 n

theorem P1170342684443735014.correct : P1170342684443735014.Spec := by
  intro n
  simp only [A016158]

end A016158

/-! ## A016158.P7127457054888100275

`11*a(n-1)+4^n` with `a(0)=1`
-/

namespace A016158.P7127457054888100275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + 4 ^ n

end

end A016158.P7127457054888100275

namespace A016158

/-- `11*a(n-1)+4^n` -/
def P7127457054888100275.Spec : Prop :=
  ∀ n, (P7127457054888100275.a n : ℤ) = A016158 n

/-- Found by the tactic `generating_function`. -/
theorem P7127457054888100275.correct : P7127457054888100275.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016158, Nat.add_sub_cancel, A016158.P7127457054888100275.a, A016158.P1170342684443735014.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016158

/-! ## A016158.P2058707898738730056

`(11^(n+1)-2^(2*n+2))/7`
-/

namespace A016158.P2058707898738730056
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (2 ^ (2 * n + 2) : ℤ) : ℚ) / 7

end

end A016158.P2058707898738730056

namespace A016158

/-- `(11^(n+1)-2^(2*n+2))/7` -/
def P2058707898738730056.Spec : Prop :=
  ∀ n, P2058707898738730056.a n = (A016158 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2058707898738730056.correct : P2058707898738730056.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016158, Nat.add_sub_cancel, A016158.P2058707898738730056.a, A016158.P1170342684443735014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016158

/-! ## A016158.P14777176223755930324

`lcm(2, 4^n)+lcm(11, a(n-1))` with `a(0)=1`
-/

namespace A016158.P14777176223755930324
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 2 (4 ^ n) + Nat.lcm 11 (a (n - 1))

end

end A016158.P14777176223755930324

namespace A016158

/-- `lcm(2, 4^n)+lcm(11, a(n-1))` -/
def P14777176223755930324.Spec : Prop :=
  ∀ n, (P14777176223755930324.a n : ℤ) = A016158 n

end A016158

/-! ## A016158.P18160471704024662589

`round(A155632(n+1)/7)`
-/

namespace A016158.P18160471704024662589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A155632 (n + 1) : ℚ) / 7)

end

end A016158.P18160471704024662589

namespace A016158

/-- `round(A155632(n+1)/7)` -/
def P18160471704024662589.Spec : Prop :=
  ∀ n, P18160471704024662589.a n = A016158 n

end A016158

/-! ## A016158.P15756001416529020282

`lcm(11, a(n-1))+A000079(n)²` with `a(0)=1`
-/

namespace A016158.P15756001416529020282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 11 (a (n - 1)) : ℤ) + A000079 n ^ 2

end

end A016158.P15756001416529020282

namespace A016158

/-- `lcm(11, a(n-1))+A000079(n)²` -/
def P15756001416529020282.Spec : Prop :=
  ∀ n, P15756001416529020282.a n = A016158 n

end A016158

/-!
# A016159: Expansion of 1/((1-4*x)*(1-12*x)).

The programs for A016159, the canonical program `A016159.P12021002892594559866` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016159 has offset 0).

The definition of A016159 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+48x^2))` (program `A016159.P12021002892594559866`, by `A016159.P12021002892594559866.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016159.P12021002892594559866

`ogf(1/(1-16x+48x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016159

/-- `ogf(1/(1-16x+48x^2))` -/
def P12021002892594559866.Spec : Prop :=
  ∀ n, P12021002892594559866.a n = A016159 n

theorem P12021002892594559866.correct : P12021002892594559866.Spec := by
  intro n
  simp only [A016159]

end A016159

/-! ## A016159.P14381278172682145649

`12*a(n-1)+4^n` with `a(0)=1`
-/

namespace A016159.P14381278172682145649
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + 4 ^ n

end

end A016159.P14381278172682145649

namespace A016159

/-- `12*a(n-1)+4^n` -/
def P14381278172682145649.Spec : Prop :=
  ∀ n, (P14381278172682145649.a n : ℤ) = A016159 n

/-- Found by the tactic `generating_function`. -/
theorem P14381278172682145649.correct : P14381278172682145649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016159, Nat.add_sub_cancel, A016159.P14381278172682145649.a, A016159.P12021002892594559866.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016159

/-! ## A016159.P11278277920511780103

`2^(2*n-1)*(3^(n+1)-1)`
-/

namespace A016159.P11278277920511780103
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((2 * n : ℤ) - 1 : ℤ) * ((3 ^ (n + 1) : ℤ) - 1 : ℚ)

end

end A016159.P11278277920511780103

namespace A016159

/-- `2^(2*n-1)*(3^(n+1)-1)` -/
def P11278277920511780103.Spec : Prop :=
  ∀ n, P11278277920511780103.a n = (A016159 n : ℚ)

end A016159

/-! ## A016159.P2689937575775599534

`∑{#}[n, 3^#*4^n]`
-/

namespace A016159.P2689937575775599534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 ^ k * 4 ^ n

end

end A016159.P2689937575775599534

namespace A016159

/-- `∑{#}[n, 3^#*4^n]` -/
def P2689937575775599534.Spec : Prop :=
  ∀ n, (P2689937575775599534.a n : ℤ) = A016159 n

end A016159

/-! ## A016159.P7934367439093742858

`A024036(n)+xor(1, 12*a(n-1))` with `a(0)=1`
-/

namespace A016159.P7934367439093742858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024036 n + Int.xor 1 (12 * a (n - 1))

end

end A016159.P7934367439093742858

namespace A016159

/-- `A024036(n)+xor(1, 12*a(n-1))` -/
def P7934367439093742858.Spec : Prop :=
  ∀ n, P7934367439093742858.a n = A016159 n

end A016159

/-! ## A016159.P10170672767380411636

`record[A048328(n+1)*A122803(n)]`
-/

namespace A016159.P10170672767380411636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048328 (n + 1) * A122803 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016159.P10170672767380411636

namespace A016159

/-- `record[A048328(n+1)*A122803(n)]` -/
def P10170672767380411636.Spec : Prop :=
  ∀ n, P10170672767380411636.a n = A016159 n

end A016159

/-! ## A016159.P11911496581135999684

`A016129(n)+A000225(n)*A016129(n)`
-/

namespace A016159.P11911496581135999684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016129 n + A000225 n * A016129 n

end

end A016159.P11911496581135999684

namespace A016159

/-- `A016129(n)+A000225(n)*A016129(n)` -/
def P11911496581135999684.Spec : Prop :=
  ∀ n, P11911496581135999684.a n = A016159 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11911496581135999684.correct : P11911496581135999684.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016159] [A016159.P11911496581135999684.a, A016159.P12021002892594559866.a] [A000225, A000225.P6535533121115206393.a, A016129, A016129.P10937960504158751688.a]

end A016159

/-! ## A016159.P11233152170074521922

`A000051(n)*A016129(n)-A016129(n)`
-/

namespace A016159.P11233152170074521922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n * A016129 n - A016129 n

end

end A016159.P11233152170074521922

namespace A016159

/-- `A000051(n)*A016129(n)-A016129(n)` -/
def P11233152170074521922.Spec : Prop :=
  ∀ n, P11233152170074521922.a n = A016159 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11233152170074521922.correct : P11233152170074521922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016159] [A016159.P11233152170074521922.a, A016159.P12021002892594559866.a] [A000051, A000051.P14067217022188782580.a, A016129, A016129.P10937960504158751688.a]

end A016159

/-! ## A016159.P12395877384687620547

`A000302(n)*A007051(n+1)-A000302(n)`
-/

namespace A016159.P12395877384687620547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 n * A007051 (n + 1) - A000302 n

end

end A016159.P12395877384687620547

namespace A016159

/-- `A000302(n)*A007051(n+1)-A000302(n)` -/
def P12395877384687620547.Spec : Prop :=
  ∀ n, P12395877384687620547.a n = A016159 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12395877384687620547.correct : P12395877384687620547.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016159] [A016159.P12395877384687620547.a, A016159.P12021002892594559866.a] [A000302, A000302.P5166485833484575275.a, A007051, A007051.P7538091996316338365.a]

end A016159

/-!
# A016161: Expansion of g.f. 1/((1-5*x)*(1-7*x)).

The programs for A016161, the canonical program `A016161.P18123315951589382043` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016161 has offset 0).

The definition of A016161 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-12x+35x^2))` (program `A016161.P18123315951589382043`, by `A016161.P18123315951589382043.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016161.P18123315951589382043

`ogf(1/(1-12x+35x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016161

/-- `ogf(1/(1-12x+35x^2))` -/
def P18123315951589382043.Spec : Prop :=
  ∀ n, P18123315951589382043.a n = A016161 n

theorem P18123315951589382043.correct : P18123315951589382043.Spec := by
  intro n
  simp only [A016161]

end A016161

/-! ## A016161.P15394518219996675423

`7*a(n-1)+5^n` with `a(0)=1`
-/

namespace A016161.P15394518219996675423
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  7 * a (n - 1) + 5 ^ n

end

end A016161.P15394518219996675423

namespace A016161

/-- `7*a(n-1)+5^n` -/
def P15394518219996675423.Spec : Prop :=
  ∀ n, (P15394518219996675423.a n : ℤ) = A016161 n

/-- Found by the tactic `generating_function`. -/
theorem P15394518219996675423.correct : P15394518219996675423.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016161, Nat.add_sub_cancel, A016161.P15394518219996675423.a, A016161.P18123315951589382043.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016161

/-! ## A016161.P15904908979846206951

`(7^(n+1)-5^(n+1))/2`
-/

namespace A016161.P15904908979846206951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((7 ^ (n + 1) : ℤ) - (5 ^ (n + 1) : ℤ) : ℚ) / 2

end

end A016161.P15904908979846206951

namespace A016161

/-- `(7^(n+1)-5^(n+1))/2` -/
def P15904908979846206951.Spec : Prop :=
  ∀ n, P15904908979846206951.a n = (A016161 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15904908979846206951.correct : P15904908979846206951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016161, Nat.add_sub_cancel, A016161.P15904908979846206951.a, A016161.P18123315951589382043.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016161

/-! ## A016161.P15424085103020448995

`A081200(n+1)`
-/

namespace A016161.P15424085103020448995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081200 (n + 1)

end

end A016161.P15424085103020448995

namespace A016161

/-- `A081200(n+1)` -/
def P15424085103020448995.Spec : Prop :=
  ∀ n, P15424085103020448995.a n = A016161 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15424085103020448995.correct : P15424085103020448995.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016161, Nat.add_sub_cancel, A016161.P15424085103020448995.a, A016161.P18123315951589382043.a, A081200, A081200.P10632035818669258062.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -12, 35] [1] [1, -12, 35] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1] [1, -12, 35] [1] [1, -12, 35] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016161

/-! ## A016161.P8229061596020595471

`lcm(5, a(n-1))+7^n` with `a(0)=1`
-/

namespace A016161.P8229061596020595471
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 5 (a (n - 1)) + 7 ^ n

end

end A016161.P8229061596020595471

namespace A016161

/-- `lcm(5, a(n-1))+7^n` -/
def P8229061596020595471.Spec : Prop :=
  ∀ n, (P8229061596020595471.a n : ℤ) = A016161 n

end A016161

/-! ## A016161.P9455981259338269994

`∑[abs(Δ[A081200(n)])]`
-/

namespace A016161.P9455981259338269994
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081200 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016161.P9455981259338269994

namespace A016161

/-- `∑[abs(Δ[A081200(n)])]` -/
def P9455981259338269994.Spec : Prop :=
  ∀ n, P9455981259338269994.a n = A016161 n

end A016161

/-! ## A016161.P1643240264125528058

`record[A081200(abs(1-n))]`
-/

namespace A016161.P1643240264125528058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081200 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016161.P1643240264125528058

namespace A016161

/-- `record[A081200(abs(1-n))]` -/
def P1643240264125528058.Spec : Prop :=
  ∀ n, P1643240264125528058.a n = A016161 n

end A016161

/-! ## A016161.P11309135088549268018

`A081033(n)-a(n-1)` with `a(0)=1`
-/

namespace A016161.P11309135088549268018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081033 n - a (n - 1)

end

end A016161.P11309135088549268018

namespace A016161

/-- `A081033(n)-a(n-1)` -/
def P11309135088549268018.Spec : Prop :=
  ∀ n, P11309135088549268018.a n = A016161 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11309135088549268018.correct : P11309135088549268018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016161] [A016161.P11309135088549268018.a, A016161.P18123315951589382043.a] [A081033, A081033.P6880637387556337734.a]

end A016161

/-! ## A016161.P1046114100827940952

`∑{#}[n, C(n, #)*A080962(#)]`
-/

namespace A016161.P1046114100827940952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A080962 k

end

end A016161.P1046114100827940952

namespace A016161

/-- `∑{#}[n, C(n, #)*A080962(#)]` -/
def P1046114100827940952.Spec : Prop :=
  ∀ n, P1046114100827940952.a n = A016161 n

end A016161

/-! ## A016161.P1315689922487427051

`∑{#}[n+1, C(n+1, #)*A081199(#)]`
-/

namespace A016161.P1315689922487427051
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A081199 k

end

end A016161.P1315689922487427051

namespace A016161

/-- `∑{#}[n+1, C(n+1, #)*A081199(#)]` -/
def P1315689922487427051.Spec : Prop :=
  ∀ n, P1315689922487427051.a n = A016161 n

end A016161

/-! ## A016161.P5722904813986883539

`A034494(n+1)-A034478(n+1)`
-/

namespace A016161.P5722904813986883539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034494 (n + 1) - A034478 (n + 1)

end

end A016161.P5722904813986883539

namespace A016161

/-- `A034494(n+1)-A034478(n+1)` -/
def P5722904813986883539.Spec : Prop :=
  ∀ n, P5722904813986883539.a n = A016161 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5722904813986883539.correct : P5722904813986883539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016161] [A016161.P5722904813986883539.a, A016161.P18123315951589382043.a] [A034478, A034478.P14299507060647208907.a, A034494, A034494.P6152540667453221608.a]

end A016161

/-! ## A016161.P14924746244849899142

`A120741(n+1)+1-A034478(n+1)`
-/

namespace A016161.P14924746244849899142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120741 (n + 1) + (1 - A034478 (n + 1))

end

end A016161.P14924746244849899142

namespace A016161

/-- `A120741(n+1)+1-A034478(n+1)` -/
def P14924746244849899142.Spec : Prop :=
  ∀ n, P14924746244849899142.a n = A016161 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14924746244849899142.correct : P14924746244849899142.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016161] [A016161.P14924746244849899142.a, A016161.P18123315951589382043.a] [A034478, A034478.P14299507060647208907.a, A120741, A120741.P5110243079029674494.a]

end A016161

/-!
# A016162: Expansion of 1/((1-5*x)*(1-8*x)).

The programs for A016162, the canonical program `A016162.P16172727279321992030` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016162 has offset 0).

The definition of A016162 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-13x+40x^2))` (program `A016162.P16172727279321992030`, by `A016162.P16172727279321992030.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016162.P16172727279321992030

`ogf(1/(1-13x+40x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016162

/-- `ogf(1/(1-13x+40x^2))` -/
def P16172727279321992030.Spec : Prop :=
  ∀ n, P16172727279321992030.a n = A016162 n

theorem P16172727279321992030.correct : P16172727279321992030.Spec := by
  intro n
  simp only [A016162]

end A016162

/-! ## A016162.P6293440392599841634

`8*a(n-1)+5^n` with `a(0)=1`
-/

namespace A016162.P6293440392599841634
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  8 * a (n - 1) + 5 ^ n

end

end A016162.P6293440392599841634

namespace A016162

/-- `8*a(n-1)+5^n` -/
def P6293440392599841634.Spec : Prop :=
  ∀ n, (P6293440392599841634.a n : ℤ) = A016162 n

/-- Found by the tactic `generating_function`. -/
theorem P6293440392599841634.correct : P6293440392599841634.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016162, Nat.add_sub_cancel, A016162.P6293440392599841634.a, A016162.P16172727279321992030.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016162

/-! ## A016162.P9099999658955570912

`(8^(n+1)-5^(n+1))/3`
-/

namespace A016162.P9099999658955570912
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 ^ (n + 1) : ℤ) - (5 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016162.P9099999658955570912

namespace A016162

/-- `(8^(n+1)-5^(n+1))/3` -/
def P9099999658955570912.Spec : Prop :=
  ∀ n, P9099999658955570912.a n = (A016162 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9099999658955570912.correct : P9099999658955570912.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016162, Nat.add_sub_cancel, A016162.P9099999658955570912.a, A016162.P16172727279321992030.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016162

/-! ## A016162.P17480524390589729637

`lcm(5, a(n-1))+8^n` with `a(0)=1`
-/

namespace A016162.P17480524390589729637
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 5 (a (n - 1)) + 8 ^ n

end

end A016162.P17480524390589729637

namespace A016162

/-- `lcm(5, a(n-1))+8^n` -/
def P17480524390589729637.Spec : Prop :=
  ∀ n, (P17480524390589729637.a n : ℤ) = A016162 n

end A016162

/-! ## A016162.P2481276149908339807

`∑{#}[n, 8^(n-#)*5^#]`
-/

namespace A016162.P2481276149908339807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (8 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (5 ^ k : ℚ)

end

end A016162.P2481276149908339807

namespace A016162

/-- `∑{#}[n, 8^(n-#)*5^#]` -/
def P2481276149908339807.Spec : Prop :=
  ∀ n, P2481276149908339807.a n = (A016162 n : ℚ)

end A016162

/-! ## A016162.P1602291361413141309

`∑[(8/5)^n]*A000351(n)`
-/

namespace A016162.P1602291361413141309
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((8 : ℚ) / 5) ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000351 n : ℚ)

end

end A016162.P1602291361413141309

namespace A016162

/-- `∑[(8/5)^n]*A000351(n)` -/
def P1602291361413141309.Spec : Prop :=
  ∀ n, P1602291361413141309.a n = (A016162 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1602291361413141309.correct : P1602291361413141309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016162] [A016162.P1602291361413141309.f1, A016162.P1602291361413141309.a, A016162.P16172727279321992030.a] [A000351, A000351.P3157381177678935815.a]

end A016162

/-! ## A016162.P2574573846876738536

`A001018(n)+lcm(5, a(n-1))` with `a(0)=1`
-/

namespace A016162.P2574573846876738536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001018 n + (Int.lcm 5 (a (n - 1)) : ℤ)

end

end A016162.P2574573846876738536

namespace A016162

/-- `A001018(n)+lcm(5, a(n-1))` -/
def P2574573846876738536.Spec : Prop :=
  ∀ n, P2574573846876738536.a n = A016162 n

end A016162

/-! ## A016162.P11723202849367002411

`2*A016131(n)-A016127(n)`
-/

namespace A016162.P11723202849367002411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016131 n - A016127 n

end

end A016162.P11723202849367002411

namespace A016162

/-- `2*A016131(n)-A016127(n)` -/
def P11723202849367002411.Spec : Prop :=
  ∀ n, P11723202849367002411.a n = A016162 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11723202849367002411.correct : P11723202849367002411.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016162, Nat.add_sub_cancel, A016162.P11723202849367002411.a, A016162.P16172727279321992030.a, A016127, A016127.P11311616760606984199.a, A016131, A016131.P14985716557385400033.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -13, 40] [1, -7, 10] [1, -20, 141, -410, 400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 16] [1, -10, 25] [1, -20, 141, -410, 400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -7, 10] [1, -13, 40] [1, -20, 141, -410, 400] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016162

/-! ## A016162.P523010703744825346

`A000079(n+1)*A002450(n+1)-A016127(n)`
-/

namespace A016162.P523010703744825346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) * A002450 (n + 1) - A016127 n

end

end A016162.P523010703744825346

namespace A016162

/-- `A000079(n+1)*A002450(n+1)-A016127(n)` -/
def P523010703744825346.Spec : Prop :=
  ∀ n, P523010703744825346.a n = A016162 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P523010703744825346.correct : P523010703744825346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016162] [A016162.P523010703744825346.a, A016162.P16172727279321992030.a] [A000079, A000079.P10855139691139572931.a, A002450, A002450.P11965591501849022414.a, A016127, A016127.P11311616760606984199.a]

end A016162

/-!
# A016163: Expansion of 1/((1-5*x)*(1-9*x)).

The programs for A016163, the canonical program `A016163.P10799309889817842014` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016163 has offset 0).

The definition of A016163 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+45x^2))` (program `A016163.P10799309889817842014`, by `A016163.P10799309889817842014.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016163.P10799309889817842014

`ogf(1/(1-14x+45x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016163

/-- `ogf(1/(1-14x+45x^2))` -/
def P10799309889817842014.Spec : Prop :=
  ∀ n, P10799309889817842014.a n = A016163 n

theorem P10799309889817842014.correct : P10799309889817842014.Spec := by
  intro n
  simp only [A016163]

end A016163

/-! ## A016163.P2998526495991273584

`9*a(n-1)+5^n` with `a(0)=1`
-/

namespace A016163.P2998526495991273584
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) + 5 ^ n

end

end A016163.P2998526495991273584

namespace A016163

/-- `9*a(n-1)+5^n` -/
def P2998526495991273584.Spec : Prop :=
  ∀ n, (P2998526495991273584.a n : ℤ) = A016163 n

/-- Found by the tactic `generating_function`. -/
theorem P2998526495991273584.correct : P2998526495991273584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016163, Nat.add_sub_cancel, A016163.P2998526495991273584.a, A016163.P10799309889817842014.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016163

/-! ## A016163.P12998412689808089312

`(9^(n+1)-5^(n+1))/4`
-/

namespace A016163.P12998412689808089312
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 1) : ℤ) - (5 ^ (n + 1) : ℤ) : ℚ) / 4

end

end A016163.P12998412689808089312

namespace A016163

/-- `(9^(n+1)-5^(n+1))/4` -/
def P12998412689808089312.Spec : Prop :=
  ∀ n, P12998412689808089312.a n = (A016163 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12998412689808089312.correct : P12998412689808089312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016163, Nat.add_sub_cancel, A016163.P12998412689808089312.a, A016163.P10799309889817842014.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016163

/-! ## A016163.P3601239028244188871

`lcm(5, a(n-1))+9^n` with `a(0)=1`
-/

namespace A016163.P3601239028244188871
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 5 (a (n - 1)) + 9 ^ n

end

end A016163.P3601239028244188871

namespace A016163

/-- `lcm(5, a(n-1))+9^n` -/
def P3601239028244188871.Spec : Prop :=
  ∀ n, (P3601239028244188871.a n : ℤ) = A016163 n

end A016163

/-! ## A016163.P9292128957001323838

`∑{#}[n, 5^#*9^(n-#)]`
-/

namespace A016163.P9292128957001323838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (5 ^ k : ℚ) * (9 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016163.P9292128957001323838

namespace A016163

/-- `∑{#}[n, 5^#*9^(n-#)]` -/
def P9292128957001323838.Spec : Prop :=
  ∀ n, P9292128957001323838.a n = (A016163 n : ℚ)

end A016163

/-! ## A016163.P6023991333053243458

`A001019(n)+lcm(5, a(n-1))` with `a(0)=1`
-/

namespace A016163.P6023991333053243458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A001019 n + (Int.lcm 5 (a (n - 1)) : ℤ)

end

end A016163.P6023991333053243458

namespace A016163

/-- `A001019(n)+lcm(5, a(n-1))` -/
def P6023991333053243458.Spec : Prop :=
  ∀ n, P6023991333053243458.a n = A016163 n

end A016163

/-! ## A016163.P2708461660687631171

`A211866(n+1)-A104891(n)`
-/

namespace A016163.P2708461660687631171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211866 (n + 1) - A104891 n

end

end A016163.P2708461660687631171

namespace A016163

/-- `A211866(n+1)-A104891(n)` -/
def P2708461660687631171.Spec : Prop :=
  ∀ n, P2708461660687631171.a n = A016163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2708461660687631171.correct : P2708461660687631171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016163] [A016163.P2708461660687631171.a, A016163.P10799309889817842014.a] [A104891, A104891.P2863939410417364905.a, A211866, A211866.P6026757489020905335.a]

end A016163

/-! ## A016163.P7066494941393212326

`A003462(n+1)²-A007798(n+1)`
-/

namespace A016163.P7066494941393212326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 (n + 1) ^ 2 - A007798 (n + 1)

end

end A016163.P7066494941393212326

namespace A016163

/-- `A003462(n+1)²-A007798(n+1)` -/
def P7066494941393212326.Spec : Prop :=
  ∀ n, P7066494941393212326.a n = A016163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7066494941393212326.correct : P7066494941393212326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016163] [A016163.P7066494941393212326.a, A016163.P10799309889817842014.a] [A003462, A003462.P13985754852886705544.a, A007798, A007798.P3646928430632063612.a]

end A016163

/-! ## A016163.P12791126273065155982

`2*A002452(n+1)-A003463(n+1)`
-/

namespace A016163.P12791126273065155982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002452 (n + 1) - A003463 (n + 1)

end

end A016163.P12791126273065155982

namespace A016163

/-- `2*A002452(n+1)-A003463(n+1)` -/
def P12791126273065155982.Spec : Prop :=
  ∀ n, P12791126273065155982.a n = A016163 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12791126273065155982.correct : P12791126273065155982.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016163] [A016163.P12791126273065155982.a, A016163.P10799309889817842014.a] [A002452, A002452.P5938841596421156250.a, A003463, A003463.P9179413395597355560.a]

end A016163

/-! ## A016163.P14249371904931356503

`A191681(n+1)/2-A003463(n+1)`
-/

namespace A016163.P14249371904931356503
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A191681 (n + 1) : ℚ) / 2 - (A003463 (n + 1) : ℚ)

end

end A016163.P14249371904931356503

namespace A016163

/-- `A191681(n+1)/2-A003463(n+1)` -/
def P14249371904931356503.Spec : Prop :=
  ∀ n, P14249371904931356503.a n = (A016163 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14249371904931356503.correct : P14249371904931356503.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016163] [A016163.P14249371904931356503.a, A016163.P10799309889817842014.a] [A003463, A003463.P9179413395597355560.a, A191681, A191681.P8699073646742784318.a]

end A016163

/-!
# A016164: Expansion of 1/((1-5*x)*(1-10*x)).

The programs for A016164, the canonical program `A016164.P6708028263228457112` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016164 has offset 0).

The definition of A016164 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+50x^2))` (program `A016164.P6708028263228457112`, by `A016164.P6708028263228457112.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016164.P6708028263228457112

`ogf(1/(1-15x+50x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016164

/-- `ogf(1/(1-15x+50x^2))` -/
def P6708028263228457112.Spec : Prop :=
  ∀ n, P6708028263228457112.a n = A016164 n

theorem P6708028263228457112.correct : P6708028263228457112.Spec := by
  intro n
  simp only [A016164]

end A016164

/-! ## A016164.P6397874879676796381

`5^n*(2^(n+1)-1)`
-/

namespace A016164.P6397874879676796381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℤ) * ((2 ^ (n + 1) : ℤ) - 1)

end

end A016164.P6397874879676796381

namespace A016164

/-- `5^n*(2^(n+1)-1)` -/
def P6397874879676796381.Spec : Prop :=
  ∀ n, P6397874879676796381.a n = A016164 n

/-- Found by the tactic `generating_function`. -/
theorem P6397874879676796381.correct : P6397874879676796381.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016164, Nat.add_sub_cancel, A016164.P6397874879676796381.a, A016164.P6708028263228457112.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016164

/-! ## A016164.P17715080747630998587

`∑{#}[n, 2^#*5^n]`
-/

namespace A016164.P17715080747630998587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * 5 ^ n

end

end A016164.P17715080747630998587

namespace A016164

/-- `∑{#}[n, 2^#*5^n]` -/
def P17715080747630998587.Spec : Prop :=
  ∀ n, (P17715080747630998587.a n : ℤ) = A016164 n

end A016164

/-! ## A016164.P3870047747474029566

`5^or(n, n)*∑[2^n]`
-/

namespace A016164.P3870047747474029566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ Nat.lor n n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016164.P3870047747474029566

namespace A016164

/-- `5^or(n, n)*∑[2^n]` -/
def P3870047747474029566.Spec : Prop :=
  ∀ n, (P3870047747474029566.a n : ℤ) = A016164 n

end A016164

/-! ## A016164.P1100424214261741311

`abs(Δ[15*a(n-1)-50*a(n-2)+1])` with `a(0)=2, a(1)=1, a(2)=16`
-/

namespace A016164.P1100424214261741311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 16] fun n f1 =>
  15 * f1 (n - 1) - 50 * f1 (n - 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A016164.P1100424214261741311

namespace A016164

/-- `abs(Δ[15*a(n-1)-50*a(n-2)+1])` -/
def P1100424214261741311.Spec : Prop :=
  ∀ n, P1100424214261741311.a n = A016164 n

end A016164

/-! ## A016164.P3072847674092127421

`A248340(n+1)/5`
-/

namespace A016164.P3072847674092127421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248340 (n + 1) : ℚ) / 5

end

end A016164.P3072847674092127421

namespace A016164

/-- `A248340(n+1)/5` -/
def P3072847674092127421.Spec : Prop :=
  ∀ n, P3072847674092127421.a n = (A016164 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3072847674092127421.correct : P3072847674092127421.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016164, Nat.add_sub_cancel, A016164.P3072847674092127421.a, A016164.P6708028263228457112.a, A248340, A248340.P11399289618025566446.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -15, 50] [1] [1, -15, 50] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016164

/-! ## A016164.P6113040809935038276

`record[A156703(n+1)/5]`
-/

namespace A016164.P6113040809935038276
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156703 (n + 1) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016164.P6113040809935038276

namespace A016164

/-- `record[A156703(n+1)/5]` -/
def P6113040809935038276.Spec : Prop :=
  ∀ n, P6113040809935038276.a n = (A016164 n : ℚ)

end A016164

/-! ## A016164.P17629076278849153757

`Δ[A002276(n)]-5^n`
-/

namespace A016164.P17629076278849153757
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002276 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (5 ^ n : ℤ)

end

end A016164.P17629076278849153757

namespace A016164

/-- `Δ[A002276(n)]-5^n` -/
def P17629076278849153757.Spec : Prop :=
  ∀ n, P17629076278849153757.a n = A016164 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17629076278849153757.correct : P17629076278849153757.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016164, Nat.add_sub_cancel, A016164.P17629076278849153757.f1, A016164.P17629076278849153757.a, A016164.P6708028263228457112.a, A002276, A002276.P5858072646950609456.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -15, 50] [1, -11, 10] [1, -26, 225, -700, 500] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016164

/-! ## A016164.P6499890124337504242

`2*10^n-A000351(n)`
-/

namespace A016164.P6499890124337504242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * 10 ^ n : ℤ) - A000351 n

end

end A016164.P6499890124337504242

namespace A016164

/-- `2*10^n-A000351(n)` -/
def P6499890124337504242.Spec : Prop :=
  ∀ n, P6499890124337504242.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6499890124337504242.correct : P6499890124337504242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P6499890124337504242.a, A016164.P6708028263228457112.a] [A000351, A000351.P3157381177678935815.a]

end A016164

/-! ## A016164.P12513495242305049109

`A093141(n+1)/2-5^n`
-/

namespace A016164.P12513495242305049109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093141 (n + 1) : ℚ) / 2 - (5 ^ n : ℚ)

end

end A016164.P12513495242305049109

namespace A016164

/-- `A093141(n+1)/2-5^n` -/
def P12513495242305049109.Spec : Prop :=
  ∀ n, P12513495242305049109.a n = (A016164 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12513495242305049109.correct : P12513495242305049109.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016164, Nat.add_sub_cancel, A016164.P12513495242305049109.a, A016164.P6708028263228457112.a, A093141, A093141.P9613569312941629559.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -15, 50] [1] [1, -15, 50] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -6] [1, -10] [1, -5] [1, -15, 50] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016164

/-! ## A016164.P8376232069656760673

`A011557(n)+10^n-5^n`
-/

namespace A016164.P8376232069656760673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n + ((10 ^ n : ℤ) - (5 ^ n : ℤ))

end

end A016164.P8376232069656760673

namespace A016164

/-- `A011557(n)+10^n-5^n` -/
def P8376232069656760673.Spec : Prop :=
  ∀ n, P8376232069656760673.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8376232069656760673.correct : P8376232069656760673.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P8376232069656760673.a, A016164.P6708028263228457112.a] [A011557, A011557.P11220211478167790856.a]

end A016164

/-! ## A016164.P1852395201619118758

`A248340(n)+A011557(n)`
-/

namespace A016164.P1852395201619118758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248340 n + A011557 n

end

end A016164.P1852395201619118758

namespace A016164

/-- `A248340(n)+A011557(n)` -/
def P1852395201619118758.Spec : Prop :=
  ∀ n, P1852395201619118758.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1852395201619118758.correct : P1852395201619118758.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P1852395201619118758.a, A016164.P6708028263228457112.a] [A011557, A011557.P11220211478167790856.a, A248340, A248340.P11399289618025566446.a]

end A016164

/-! ## A016164.P3920683529957783815

`A062397(n)+A248340(n)-1`
-/

namespace A016164.P3920683529957783815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062397 n + (A248340 n - 1)

end

end A016164.P3920683529957783815

namespace A016164

/-- `A062397(n)+A248340(n)-1` -/
def P3920683529957783815.Spec : Prop :=
  ∀ n, P3920683529957783815.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3920683529957783815.correct : P3920683529957783815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P3920683529957783815.a, A016164.P6708028263228457112.a] [A062397, A062397.P11904164326522871108.a, A248340, A248340.P11399289618025566446.a]

end A016164

/-! ## A016164.P15700405518934086669

`Δ[2*A002275(n)-A003463(n)]`
-/

namespace A016164.P15700405518934086669
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002275 n - A003463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016164.P15700405518934086669

namespace A016164

/-- `Δ[2*A002275(n)-A003463(n)]` -/
def P15700405518934086669.Spec : Prop :=
  ∀ n, P15700405518934086669.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15700405518934086669.correct : P15700405518934086669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P15700405518934086669.f1, A016164.P15700405518934086669.a, A016164.P6708028263228457112.a] [A002275, A002275.P11331712682657475845.a, A003463, A003463.P9179413395597355560.a]

end A016164

/-! ## A016164.P12064562909210098509

`2*A004663(2*n)-A026383(2*n)`
-/

namespace A016164.P12064562909210098509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004663 (2 * n) - A026383 (2 * n)

end

end A016164.P12064562909210098509

namespace A016164

/-- `2*A004663(2*n)-A026383(2*n)` -/
def P12064562909210098509.Spec : Prop :=
  ∀ n, P12064562909210098509.a n = A016164 n

end A016164

/-! ## A016164.P11320307550321461215

`A000225(n+1)+A000225(n+1)*A024049(n)`
-/

namespace A016164.P11320307550321461215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + A000225 (n + 1) * A024049 n

end

end A016164.P11320307550321461215

namespace A016164

/-- `A000225(n+1)+A000225(n+1)*A024049(n)` -/
def P11320307550321461215.Spec : Prop :=
  ∀ n, P11320307550321461215.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11320307550321461215.correct : P11320307550321461215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P11320307550321461215.a, A016164.P6708028263228457112.a] [A000225, A000225.P6535533121115206393.a, A024049, A024049.P18010332611898517157.a]

end A016164

/-! ## A016164.P13606556345951958941

`A000225(n+1)*A034474(n)-A000225(n+1)`
-/

namespace A016164.P13606556345951958941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) * A034474 n - A000225 (n + 1)

end

end A016164.P13606556345951958941

namespace A016164

/-- `A000225(n+1)*A034474(n)-A000225(n+1)` -/
def P13606556345951958941.Spec : Prop :=
  ∀ n, P13606556345951958941.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13606556345951958941.correct : P13606556345951958941.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P13606556345951958941.a, A016164.P6708028263228457112.a] [A000225, A000225.P6535533121115206393.a, A034474, A034474.P1568972853745923564.a]

end A016164

/-! ## A016164.P9476753330057790826

`A093136(n+1)-A093136(n+1)/A000079(n+1)`
-/

namespace A016164.P9476753330057790826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A093136 (n + 1) : ℚ) - (A093136 (n + 1) : ℚ) / (A000079 (n + 1) : ℚ)

end

end A016164.P9476753330057790826

namespace A016164

/-- `A093136(n+1)-A093136(n+1)/A000079(n+1)` -/
def P9476753330057790826.Spec : Prop :=
  ∀ n, P9476753330057790826.a n = (A016164 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P9476753330057790826.correct : P9476753330057790826.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A016164] [A016164.P9476753330057790826.a, A016164.P6708028263228457112.a] [A000079, A000079.P10855139691139572931.a, A093136, A093136.P5013562672639239419.a]

end A016164

/-! ## A016164.P18029673030449454544

`A016116(2*n)*A026383(2*n+1)-A026383(2*n)`
-/

namespace A016164.P18029673030449454544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * n) * A026383 (2 * n + 1) - A026383 (2 * n)

end

end A016164.P18029673030449454544

namespace A016164

/-- `A016116(2*n)*A026383(2*n+1)-A026383(2*n)` -/
def P18029673030449454544.Spec : Prop :=
  ∀ n, P18029673030449454544.a n = A016164 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18029673030449454544.correct : P18029673030449454544.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016164] [A016164.P18029673030449454544.a, A016164.P6708028263228457112.a] [A016116, A016116.P661627231399665482.a, A026383, A026383.P10508355315579602220.a]

end A016164

/-!
# A016165: Expansion of 1/((1-5*x)*(1-11*x)).

The programs for A016165, the canonical program `A016165.P14071967689022528692` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016165 has offset 0).

The definition of A016165 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+55x^2))` (program `A016165.P14071967689022528692`, by `A016165.P14071967689022528692.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016165.P14071967689022528692

`ogf(1/(1-16x+55x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016165

/-- `ogf(1/(1-16x+55x^2))` -/
def P14071967689022528692.Spec : Prop :=
  ∀ n, P14071967689022528692.a n = A016165 n

theorem P14071967689022528692.correct : P14071967689022528692.Spec := by
  intro n
  simp only [A016165]

end A016165

/-! ## A016165.P13434365768860381966

`11*a(n-1)+5^n` with `a(0)=1`
-/

namespace A016165.P13434365768860381966
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + 5 ^ n

end

end A016165.P13434365768860381966

namespace A016165

/-- `11*a(n-1)+5^n` -/
def P13434365768860381966.Spec : Prop :=
  ∀ n, (P13434365768860381966.a n : ℤ) = A016165 n

/-- Found by the tactic `generating_function`. -/
theorem P13434365768860381966.correct : P13434365768860381966.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016165, Nat.add_sub_cancel, A016165.P13434365768860381966.a, A016165.P14071967689022528692.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016165

/-! ## A016165.P1114947933853120398

`(11^(n+1)-5^(n+1))/6`
-/

namespace A016165.P1114947933853120398
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (5 ^ (n + 1) : ℤ) : ℚ) / 6

end

end A016165.P1114947933853120398

namespace A016165

/-- `(11^(n+1)-5^(n+1))/6` -/
def P1114947933853120398.Spec : Prop :=
  ∀ n, P1114947933853120398.a n = (A016165 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1114947933853120398.correct : P1114947933853120398.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016165, Nat.add_sub_cancel, A016165.P1114947933853120398.a, A016165.P14071967689022528692.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016165

/-! ## A016165.P15740683202846237920

`lcm(11, a(n-1))+5^n` with `a(0)=1`
-/

namespace A016165.P15740683202846237920
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 11 (a (n - 1)) + 5 ^ n

end

end A016165.P15740683202846237920

namespace A016165

/-- `lcm(11, a(n-1))+5^n` -/
def P15740683202846237920.Spec : Prop :=
  ∀ n, (P15740683202846237920.a n : ℤ) = A016165 n

end A016165

/-! ## A016165.P2708196769378488541

`2*A015592(n+1)-A015531(n+1)`
-/

namespace A016165.P2708196769378488541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A015592 (n + 1) - A015531 (n + 1)

end

end A016165.P2708196769378488541

namespace A016165

/-- `2*A015592(n+1)-A015531(n+1)` -/
def P2708196769378488541.Spec : Prop :=
  ∀ n, P2708196769378488541.a n = A016165 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2708196769378488541.correct : P2708196769378488541.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016165] [A016165.P2708196769378488541.a, A016165.P14071967689022528692.a] [A015531, A015531.P2566892976177731208.a, A015592, A015592.P9452006266625796407.a]

end A016165

/-! ## A016165.P13201395439475528829

`Δ[∑[A139743(n)]/6]`
-/

namespace A016165.P13201395439475528829
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139743 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 6

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016165.P13201395439475528829

namespace A016165

/-- `Δ[∑[A139743(n)]/6]` -/
def P13201395439475528829.Spec : Prop :=
  ∀ n, P13201395439475528829.a n = (A016165 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13201395439475528829.correct : P13201395439475528829.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016165] [A016165.P13201395439475528829.f2, A016165.P13201395439475528829.f1, A016165.P13201395439475528829.a, A016165.P14071967689022528692.a] [A139743, A139743.P1515589058763244651.a]

end A016165

/-!
# A016166: Expansion of 1/((1-5*x)*(1-12*x)).

The programs for A016166, the canonical program `A016166.P17525688324471248549` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016166 has offset 0).

The definition of A016166 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+60x^2))` (program `A016166.P17525688324471248549`, by `A016166.P17525688324471248549.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016166.P17525688324471248549

`ogf(1/(1-17x+60x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016166

/-- `ogf(1/(1-17x+60x^2))` -/
def P17525688324471248549.Spec : Prop :=
  ∀ n, P17525688324471248549.a n = A016166 n

theorem P17525688324471248549.correct : P17525688324471248549.Spec := by
  intro n
  simp only [A016166]

end A016166

/-! ## A016166.P13015572138639565557

`12*a(n-1)+5^n` with `a(0)=1`
-/

namespace A016166.P13015572138639565557
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + 5 ^ n

end

end A016166.P13015572138639565557

namespace A016166

/-- `12*a(n-1)+5^n` -/
def P13015572138639565557.Spec : Prop :=
  ∀ n, (P13015572138639565557.a n : ℤ) = A016166 n

/-- Found by the tactic `generating_function`. -/
theorem P13015572138639565557.correct : P13015572138639565557.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016166, Nat.add_sub_cancel, A016166.P13015572138639565557.a, A016166.P17525688324471248549.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016166

/-! ## A016166.P16174524926296624981

`(12^(n+1)-5^(n+1))/7`
-/

namespace A016166.P16174524926296624981
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 1) : ℤ) - (5 ^ (n + 1) : ℤ) : ℚ) / 7

end

end A016166.P16174524926296624981

namespace A016166

/-- `(12^(n+1)-5^(n+1))/7` -/
def P16174524926296624981.Spec : Prop :=
  ∀ n, P16174524926296624981.a n = (A016166 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16174524926296624981.correct : P16174524926296624981.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016166, Nat.add_sub_cancel, A016166.P16174524926296624981.a, A016166.P17525688324471248549.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016166

/-! ## A016166.P18109166178204645989

`A024049(n)+xor(1, 12*a(n-1))` with `a(0)=1`
-/

namespace A016166.P18109166178204645989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024049 n + Int.xor 1 (12 * a (n - 1))

end

end A016166.P18109166178204645989

namespace A016166

/-- `A024049(n)+xor(1, 12*a(n-1))` -/
def P18109166178204645989.Spec : Prop :=
  ∀ n, P18109166178204645989.a n = A016166 n

end A016166

/-! ## A016166.P8422633161631390284

`Δ[A003463(n)]+6*2*a(n-1)` with `a(0)=1`
-/

namespace A016166.P8422633161631390284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003463 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n + 6 * (2 * a (n - 1))

end

end A016166.P8422633161631390284

namespace A016166

/-- `Δ[A003463(n)]+6*2*a(n-1)` -/
def P8422633161631390284.Spec : Prop :=
  ∀ n, P8422633161631390284.a n = A016166 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8422633161631390284.correct : P8422633161631390284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016166] [A016166.P8422633161631390284.f1, A016166.P8422633161631390284.a, A016166.P17525688324471248549.a] [A003463, A003463.P9179413395597355560.a]

end A016166

/-! ## A016166.P4658751231312054080

`∑[A001021(n)/A000351(n)]*A000351(n)`
-/

namespace A016166.P4658751231312054080
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001021 n : ℚ) / (A000351 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000351 n : ℚ)

end

end A016166.P4658751231312054080

namespace A016166

/-- `∑[A001021(n)/A000351(n)]*A000351(n)` -/
def P4658751231312054080.Spec : Prop :=
  ∀ n, P4658751231312054080.a n = (A016166 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4658751231312054080.correct : P4658751231312054080.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016166] [A016166.P4658751231312054080.f1, A016166.P4658751231312054080.a, A016166.P17525688324471248549.a] [A000351, A000351.P3157381177678935815.a, A001021, A001021.P13459149055597848017.a]

end A016166

/-!
# A016167: Inverse of 2158th cyclotomic polynomial.

The programs for A016167, there is no canonical definition to state claims against.
-/

/-! ## A016167.P2007745282855091118

`(A004442(n)-n)*A015088(n)`
-/

namespace A016167.P2007745282855091118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004442 n - (n : ℤ)) * A015088 n

end

end A016167.P2007745282855091118

/-! ## A016167.P12857218939833497152

`A010815(A005449(n)-A247755(n+1))`
-/

namespace A016167.P12857218939833497152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A005449 n - A247755 (n + 1)).toNat

end

end A016167.P12857218939833497152

/-! ## A016167.P2701544495252164642

`(col(A367764(n+1))-1)*a(n-1)` with `a(0)=1`
-/

namespace A016167.P2701544495252164642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((SequenceMachineLib.triCol (A367764 (n + 1)).toNat : ℤ) - 1) * a (n - 1)

end

end A016167.P2701544495252164642

/-! ## A016167.P1689655888539876238

`A010815(A090620(n)+A000326(n))`
-/

namespace A016167.P1689655888539876238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010815 (A090620 n + A000326 n).toNat

end

end A016167.P1689655888539876238

/-! ## A016167.P4049312633421083066

`A010052(A110344(n+1)+2)-a(n-1)` with `a(0)=1`
-/

namespace A016167.P4049312633421083066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010052 (A110344 (n + 1) + 2).toNat - a (n - 1)

end

end A016167.P4049312633421083066

/-!
# A016168: Inverse of 2159th cyclotomic polynomial.

The programs for A016168, there is no canonical definition to state claims against.
-/

/-! ## A016168.P12552838528454684696

`A016236(lt[A198344(n+1), A277052(n+1)])`
-/

namespace A016168.P12552838528454684696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277052 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016236 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A016168.P12552838528454684696

/-! ## A016168.P14518067036001371520

`1-∑[char[A018229(3*(n+1))-1]]`
-/

namespace A016168.P14518067036001371520
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018229 (3 * (n + 1)) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A016168.P14518067036001371520

/-! ## A016168.P9899133139873979593

`round(1/A001399(A241087(n)))`
-/

namespace A016168.P9899133139873979593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / (A001399 (A241087 n).toNat : ℚ))

end

end A016168.P9899133139873979593

/-! ## A016168.P3671339058280473546

`A049354(A045714(n+1))%2`
-/

namespace A016168.P3671339058280473546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A049354 (A045714 (n + 1)).toNat) 2

end

end A016168.P3671339058280473546

/-! ## A016168.P13435579815974068250

`A326883(A105516(n+3))%2`
-/

namespace A016168.P13435579815974068250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A326883 (A105516 (n + 3)).toNat) 2

end

end A016168.P13435579815974068250

/-! ## A016168.P2242698736387444542

`round(2/A139063(A132272(n+3)))`
-/

namespace A016168.P2242698736387444542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / (A139063 (A132272 (n + 3)).toNat : ℚ))

end

end A016168.P2242698736387444542

/-! ## A016168.P9171330961429935987

`C(A063995(n+5)!, A396058(n))`
-/

namespace A016168.P9171330961429935987
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.factorial (A063995 (n + 5)).toNat) (A396058 n).toNat

end

end A016168.P9171330961429935987

/-! ## A016168.P9761570086940872459

`C(2, A241464(A086520(2*(n+2))))`
-/

namespace A016168.P9761570086940872459
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A241464 (A086520 (2 * (n + 2))).toNat).toNat

end

end A016168.P9761570086940872459

/-! ## A016168.P5197009267869283462

`A010052(C(A003059(2*(n+2)), 6))`
-/

namespace A016168.P5197009267869283462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (Nat.choose (A003059 (2 * (n + 2))).toNat 6)

end

end A016168.P5197009267869283462

/-! ## A016168.P17496418940721610628

`A364043(A136489(n))*a(n-1)` with `a(0)=1`
-/

namespace A016168.P17496418940721610628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A364043 (A136489 n).toNat * a (n - 1)

end

end A016168.P17496418940721610628

/-! ## A016168.P4022864718319484433

`A000007(∑[A111859(2*(n+1))²])`
-/

namespace A016168.P4022864718319484433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111859 (2 * (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016168.P4022864718319484433

/-! ## A016168.P2687777734255189564

`A010060(∑[A010052(2*(1+n))]!)`
-/

namespace A016168.P2687777734255189564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (2 * (1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Nat.factorial (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A016168.P2687777734255189564

/-! ## A016168.P12994971814562440868

`C(n, comp[A342779(A342493(n+4))-1])`
-/

namespace A016168.P12994971814562440868
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342779 (A342493 (n + 4)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016168.P12994971814562440868

/-! ## A016168.P16023483709166257376

`C(A302690(2^val(n+1, 2)), A308977(n))`
-/

namespace A016168.P16023483709166257376
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A302690 (2 ^ SequenceMachineLib.valuation (n + 1) 2)).toNat (A308977 n).toNat

end

end A016168.P16023483709166257376

/-! ## A016168.P10109334956692095048

`floor(A136804(n+2)/A392650(2*n+3))`
-/

namespace A016168.P10109334956692095048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A136804 (n + 2) : ℚ) / (A392650 (2 * n + 3) : ℚ)⌋

end

end A016168.P10109334956692095048

/-! ## A016168.P15478913577721105647

`A010054(∑[A079957((n+1)/∏{p}[n+1, #])])`
-/

namespace A016168.P15478913577721105647
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079957 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016168.P15478913577721105647

/-! ## A016168.P6350694665476822775

`(2-A084630(A035668(n+4)))*a(n-1)` with `a(0)=1`
-/

namespace A016168.P6350694665476822775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 - A084630 (A035668 (n + 4)).toNat) * a (n - 1)

end

end A016168.P6350694665476822775

/-! ## A016168.P15698244582431569716

`C(A174965(A018805(n+1)), A091194(n+1))`
-/

namespace A016168.P15698244582431569716
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A174965 (A018805 (n + 1)).toNat).toNat (A091194 (n + 1)).toNat

end

end A016168.P15698244582431569716

/-! ## A016168.P13271080810962771249

`C(A089009(n+1), A089009(A242031(n+1)))`
-/

namespace A016168.P13271080810962771249
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A089009 (n + 1)).toNat (A089009 (A242031 (n + 1)).toNat).toNat

end

end A016168.P13271080810962771249

/-! ## A016168.P13129127115893106556

`C(A007953(A046074(2*n+3)), A046074(2*n+3))`
-/

namespace A016168.P13129127115893106556
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A007953 (A046074 (2 * n + 3)).toNat).toNat (A046074 (2 * n + 3)).toNat

end

end A016168.P13129127115893106556

/-!
# A016169: a(n) = 7^n - 6^n.

The programs for A016169, the canonical program `A016169.P17767092086917867481` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016169 has offset 0).

The definition of A016169 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n-6^n` (program `A016169.P17767092086917867481`, by `A016169.P17767092086917867481.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016169.P17767092086917867481

`7^n-6^n`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016169

/-- `7^n-6^n` -/
def P17767092086917867481.Spec : Prop :=
  ∀ n, P17767092086917867481.a n = A016169 n

theorem P17767092086917867481.correct : P17767092086917867481.Spec := by
  intro n
  simp only [A016169]

end A016169

/-! ## A016169.P12867107041559238125

`ogf(x/(1-13x+42x^2))`
-/

namespace A016169.P12867107041559238125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -13, 42] n

end

end A016169.P12867107041559238125

namespace A016169

/-- `ogf(x/(1-13x+42x^2))` -/
def P12867107041559238125.Spec : Prop :=
  ∀ n, P12867107041559238125.a n = A016169 n

/-- Found by the tactic `generating_function`. -/
theorem P12867107041559238125.correct : P12867107041559238125.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016169, Nat.add_sub_cancel, A016169.P12867107041559238125.a, A016169.P17767092086917867481.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016169

/-! ## A016169.P5249808704802117082

`13*a(n-1)-42*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A016169.P5249808704802117082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  13 * a (n - 1) - 42 * a (n - 2)

end

end A016169.P5249808704802117082

namespace A016169

/-- `13*a(n-1)-42*a(n-2)` -/
def P5249808704802117082.Spec : Prop :=
  ∀ n, P5249808704802117082.a n = A016169 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5249808704802117082.correct : P5249808704802117082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016169, Nat.add_sub_cancel, A016169.P5249808704802117082.a, A016169.P17767092086917867481.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016169, Nat.add_sub_cancel, A016169.P5249808704802117082.a, A016169.P17767092086917867481.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016169

/-! ## A016169.P16533705541784816156

`abs(1-A155650(n))`
-/

namespace A016169.P16533705541784816156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A155650 n|

end

end A016169.P16533705541784816156

namespace A016169

/-- `abs(1-A155650(n))` -/
def P16533705541784816156.Spec : Prop :=
  ∀ n, P16533705541784816156.a n = A016169 n

end A016169

/-! ## A016169.P14244664197015437344

`∑{#}[n, C(n, #)*A005062(#)]`
-/

namespace A016169.P14244664197015437344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A005062 k

end

end A016169.P14244664197015437344

namespace A016169

/-- `∑{#}[n, C(n, #)*A005062(#)]` -/
def P14244664197015437344.Spec : Prop :=
  ∀ n, P14244664197015437344.a n = A016169 n

end A016169

/-! ## A016169.P11563263901142827558

`abs(A000400(n)-A000420(n))`
-/

namespace A016169.P11563263901142827558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000400 n - A000420 n|

end

end A016169.P11563263901142827558

namespace A016169

/-- `abs(A000400(n)-A000420(n))` -/
def P11563263901142827558.Spec : Prop :=
  ∀ n, P11563263901142827558.a n = A016169 n

end A016169

/-! ## A016169.P963276527975079181

`abs(A024062(n)-A024075(n))`
-/

namespace A016169.P963276527975079181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024062 n - A024075 n|

end

end A016169.P963276527975079181

namespace A016169

/-- `abs(A024062(n)-A024075(n))` -/
def P963276527975079181.Spec : Prop :=
  ∀ n, P963276527975079181.a n = A016169 n

end A016169

/-! ## A016169.P18311404646628419342

`abs(A024063(n)-A024076(n))`
-/

namespace A016169.P18311404646628419342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024063 n - A024076 n|

end

end A016169.P18311404646628419342

namespace A016169

/-- `abs(A024063(n)-A024076(n))` -/
def P18311404646628419342.Spec : Prop :=
  ∀ n, P18311404646628419342.a n = A016169 n

end A016169

/-! ## A016169.P18359169847418139343

`abs(A001579(n)-A074552(n))`
-/

namespace A016169.P18359169847418139343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001579 n - A074552 n|

end

end A016169.P18359169847418139343

namespace A016169

/-- `abs(A001579(n)-A074552(n))` -/
def P18359169847418139343.Spec : Prop :=
  ∀ n, P18359169847418139343.a n = A016169 n

end A016169

/-! ## A016169.P7356056061408487930

`abs(A074533(n)-A074534(n))`
-/

namespace A016169.P7356056061408487930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074533 n - A074534 n|

end

end A016169.P7356056061408487930

namespace A016169

/-- `abs(A074533(n)-A074534(n))` -/
def P7356056061408487930.Spec : Prop :=
  ∀ n, P7356056061408487930.a n = A016169 n

end A016169

/-! ## A016169.P12581493837612994698

`abs(A155633(n)-A155634(n))`
-/

namespace A016169.P12581493837612994698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155633 n - A155634 n|

end

end A016169.P12581493837612994698

namespace A016169

/-- `abs(A155633(n)-A155634(n))` -/
def P12581493837612994698.Spec : Prop :=
  ∀ n, P12581493837612994698.a n = A016169 n

end A016169

/-! ## A016169.P10775505805997399226

`abs(A155639(n)-A155640(n))`
-/

namespace A016169.P10775505805997399226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155639 n - A155640 n|

end

end A016169.P10775505805997399226

namespace A016169

/-- `abs(A155639(n)-A155640(n))` -/
def P10775505805997399226.Spec : Prop :=
  ∀ n, P10775505805997399226.a n = A016169 n

end A016169

/-! ## A016169.P6381022016389577007

`∑[A055272(n)-A052934(n)]`
-/

namespace A016169.P6381022016389577007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055272 n - A052934 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016169.P6381022016389577007

namespace A016169

/-- `∑[A055272(n)-A052934(n)]` -/
def P6381022016389577007.Spec : Prop :=
  ∀ n, P6381022016389577007.a n = A016169 n

end A016169

/-! ## A016169.P15511750437718207176

`Δ[A023000(n)-A003464(n)]`
-/

namespace A016169.P15511750437718207176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 n - A003464 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016169.P15511750437718207176

namespace A016169

/-- `Δ[A023000(n)-A003464(n)]` -/
def P15511750437718207176.Spec : Prop :=
  ∀ n, P15511750437718207176.a n = A016169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15511750437718207176.correct : P15511750437718207176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016169] [A016169.P15511750437718207176.f1, A016169.P15511750437718207176.a, A016169.P17767092086917867481.a] [A003464, A003464.P5796604965084250752.a, A023000, A023000.P211291010459174643.a]

end A016169

/-! ## A016169.P5549989298798640153

`Δ[A047852(n)-A047851(n)]`
-/

namespace A016169.P5549989298798640153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047852 n - A047851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016169.P5549989298798640153

namespace A016169

/-- `Δ[A047852(n)-A047851(n)]` -/
def P5549989298798640153.Spec : Prop :=
  ∀ n, P5549989298798640153.a n = A016169 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5549989298798640153.correct : P5549989298798640153.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016169] [A016169.P5549989298798640153.f1, A016169.P5549989298798640153.a, A016169.P17767092086917867481.a] [A047851, A047851.P1255527301914215621.a, A047852, A047852.P11940963155217222415.a]

end A016169

/-! ## A016169.P12222440417429100004

`∑[A257287(n)]%A257287(n)`
-/

namespace A016169.P12222440417429100004
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257287 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A257287 n)

end

end A016169.P12222440417429100004

namespace A016169

/-- `∑[A257287(n)]%A257287(n)` -/
def P12222440417429100004.Spec : Prop :=
  ∀ n, P12222440417429100004.a n = A016169 n

end A016169

/-! ## A016169.P7054726401348031804

`A109808(n+1)%A074619(n)`
-/

namespace A016169.P7054726401348031804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A109808 (n + 1)) (A074619 n)

end

end A016169.P7054726401348031804

namespace A016169

/-- `A109808(n+1)%A074619(n)` -/
def P7054726401348031804.Spec : Prop :=
  ∀ n, P7054726401348031804.a n = A016169 n

end A016169

/-! ## A016169.P8904100586377620133

`Δ[A125725(n+1)/2-A003464(n)]`
-/

namespace A016169.P8904100586377620133
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125725 (n + 1) : ℚ) / 2 - (A003464 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016169.P8904100586377620133

namespace A016169

/-- `Δ[A125725(n+1)/2-A003464(n)]` -/
def P8904100586377620133.Spec : Prop :=
  ∀ n, P8904100586377620133.a n = (A016169 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8904100586377620133.correct : P8904100586377620133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016169] [A016169.P8904100586377620133.f1, A016169.P8904100586377620133.a, A016169.P17767092086917867481.a] [A003464, A003464.P5796604965084250752.a, A125725, A125725.P5826183713211194758.a]

end A016169

/-! ## A016169.P18021949715117598702

`Δ[A125725(n+1)/2-A047851(n)]`
-/

namespace A016169.P18021949715117598702
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125725 (n + 1) : ℚ) / 2 - (A047851 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016169.P18021949715117598702

namespace A016169

/-- `Δ[A125725(n+1)/2-A047851(n)]` -/
def P18021949715117598702.Spec : Prop :=
  ∀ n, P18021949715117598702.a n = (A016169 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18021949715117598702.correct : P18021949715117598702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016169] [A016169.P18021949715117598702.f1, A016169.P18021949715117598702.a, A016169.P17767092086917867481.a] [A047851, A047851.P1255527301914215621.a, A125725, A125725.P5826183713211194758.a]

end A016169

/-! ## A016169.P1967654881082657629

`A155655(n)%A155646(n)`
-/

namespace A016169.P1967654881082657629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A155655 n) (A155646 n)

end

end A016169.P1967654881082657629

namespace A016169

/-- `A155655(n)%A155646(n)` -/
def P1967654881082657629.Spec : Prop :=
  ∀ n, P1967654881082657629.a n = A016169 n

end A016169

/-!
# A016170: Expansion of 1/((1-6*x)*(1-8*x)).

The programs for A016170, the canonical program `A016170.P11222780645990716100` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016170 has offset 0).

The definition of A016170 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-14x+48x^2))` (program `A016170.P11222780645990716100`, by `A016170.P11222780645990716100.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016170.P11222780645990716100

`ogf(1/(1-14x+48x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016170

/-- `ogf(1/(1-14x+48x^2))` -/
def P11222780645990716100.Spec : Prop :=
  ∀ n, P11222780645990716100.a n = A016170 n

theorem P11222780645990716100.correct : P11222780645990716100.Spec := by
  intro n
  simp only [A016170]

end A016170

/-! ## A016170.P3443833864965805153

`4*8^n-3*6^n`
-/

namespace A016170.P3443833864965805153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * 8 ^ n : ℤ) - (3 * 6 ^ n : ℤ)

end

end A016170.P3443833864965805153

namespace A016170

/-- `4*8^n-3*6^n` -/
def P3443833864965805153.Spec : Prop :=
  ∀ n, P3443833864965805153.a n = A016170 n

/-- Found by the tactic `generating_function`. -/
theorem P3443833864965805153.correct : P3443833864965805153.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016170, Nat.add_sub_cancel, A016170.P3443833864965805153.a, A016170.P11222780645990716100.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016170

/-! ## A016170.P3872348677921209653

`A081201(n+1)`
-/

namespace A016170.P3872348677921209653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081201 (n + 1)

end

end A016170.P3872348677921209653

namespace A016170

/-- `A081201(n+1)` -/
def P3872348677921209653.Spec : Prop :=
  ∀ n, P3872348677921209653.a n = A016170 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3872348677921209653.correct : P3872348677921209653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016170, Nat.add_sub_cancel, A016170.P3872348677921209653.a, A016170.P11222780645990716100.a, A081201, A081201.P12638881587723355303.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -14, 48] [1] [1, -14, 48] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016170

/-! ## A016170.P13747316091433451970

`∑[abs(Δ[A081201(n)])]`
-/

namespace A016170.P13747316091433451970
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081201 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016170.P13747316091433451970

namespace A016170

/-- `∑[abs(Δ[A081201(n)])]` -/
def P13747316091433451970.Spec : Prop :=
  ∀ n, P13747316091433451970.a n = A016170 n

end A016170

/-! ## A016170.P2507756260787106348

`record[A081201(abs(1-n))]`
-/

namespace A016170.P2507756260787106348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081201 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016170.P2507756260787106348

namespace A016170

/-- `record[A081201(abs(1-n))]` -/
def P2507756260787106348.Spec : Prop :=
  ∀ n, P2507756260787106348.a n = A016170 n

end A016170

/-! ## A016170.P8312820600884784079

`2^n*∑[A255463(n)]`
-/

namespace A016170.P8312820600884784079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016170.P8312820600884784079

namespace A016170

/-- `2^n*∑[A255463(n)]` -/
def P8312820600884784079.Spec : Prop :=
  ∀ n, P8312820600884784079.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8312820600884784079.correct : P8312820600884784079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P8312820600884784079.f1, A016170.P8312820600884784079.a, A016170.P11222780645990716100.a] [A255463, A255463.P6563478060669698748.a]

end A016170

/-! ## A016170.P3873436252257183130

`2^n*A005061(n+1)`
-/

namespace A016170.P3873436252257183130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A005061 (n + 1)

end

end A016170.P3873436252257183130

namespace A016170

/-- `2^n*A005061(n+1)` -/
def P3873436252257183130.Spec : Prop :=
  ∀ n, P3873436252257183130.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3873436252257183130.correct : P3873436252257183130.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P3873436252257183130.a, A016170.P11222780645990716100.a] [A005061, A005061.P16496871994776631977.a]

end A016170

/-! ## A016170.P12889155737998147775

`(A155609(n+1)-1)*2^n`
-/

namespace A016170.P12889155737998147775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155609 (n + 1) - 1) * (2 ^ n : ℤ)

end

end A016170.P12889155737998147775

namespace A016170

/-- `(A155609(n+1)-1)*2^n` -/
def P12889155737998147775.Spec : Prop :=
  ∀ n, P12889155737998147775.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12889155737998147775.correct : P12889155737998147775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P12889155737998147775.a, A016170.P11222780645990716100.a] [A155609, A155609.P4227555059231911855.a]

end A016170

/-! ## A016170.P1858459780462379251

`2^(n-2)*A145544(n+1)`
-/

namespace A016170.P1858459780462379251
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A145544 (n + 1) : ℚ)

end

end A016170.P1858459780462379251

namespace A016170

/-- `2^(n-2)*A145544(n+1)` -/
def P1858459780462379251.Spec : Prop :=
  ∀ n, P1858459780462379251.a n = (A016170 n : ℚ)

end A016170

/-! ## A016170.P14638488936624870424

`∑{#}[n+1, C(n+1, #)*A081200(#)]`
-/

namespace A016170.P14638488936624870424
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose (n + 1) k : ℤ) * A081200 k

end

end A016170.P14638488936624870424

namespace A016170

/-- `∑{#}[n+1, C(n+1, #)*A081200(#)]` -/
def P14638488936624870424.Spec : Prop :=
  ∀ n, P14638488936624870424.a n = A016170 n

end A016170

/-! ## A016170.P9070114329764887806

`∑[A255463(n)]*A000079(n)`
-/

namespace A016170.P9070114329764887806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016170.P9070114329764887806

namespace A016170

/-- `∑[A255463(n)]*A000079(n)` -/
def P9070114329764887806.Spec : Prop :=
  ∀ n, P9070114329764887806.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9070114329764887806.correct : P9070114329764887806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P9070114329764887806.f1, A016170.P9070114329764887806.a, A016170.P11222780645990716100.a] [A000079, A000079.P10855139691139572931.a, A255463, A255463.P6563478060669698748.a]

end A016170

/-! ## A016170.P8924997977867236035

`Δ[A162725(n+1)]*A000079(n)`
-/

namespace A016170.P8924997977867236035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162725 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000079 n

end

end A016170.P8924997977867236035

namespace A016170

/-- `Δ[A162725(n+1)]*A000079(n)` -/
def P8924997977867236035.Spec : Prop :=
  ∀ n, P8924997977867236035.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8924997977867236035.correct : P8924997977867236035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P8924997977867236035.f1, A016170.P8924997977867236035.a, A016170.P11222780645990716100.a] [A000079, A000079.P10855139691139572931.a, A162725, A162725.P6524980034118663415.a]

end A016170

/-! ## A016170.P10535965779482109237

`∑[A255463(n)/3]*A007283(n)`
-/

namespace A016170.P10535965779482109237
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A255463 n : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A007283 n : ℚ)

end

end A016170.P10535965779482109237

namespace A016170

/-- `∑[A255463(n)/3]*A007283(n)` -/
def P10535965779482109237.Spec : Prop :=
  ∀ n, P10535965779482109237.a n = (A016170 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10535965779482109237.correct : P10535965779482109237.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P10535965779482109237.f1, A016170.P10535965779482109237.a, A016170.P11222780645990716100.a] [A007283, A007283.P7218590649391847614.a, A255463, A255463.P6563478060669698748.a]

end A016170

/-! ## A016170.P9677754634824621946

`A005061(n+1)*A011782(n+1)`
-/

namespace A016170.P9677754634824621946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A011782 (n + 1)

end

end A016170.P9677754634824621946

namespace A016170

/-- `A005061(n+1)*A011782(n+1)` -/
def P9677754634824621946.Spec : Prop :=
  ∀ n, P9677754634824621946.a n = A016170 n

end A016170

/-! ## A016170.P12045332203371324289

`A005061(n+1)*A152166(2*n)`
-/

namespace A016170.P12045332203371324289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A152166 (2 * n)

end

end A016170.P12045332203371324289

namespace A016170

/-- `A005061(n+1)*A152166(2*n)` -/
def P12045332203371324289.Spec : Prop :=
  ∀ n, P12045332203371324289.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12045332203371324289.correct : P12045332203371324289.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P12045332203371324289.a, A016170.P11222780645990716100.a] [A005061, A005061.P16496871994776631977.a, A152166, A152166.P11103362206813854241.a]

end A016170

/-! ## A016170.P1767905768540404603

`A005061(n+1)/2*A155559(n+1)`
-/

namespace A016170.P1767905768540404603
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005061 (n + 1) : ℚ) / 2 * (A155559 (n + 1) : ℚ)

end

end A016170.P1767905768540404603

namespace A016170

/-- `A005061(n+1)/2*A155559(n+1)` -/
def P1767905768540404603.Spec : Prop :=
  ∀ n, P1767905768540404603.a n = (A016170 n : ℚ)

end A016170

/-! ## A016170.P16441175153968320240

`A005061(n+1)/2*A171449(n+1)`
-/

namespace A016170.P16441175153968320240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005061 (n + 1) : ℚ) / 2 * (A171449 (n + 1) : ℚ)

end

end A016170.P16441175153968320240

namespace A016170

/-- `A005061(n+1)/2*A171449(n+1)` -/
def P16441175153968320240.Spec : Prop :=
  ∀ n, P16441175153968320240.a n = (A016170 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16441175153968320240.correct : P16441175153968320240.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P16441175153968320240.a, A016170.P11222780645990716100.a] [A005061, A005061.P16496871994776631977.a, A171449, A171449.P7216295599149660589.a]

end A016170

/-! ## A016170.P4201047862751240258

`A005061(n+1)/2*A171559(n+1)`
-/

namespace A016170.P4201047862751240258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005061 (n + 1) : ℚ) / 2 * (A171559 (n + 1) : ℚ)

end

end A016170.P4201047862751240258

namespace A016170

/-- `A005061(n+1)/2*A171559(n+1)` -/
def P4201047862751240258.Spec : Prop :=
  ∀ n, P4201047862751240258.a n = (A016170 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4201047862751240258.correct : P4201047862751240258.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P4201047862751240258.a, A016170.P11222780645990716100.a] [A005061, A005061.P16496871994776631977.a, A171559, A171559.P874109426277526269.a]

end A016170

/-! ## A016170.P6211418810828110432

`(A000302(n+1)-A000244(n+1))*A000079(n)`
-/

namespace A016170.P6211418810828110432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000302 (n + 1) - A000244 (n + 1)) * A000079 n

end

end A016170.P6211418810828110432

namespace A016170

/-- `(A000302(n+1)-A000244(n+1))*A000079(n)` -/
def P6211418810828110432.Spec : Prop :=
  ∀ n, P6211418810828110432.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6211418810828110432.correct : P6211418810828110432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P6211418810828110432.a, A016170.P11222780645990716100.a] [A000079, A000079.P10855139691139572931.a, A000244, A000244.P17162167222172810417.a, A000302, A000302.P5166485833484575275.a]

end A016170

/-! ## A016170.P16109917331726173254

`(A001576(n+1)-A001550(n+1))*A000079(n)`
-/

namespace A016170.P16109917331726173254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001576 (n + 1) - A001550 (n + 1)) * A000079 n

end

end A016170.P16109917331726173254

namespace A016170

/-- `(A001576(n+1)-A001550(n+1))*A000079(n)` -/
def P16109917331726173254.Spec : Prop :=
  ∀ n, P16109917331726173254.a n = A016170 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16109917331726173254.correct : P16109917331726173254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016170] [A016170.P16109917331726173254.a, A016170.P11222780645990716100.a] [A000079, A000079.P10855139691139572931.a, A001550, A001550.P5500954164040164324.a, A001576, A001576.P9239399266946801083.a]

end A016170

/-!
# A016171: Inverse of 2162nd cyclotomic polynomial.

The programs for A016171, there is no canonical definition to state claims against.
-/

/-! ## A016171.P9916866477817859899

`A015090(n)*A033999(n)`
-/

namespace A016171.P9916866477817859899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015090 n * A033999 n

end

end A016171.P9916866477817859899

/-! ## A016171.P5988505331606427627

`A126010(2*n+3)-a(n-1)` with `a(0)=1`
-/

namespace A016171.P5988505331606427627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A126010 (2 * n + 3) - a (n - 1)

end

end A016171.P5988505331606427627

/-! ## A016171.P10680960609337991337

`A015435(A175427(n+1))*A015546(n)`
-/

namespace A016171.P10680960609337991337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015435 (A175427 (n + 1)).toNat * A015546 n

end

end A016171.P10680960609337991337

/-! ## A016171.P14757345537216660976

`A015435(A175427(n+1))*A016068(n)`
-/

namespace A016171.P14757345537216660976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015435 (A175427 (n + 1)).toNat * A016068 n

end

end A016171.P14757345537216660976

/-! ## A016171.P652032388568281155

`A015435(A175427(n+1))*A016126(n)`
-/

namespace A016171.P652032388568281155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015435 (A175427 (n + 1)).toNat * A016126 n

end

end A016171.P652032388568281155

/-!
# A016172: Expansion of 1/((1-6*x)*(1-9*x)).

The programs for A016172, the canonical program `A016172.P14813332640488099588` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016172 has offset 0).

The definition of A016172 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-15x+54x^2))` (program `A016172.P14813332640488099588`, by `A016172.P14813332640488099588.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016172.P14813332640488099588

`ogf(1/(1-15x+54x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016172

/-- `ogf(1/(1-15x+54x^2))` -/
def P14813332640488099588.Spec : Prop :=
  ∀ n, P14813332640488099588.a n = A016172 n

theorem P14813332640488099588.correct : P14813332640488099588.Spec := by
  intro n
  simp only [A016172]

end A016172

/-! ## A016172.P6000274408651480974

`9*a(n-1)+6^n` with `a(0)=1`
-/

namespace A016172.P6000274408651480974
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) + 6 ^ n

end

end A016172.P6000274408651480974

namespace A016172

/-- `9*a(n-1)+6^n` -/
def P6000274408651480974.Spec : Prop :=
  ∀ n, (P6000274408651480974.a n : ℤ) = A016172 n

/-- Found by the tactic `generating_function`. -/
theorem P6000274408651480974.correct : P6000274408651480974.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016172, Nat.add_sub_cancel, A016172.P6000274408651480974.a, A016172.P14813332640488099588.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016172

/-! ## A016172.P10310587565392182793

`(9^(n+1)-6^(n+1))/3`
-/

namespace A016172.P10310587565392182793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 1) : ℤ) - (6 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016172.P10310587565392182793

namespace A016172

/-- `(9^(n+1)-6^(n+1))/3` -/
def P10310587565392182793.Spec : Prop :=
  ∀ n, P10310587565392182793.a n = (A016172 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10310587565392182793.correct : P10310587565392182793.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016172, Nat.add_sub_cancel, A016172.P10310587565392182793.a, A016172.P14813332640488099588.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016172

/-! ## A016172.P1977350303073763395

`∑{#}[n, 3^(2*#)*6^(n-#)]`
-/

namespace A016172.P1977350303073763395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (3 ^ (2 * k) : ℚ) * (6 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)

end

end A016172.P1977350303073763395

namespace A016172

/-- `∑{#}[n, 3^(2*#)*6^(n-#)]` -/
def P1977350303073763395.Spec : Prop :=
  ∀ n, P1977350303073763395.a n = (A016172 n : ℚ)

end A016172

/-! ## A016172.P2678950128345242216

`∑[A027649(n)]*3^n`
-/

namespace A016172.P2678950128345242216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (3 ^ n : ℤ)

end

end A016172.P2678950128345242216

namespace A016172

/-- `∑[A027649(n)]*3^n` -/
def P2678950128345242216.Spec : Prop :=
  ∀ n, P2678950128345242216.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2678950128345242216.correct : P2678950128345242216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P2678950128345242216.f1, A016172.P2678950128345242216.a, A016172.P14813332640488099588.a] [A027649, A027649.P2434933350896167885.a]

end A016172

/-! ## A016172.P9895254197428060321

`3^n*A001047(n+1)`
-/

namespace A016172.P9895254197428060321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A001047 (n + 1)

end

end A016172.P9895254197428060321

namespace A016172

/-- `3^n*A001047(n+1)` -/
def P9895254197428060321.Spec : Prop :=
  ∀ n, P9895254197428060321.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9895254197428060321.correct : P9895254197428060321.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P9895254197428060321.a, A016172.P14813332640488099588.a] [A001047, A001047.P13659031121335709313.a]

end A016172

/-! ## A016172.P15153417671987339645

`A001019(n)+a(n-1)/(1-5/6)` with `a(0)=1`
-/

namespace A016172.P15153417671987339645
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A001019 n : ℚ) + a (n - 1) / (1 - (5 : ℚ) / 6)

end

end A016172.P15153417671987339645

namespace A016172

/-- `A001019(n)+a(n-1)/(1-5/6)` -/
def P15153417671987339645.Spec : Prop :=
  ∀ n, P15153417671987339645.a n = (A016172 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15153417671987339645.correct : P15153417671987339645.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016172] [A016172.P15153417671987339645.a, A016172.P14813332640488099588.a] [A001019, A001019.P4632907595368420400.a]

end A016172

/-! ## A016172.P10487272676182495929

`lcm(∑[A027649(n)], A000244(n))`
-/

namespace A016172.P10487272676182495929
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A000244 n)

end

end A016172.P10487272676182495929

namespace A016172

/-- `lcm(∑[A027649(n)], A000244(n))` -/
def P10487272676182495929.Spec : Prop :=
  ∀ n, (P10487272676182495929.a n : ℤ) = A016172 n

end A016172

/-! ## A016172.P12041358674014518632

`A013708(n)-2*A000400(n)`
-/

namespace A016172.P12041358674014518632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013708 n - 2 * A000400 n

end

end A016172.P12041358674014518632

namespace A016172

/-- `A013708(n)-2*A000400(n)` -/
def P12041358674014518632.Spec : Prop :=
  ∀ n, P12041358674014518632.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12041358674014518632.correct : P12041358674014518632.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P12041358674014518632.a, A016172.P14813332640488099588.a] [A000400, A000400.P10889281521385558416.a, A013708, A013708.P4928709745318280073.a]

end A016172

/-! ## A016172.P17313854966803467319

`Δ[A001047(n)]²-A001047(n)²`
-/

namespace A016172.P17313854966803467319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2 - A001047 n ^ 2

end

end A016172.P17313854966803467319

namespace A016172

/-- `Δ[A001047(n)]²-A001047(n)²` -/
def P17313854966803467319.Spec : Prop :=
  ∀ n, P17313854966803467319.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17313854966803467319.correct : P17313854966803467319.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P17313854966803467319.f1, A016172.P17313854966803467319.a, A016172.P14813332640488099588.a] [A001047, A001047.P13659031121335709313.a]

end A016172

/-! ## A016172.P2074350455010691941

`3*A000244(n)²-A167747(n+1)`
-/

namespace A016172.P2074350455010691941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A000244 n ^ 2 - A167747 (n + 1)

end

end A016172.P2074350455010691941

namespace A016172

/-- `3*A000244(n)²-A167747(n+1)` -/
def P2074350455010691941.Spec : Prop :=
  ∀ n, P2074350455010691941.a n = A016172 n

end A016172

/-! ## A016172.P5477470938282537117

`A000244(2*n+1)-A167747(n+1)`
-/

namespace A016172.P5477470938282537117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (2 * n + 1) - A167747 (n + 1)

end

end A016172.P5477470938282537117

namespace A016172

/-- `A000244(2*n+1)-A167747(n+1)` -/
def P5477470938282537117.Spec : Prop :=
  ∀ n, P5477470938282537117.a n = A016172 n

end A016172

/-! ## A016172.P3762208684511428136

`A024023(2*n+1)-A164559(n+1)`
-/

namespace A016172.P3762208684511428136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 (2 * n + 1) - A164559 (n + 1)

end

end A016172.P3762208684511428136

namespace A016172

/-- `A024023(2*n+1)-A164559(n+1)` -/
def P3762208684511428136.Spec : Prop :=
  ∀ n, P3762208684511428136.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3762208684511428136.correct : P3762208684511428136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P3762208684511428136.a, A016172.P14813332640488099588.a] [A024023, A024023.P3457506902639293536.a, A164559, A164559.P1184583066081684961.a]

end A016172

/-! ## A016172.P17925081954778207454

`A001047(n+1)*A098293(2*n+1)`
-/

namespace A016172.P17925081954778207454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1) * A098293 (2 * n + 1)

end

end A016172.P17925081954778207454

namespace A016172

/-- `A001047(n+1)*A098293(2*n+1)` -/
def P17925081954778207454.Spec : Prop :=
  ∀ n, P17925081954778207454.a n = A016172 n

end A016172

/-! ## A016172.P7778610989339586173

`3*A000244(n)²-A067411(n+1)/2`
-/

namespace A016172.P7778610989339586173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A000244 n ^ 2 : ℚ) - (A067411 (n + 1) : ℚ) / 2

end

end A016172.P7778610989339586173

namespace A016172

/-- `3*A000244(n)²-A067411(n+1)/2` -/
def P7778610989339586173.Spec : Prop :=
  ∀ n, P7778610989339586173.a n = (A016172 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7778610989339586173.correct : P7778610989339586173.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P7778610989339586173.a, A016172.P14813332640488099588.a] [A000244, A000244.P17162167222172810417.a, A067411, A067411.P17980215933823835252.a]

end A016172

/-! ## A016172.P1250219470610006490

`A024023(2*n+1)-A164560(2*n+1)`
-/

namespace A016172.P1250219470610006490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024023 (2 * n + 1) - A164560 (2 * n + 1)

end

end A016172.P1250219470610006490

namespace A016172

/-- `A024023(2*n+1)-A164560(2*n+1)` -/
def P1250219470610006490.Spec : Prop :=
  ∀ n, P1250219470610006490.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1250219470610006490.correct : P1250219470610006490.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P1250219470610006490.a, A016172.P14813332640488099588.a] [A024023, A024023.P3457506902639293536.a, A164560, A164560.P3146054972880344690.a]

end A016172

/-! ## A016172.P4242828939576553089

`A000244(2*n+1)-A067411(n+1)/2`
-/

namespace A016172.P4242828939576553089
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000244 (2 * n + 1) : ℚ) - (A067411 (n + 1) : ℚ) / 2

end

end A016172.P4242828939576553089

namespace A016172

/-- `A000244(2*n+1)-A067411(n+1)/2` -/
def P4242828939576553089.Spec : Prop :=
  ∀ n, P4242828939576553089.a n = (A016172 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4242828939576553089.correct : P4242828939576553089.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P4242828939576553089.a, A016172.P14813332640488099588.a] [A000244, A000244.P17162167222172810417.a, A067411, A067411.P17980215933823835252.a]

end A016172

/-! ## A016172.P316669521939782371

`(A056182(n)+A000244(n))*A000244(n)`
-/

namespace A016172.P316669521939782371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A056182 n + A000244 n) * A000244 n

end

end A016172.P316669521939782371

namespace A016172

/-- `(A056182(n)+A000244(n))*A000244(n)` -/
def P316669521939782371.Spec : Prop :=
  ∀ n, P316669521939782371.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P316669521939782371.correct : P316669521939782371.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P316669521939782371.a, A016172.P14813332640488099588.a] [A000244, A000244.P17162167222172810417.a, A056182, A056182.P12278696812602532658.a]

end A016172

/-! ## A016172.P16681900416416634212

`A001047(n+1)*A006899(A122437(n+1))`
-/

namespace A016172.P16681900416416634212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001047 (n + 1) * A006899 (A122437 (n + 1)).toNat

end

end A016172.P16681900416416634212

namespace A016172

/-- `A001047(n+1)*A006899(A122437(n+1))` -/
def P16681900416416634212.Spec : Prop :=
  ∀ n, P16681900416416634212.a n = A016172 n

end A016172

/-! ## A016172.P9359465104256044163

`(A094705(n+1)+A094705(n))*A000244(n)`
-/

namespace A016172.P9359465104256044163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094705 (n + 1) + A094705 n) * A000244 n

end

end A016172.P9359465104256044163

namespace A016172

/-- `(A094705(n+1)+A094705(n))*A000244(n)` -/
def P9359465104256044163.Spec : Prop :=
  ∀ n, P9359465104256044163.a n = A016172 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9359465104256044163.correct : P9359465104256044163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016172] [A016172.P9359465104256044163.a, A016172.P14813332640488099588.a] [A000244, A000244.P17162167222172810417.a, A094705, A094705.P6205004324361361156.a]

end A016172

/-!
# A016173: Expansion of 1/((1-6*x)*(1-10*x)).

The programs for A016173, the canonical program `A016173.P1244955734400659625` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016173 has offset 0).

The definition of A016173 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+60x^2))` (program `A016173.P1244955734400659625`, by `A016173.P1244955734400659625.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016173.P1244955734400659625

`ogf(1/(1-16x+60x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016173

/-- `ogf(1/(1-16x+60x^2))` -/
def P1244955734400659625.Spec : Prop :=
  ∀ n, P1244955734400659625.a n = A016173 n

theorem P1244955734400659625.correct : P1244955734400659625.Spec := by
  intro n
  simp only [A016173]

end A016173

/-! ## A016173.P7170147443175932794

`10*a(n-1)+6^n` with `a(0)=1`
-/

namespace A016173.P7170147443175932794
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + 6 ^ n

end

end A016173.P7170147443175932794

namespace A016173

/-- `10*a(n-1)+6^n` -/
def P7170147443175932794.Spec : Prop :=
  ∀ n, (P7170147443175932794.a n : ℤ) = A016173 n

/-- Found by the tactic `generating_function`. -/
theorem P7170147443175932794.correct : P7170147443175932794.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016173, Nat.add_sub_cancel, A016173.P7170147443175932794.a, A016173.P1244955734400659625.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016173

/-! ## A016173.P14988323798130355761

`(10^(n+1)-6^(n+1))/4`
-/

namespace A016173.P14988323798130355761
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 1) : ℤ) - (6 ^ (n + 1) : ℤ) : ℚ) / 4

end

end A016173.P14988323798130355761

namespace A016173

/-- `(10^(n+1)-6^(n+1))/4` -/
def P14988323798130355761.Spec : Prop :=
  ∀ n, P14988323798130355761.a n = (A016173 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14988323798130355761.correct : P14988323798130355761.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016173, Nat.add_sub_cancel, A016173.P14988323798130355761.a, A016173.P1244955734400659625.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016173

/-! ## A016173.P9965410758398037298

`round(A155653(n+1)/4)`
-/

namespace A016173.P9965410758398037298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A155653 (n + 1) : ℚ) / 4)

end

end A016173.P9965410758398037298

namespace A016173

/-- `round(A155653(n+1)/4)` -/
def P9965410758398037298.Spec : Prop :=
  ∀ n, P9965410758398037298.a n = A016173 n

end A016173

/-! ## A016173.P10144769296717350860

`2^n*A005059(n+1)`
-/

namespace A016173.P10144769296717350860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A005059 (n + 1)

end

end A016173.P10144769296717350860

namespace A016173

/-- `2^n*A005059(n+1)` -/
def P10144769296717350860.Spec : Prop :=
  ∀ n, P10144769296717350860.a n = A016173 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10144769296717350860.correct : P10144769296717350860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016173] [A016173.P10144769296717350860.a, A016173.P1244955734400659625.a] [A005059, A005059.P6285211703840618083.a]

end A016173

/-! ## A016173.P3432297958597958701

`2*A016134(n)-A016129(n)`
-/

namespace A016173.P3432297958597958701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016134 n - A016129 n

end

end A016173.P3432297958597958701

namespace A016173

/-- `2*A016134(n)-A016129(n)` -/
def P3432297958597958701.Spec : Prop :=
  ∀ n, P3432297958597958701.a n = A016173 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3432297958597958701.correct : P3432297958597958701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016173, Nat.add_sub_cancel, A016173.P3432297958597958701.a, A016173.P1244955734400659625.a, A016129, A016129.P10937960504158751688.a, A016134, A016134.P6392671410781912586.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 60] [1, -8, 12] [1, -24, 200, -672, 720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -12, 20] [1, -12, 36] [1, -24, 200, -672, 720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -8, 12] [1, -16, 60] [1, -24, 200, -672, 720] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016173

/-! ## A016173.P7330540769964994446

`A005059(n+1)*A011782(n+1)`
-/

namespace A016173.P7330540769964994446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005059 (n + 1) * A011782 (n + 1)

end

end A016173.P7330540769964994446

namespace A016173

/-- `A005059(n+1)*A011782(n+1)` -/
def P7330540769964994446.Spec : Prop :=
  ∀ n, P7330540769964994446.a n = A016173 n

end A016173

/-! ## A016173.P3552855043685476433

`A005058(n+1)/2*A011782(n+1)`
-/

namespace A016173.P3552855043685476433
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005058 (n + 1) : ℚ) / 2 * (A011782 (n + 1) : ℚ)

end

end A016173.P3552855043685476433

namespace A016173

/-- `A005058(n+1)/2*A011782(n+1)` -/
def P3552855043685476433.Spec : Prop :=
  ∀ n, P3552855043685476433.a n = (A016173 n : ℚ)

end A016173

/-! ## A016173.P15507246133775528546

`A000079(n)²/A000079(n+1)*A005058(n+1)`
-/

namespace A016173.P15507246133775528546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n ^ 2 : ℚ) / (A000079 (n + 1) : ℚ) * (A005058 (n + 1) : ℚ)

end

end A016173.P15507246133775528546

namespace A016173

/-- `A000079(n)²/A000079(n+1)*A005058(n+1)` -/
def P15507246133775528546.Spec : Prop :=
  ∀ n, P15507246133775528546.a n = (A016173 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P15507246133775528546.correct : P15507246133775528546.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016173] [A016173.P15507246133775528546.a, A016173.P1244955734400659625.a] [A000079, A000079.P10855139691139572931.a, A005058, A005058.P12301898712341759211.a]

end A016173

/-! ## A016173.P1261595959601401471

`A000079(2*n)/A000079(n+1)*A005058(n+1)`
-/

namespace A016173.P1261595959601401471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 (2 * n) : ℚ) / (A000079 (n + 1) : ℚ) * (A005058 (n + 1) : ℚ)

end

end A016173.P1261595959601401471

namespace A016173

/-- `A000079(2*n)/A000079(n+1)*A005058(n+1)` -/
def P1261595959601401471.Spec : Prop :=
  ∀ n, P1261595959601401471.a n = (A016173 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1261595959601401471.correct : P1261595959601401471.Spec := by
  sequence_tactic Tactics.window7_closers_references [A016173] [A016173.P1261595959601401471.a, A016173.P1244955734400659625.a] [A000079, A000079.P10855139691139572931.a, A005058, A005058.P12301898712341759211.a]

end A016173

/-!
# A016174: Expansion of 1/((1-6*x)*(1-11*x)).

The programs for A016174, the canonical program `A016174.P8551957192791878564` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016174 has offset 0).

The definition of A016174 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+66x^2))` (program `A016174.P8551957192791878564`, by `A016174.P8551957192791878564.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016174.P8551957192791878564

`ogf(1/(1-17x+66x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016174

/-- `ogf(1/(1-17x+66x^2))` -/
def P8551957192791878564.Spec : Prop :=
  ∀ n, P8551957192791878564.a n = A016174 n

theorem P8551957192791878564.correct : P8551957192791878564.Spec := by
  intro n
  simp only [A016174]

end A016174

/-! ## A016174.P289307915438905451

`11*a(n-1)+6^n` with `a(0)=1`
-/

namespace A016174.P289307915438905451
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + 6 ^ n

end

end A016174.P289307915438905451

namespace A016174

/-- `11*a(n-1)+6^n` -/
def P289307915438905451.Spec : Prop :=
  ∀ n, (P289307915438905451.a n : ℤ) = A016174 n

/-- Found by the tactic `generating_function`. -/
theorem P289307915438905451.correct : P289307915438905451.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016174, Nat.add_sub_cancel, A016174.P289307915438905451.a, A016174.P8551957192791878564.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016174

/-! ## A016174.P15949932612105246019

`(11^(n+1)-6^(n+1))/5`
-/

namespace A016174.P15949932612105246019
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (6 ^ (n + 1) : ℤ) : ℚ) / 5

end

end A016174.P15949932612105246019

namespace A016174

/-- `(11^(n+1)-6^(n+1))/5` -/
def P15949932612105246019.Spec : Prop :=
  ∀ n, P15949932612105246019.a n = (A016174 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P15949932612105246019.correct : P15949932612105246019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016174, Nat.add_sub_cancel, A016174.P15949932612105246019.a, A016174.P8551957192791878564.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016174

/-! ## A016174.P2014319848998296992

`lcm(6, a(n-1))+11^n` with `a(0)=1`
-/

namespace A016174.P2014319848998296992
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 6 (a (n - 1)) + 11 ^ n

end

end A016174.P2014319848998296992

namespace A016174

/-- `lcm(6, a(n-1))+11^n` -/
def P2014319848998296992.Spec : Prop :=
  ∀ n, (P2014319848998296992.a n : ℤ) = A016174 n

end A016174

/-! ## A016174.P6137348067557514467

`floor(A155654(n+1)/5)`
-/

namespace A016174.P6137348067557514467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155654 (n + 1) : ℚ) / 5⌋

end

end A016174.P6137348067557514467

namespace A016174

/-- `floor(A155654(n+1)/5)` -/
def P6137348067557514467.Spec : Prop :=
  ∀ n, P6137348067557514467.a n = A016174 n

end A016174

/-! ## A016174.P9535120361376016109

`lcm(3, 2*a(A023443(n)))+11^n` with `a(0)=1`
-/

namespace A016174.P9535120361376016109
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 3 (2 * a (A023443 n).toNat) + 11 ^ n

end

end A016174.P9535120361376016109

namespace A016174

/-- `lcm(3, 2*a(A023443(n)))+11^n` -/
def P9535120361376016109.Spec : Prop :=
  ∀ n, (P9535120361376016109.a n : ℤ) = A016174 n

end A016174

/-! ## A016174.P1114594983846596600

`A024062(n)+1-(a(n-1)-12*a(n-1))` with `a(0)=1`
-/

namespace A016174.P1114594983846596600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024062 n + (1 - (a (n - 1) - 12 * a (n - 1)))

end

end A016174.P1114594983846596600

namespace A016174

/-- `A024062(n)+1-(a(n-1)-12*a(n-1))` -/
def P1114594983846596600.Spec : Prop :=
  ∀ n, P1114594983846596600.a n = A016174 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1114594983846596600.correct : P1114594983846596600.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016174] [A016174.P1114594983846596600.a, A016174.P8551957192791878564.a] [A024062, A024062.P10607984613619163046.a]

end A016174

/-! ## A016174.P5463444500744390514

`Δ[∑[A155654(n)-1]/5]`
-/

namespace A016174.P5463444500744390514
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155654 n - 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016174.P5463444500744390514

namespace A016174

/-- `Δ[∑[A155654(n)-1]/5]` -/
def P5463444500744390514.Spec : Prop :=
  ∀ n, P5463444500744390514.a n = (A016174 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5463444500744390514.correct : P5463444500744390514.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016174] [A016174.P5463444500744390514.f2, A016174.P5463444500744390514.f1, A016174.P5463444500744390514.a, A016174.P8551957192791878564.a] [A155654, A155654.P13700861897365817075.a]

end A016174

/-!
# A016175: Expansion of 1/((1-6*x)*(1-12*x)).

The programs for A016175, the canonical program `A016175.P6061377898141435613` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016175 has offset 0).

The definition of A016175 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+72x^2))` (program `A016175.P6061377898141435613`, by `A016175.P6061377898141435613.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016175.P6061377898141435613

`ogf(1/(1-18x+72x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016175

/-- `ogf(1/(1-18x+72x^2))` -/
def P6061377898141435613.Spec : Prop :=
  ∀ n, P6061377898141435613.a n = A016175 n

theorem P6061377898141435613.correct : P6061377898141435613.Spec := by
  intro n
  simp only [A016175]

end A016175

/-! ## A016175.P9083425521543477515

`2*12^n-6^n`
-/

namespace A016175.P9083425521543477515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * 12 ^ n : ℤ) - (6 ^ n : ℤ)

end

end A016175.P9083425521543477515

namespace A016175

/-- `2*12^n-6^n` -/
def P9083425521543477515.Spec : Prop :=
  ∀ n, P9083425521543477515.a n = A016175 n

/-- Found by the tactic `generating_function`. -/
theorem P9083425521543477515.correct : P9083425521543477515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016175, Nat.add_sub_cancel, A016175.P9083425521543477515.a, A016175.P6061377898141435613.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016175

/-! ## A016175.P14527786310714662279

`3^n*C(2^(n+1), 2)`
-/

namespace A016175.P14527786310714662279
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n * Nat.choose (2 ^ (n + 1)) 2

end

end A016175.P14527786310714662279

namespace A016175

/-- `3^n*C(2^(n+1), 2)` -/
def P14527786310714662279.Spec : Prop :=
  ∀ n, (P14527786310714662279.a n : ℤ) = A016175 n

/-- Found by the tactic `generating_function`. -/
theorem P14527786310714662279.correct : P14527786310714662279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016175, Nat.add_sub_cancel, A016175.P14527786310714662279.a, A016175.P6061377898141435613.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016175

/-! ## A016175.P14632666775323148311

`18*a(n-1)-72*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A016175.P14632666775323148311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  18 * a (n - 1) - 72 * a (n - 2)

end

end A016175.P14632666775323148311

namespace A016175

/-- `18*a(n-1)-72*a(n-2)` -/
def P14632666775323148311.Spec : Prop :=
  ∀ n, P14632666775323148311.a n = A016175 n

/-- Found by the tactic `generating_function`. -/
theorem P14632666775323148311.correct : P14632666775323148311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016175, Nat.add_sub_cancel, A016175.P14632666775323148311.a, A016175.P6061377898141435613.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016175

/-! ## A016175.P2460591293104052351

`∑{#}[n, 2^#*6^n]`
-/

namespace A016175.P2460591293104052351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 2 ^ k * 6 ^ n

end

end A016175.P2460591293104052351

namespace A016175

/-- `∑{#}[n, 2^#*6^n]` -/
def P2460591293104052351.Spec : Prop :=
  ∀ n, (P2460591293104052351.a n : ℤ) = A016175 n

end A016175

/-! ## A016175.P9815023759819609092

`A016137(n)*2^n`
-/

namespace A016175.P9815023759819609092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016137 n * (2 ^ n : ℤ)

end

end A016175.P9815023759819609092

namespace A016175

/-- `A016137(n)*2^n` -/
def P9815023759819609092.Spec : Prop :=
  ∀ n, P9815023759819609092.a n = A016175 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9815023759819609092.correct : P9815023759819609092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016175] [A016175.P9815023759819609092.a, A016175.P6061377898141435613.a] [A016137, A016137.P7110789781281524155.a]

end A016175

/-! ## A016175.P4500740043504760388

`3^n*A171476(n)`
-/

namespace A016175.P4500740043504760388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A171476 n

end

end A016175.P4500740043504760388

namespace A016175

/-- `3^n*A171476(n)` -/
def P4500740043504760388.Spec : Prop :=
  ∀ n, P4500740043504760388.a n = A016175 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4500740043504760388.correct : P4500740043504760388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016175] [A016175.P4500740043504760388.a, A016175.P6061377898141435613.a] [A171476, A171476.P12288369302507439789.a]

end A016175

/-! ## A016175.P11309944266584560748

`6^n*A126646(n)`
-/

namespace A016175.P11309944266584560748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 ^ n : ℤ) * A126646 n

end

end A016175.P11309944266584560748

namespace A016175

/-- `6^n*A126646(n)` -/
def P11309944266584560748.Spec : Prop :=
  ∀ n, P11309944266584560748.a n = A016175 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11309944266584560748.correct : P11309944266584560748.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016175] [A016175.P11309944266584560748.a, A016175.P6061377898141435613.a] [A126646, A126646.P3746310572697910447.a]

end A016175

/-! ## A016175.P10797671291436009240

`3^n*A006516(n+1)`
-/

namespace A016175.P10797671291436009240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A006516 (n + 1)

end

end A016175.P10797671291436009240

namespace A016175

/-- `3^n*A006516(n+1)` -/
def P10797671291436009240.Spec : Prop :=
  ∀ n, P10797671291436009240.a n = A016175 n

end A016175

/-! ## A016175.P8926673961792943652

`∑[2^n]/6^A001489(n)`
-/

namespace A016175.P8926673961792943652
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (6 : ℚ) ^ (A001489 n : ℤ)

end

end A016175.P8926673961792943652

namespace A016175

/-- `∑[2^n]/6^A001489(n)` -/
def P8926673961792943652.Spec : Prop :=
  ∀ n, P8926673961792943652.a n = (A016175 n : ℚ)

end A016175

/-!
# A016176: Inverse of 2167th cyclotomic polynomial.

The programs for A016176, the canonical program `A016176.P5775259569387436340` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016176 has offset 0).

The definition of A016176 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 197 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A016176.P6240080466420908167

`C(n+1, ∑[A298444(n+1)])`
-/

namespace A016176.P6240080466420908167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298444 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 1) (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016176.P6240080466420908167

namespace A016176

/-- `C(n+1, ∑[A298444(n+1)])` -/
def P6240080466420908167.Spec : Prop :=
  ∀ n, (P6240080466420908167.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P439283278856655463

`C(a(n-1), A299521(n+1))` with `a(0)=1`
-/

namespace A016176.P439283278856655463
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.choose (a (n - 1)) (A299521 (n + 1)).toNat

end

end A016176.P439283278856655463

namespace A016176

/-- `C(a(n-1), A299521(n+1))` -/
def P439283278856655463.Spec : Prop :=
  ∀ n, (P439283278856655463.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P15455168491449060044

`and(a(n-1), A299249(n+1))` with `a(0)=1`
-/

namespace A016176.P15455168491449060044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.land (a (n - 1)) (A299249 (n + 1))

end

end A016176.P15455168491449060044

namespace A016176

/-- `and(a(n-1), A299249(n+1))` -/
def P15455168491449060044.Spec : Prop :=
  ∀ n, P15455168491449060044.a n = A016176 n

end A016176

/-! ## A016176.P5775259569387436340

`round(sqrt(A165020(n+3)/(n+2)))`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A016176

/-- `round(sqrt(A165020(n+3)/(n+2)))` -/
def P5775259569387436340.Spec : Prop :=
  ∀ n, P5775259569387436340.a n = A016176 n

theorem P5775259569387436340.correct : P5775259569387436340.Spec := by
  intro n
  simp only [A016176]

end A016176

/-! ## A016176.P10035246554608381491

`A294934(Δ[A128689(n+1)])`
-/

namespace A016176.P10035246554608381491
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128689 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294934 (f1 (n + 1) - f1 n).toNat

end

end A016176.P10035246554608381491

namespace A016176

/-- `A294934(Δ[A128689(n+1)])` -/
def P10035246554608381491.Spec : Prop :=
  ∀ n, P10035246554608381491.a n = A016176 n

end A016176

/-! ## A016176.P11208250417449438415

`C(3, A141214(A072375(n+1)))`
-/

namespace A016176.P11208250417449438415
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A141214 (A072375 (n + 1)).toNat).toNat

end

end A016176.P11208250417449438415

namespace A016176

/-- `C(3, A141214(A072375(n+1)))` -/
def P11208250417449438415.Spec : Prop :=
  ∀ n, (P11208250417449438415.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P506872377800143577

`A000007(A075905(n+1)-n)`
-/

namespace A016176.P506872377800143577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A075905 (n + 1) - (n : ℤ)).toNat

end

end A016176.P506872377800143577

namespace A016176

/-- `A000007(A075905(n+1)-n)` -/
def P506872377800143577.Spec : Prop :=
  ∀ n, P506872377800143577.a n = A016176 n

end A016176

/-! ## A016176.P4355902880916108726

`A261585(n)^-A067604(n+4)`
-/

namespace A016176.P4355902880916108726
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A261585 n : ℚ) ^ (-A067604 (n + 4) : ℤ)

end

end A016176.P4355902880916108726

namespace A016176

/-- `A261585(n)^-A067604(n+4)` -/
def P4355902880916108726.Spec : Prop :=
  ∀ n, P4355902880916108726.a n = (A016176 n : ℚ)

end A016176

/-! ## A016176.P11644250134190981449

`and(char[A321108(n)], A299521(n+1))`
-/

namespace A016176.P11644250134190981449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321108 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) (A299521 (n + 1))

end

end A016176.P11644250134190981449

namespace A016176

/-- `and(char[A321108(n)], A299521(n+1))` -/
def P11644250134190981449.Spec : Prop :=
  ∀ n, P11644250134190981449.a n = A016176 n

end A016176

/-! ## A016176.P15814641322620443717

`lcm(A014560(A008718(n+2)), A014592(n))`
-/

namespace A016176.P15814641322620443717
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A014560 (A008718 (n + 2)).toNat) (A014592 n)

end

end A016176.P15814641322620443717

namespace A016176

/-- `lcm(A014560(A008718(n+2)), A014592(n))` -/
def P15814641322620443717.Spec : Prop :=
  ∀ n, (P15814641322620443717.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P3859720218862545382

`C(A301722(n), A301722(A391860(n+1)))`
-/

namespace A016176.P3859720218862545382
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A301722 n).toNat (A301722 (A391860 (n + 1)).toNat).toNat

end

end A016176.P3859720218862545382

namespace A016176

/-- `C(A301722(n), A301722(A391860(n+1)))` -/
def P3859720218862545382.Spec : Prop :=
  ∀ n, (P3859720218862545382.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P4936927151130753242

`C(A033665(n), ∑[A033665(n)])`
-/

namespace A016176.P4936927151130753242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033665 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A033665 n).toNat (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A016176.P4936927151130753242

namespace A016176

/-- `C(A033665(n), ∑[A033665(n)])` -/
def P4936927151130753242.Spec : Prop :=
  ∀ n, (P4936927151130753242.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P12952587080500351839

`C(A005711(A233547(3*n+5)), A135585(n))`
-/

namespace A016176.P12952587080500351839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A005711 (A233547 (3 * n + 5)).toNat).toNat (A135585 n).toNat

end

end A016176.P12952587080500351839

namespace A016176

/-- `C(A005711(A233547(3*n+5)), A135585(n))` -/
def P12952587080500351839.Spec : Prop :=
  ∀ n, (P12952587080500351839.a n : ℤ) = A016176 n

end A016176

/-! ## A016176.P17998057868432302024

`C(A186444(A143824(3*n+4)), A186444(n+1))`
-/

namespace A016176.P17998057868432302024
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A186444 (A143824 (3 * n + 4)).toNat).toNat (A186444 (n + 1)).toNat

end

end A016176.P17998057868432302024

namespace A016176

/-- `C(A186444(A143824(3*n+4)), A186444(n+1))` -/
def P17998057868432302024.Spec : Prop :=
  ∀ n, (P17998057868432302024.a n : ℤ) = A016176 n

end A016176

/-!
# A016177: a(n) = 8^n - 7^n.

The programs for A016177, the canonical program `A016177.P16704984265590064916` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016177 has offset 0).

The definition of A016177 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8^n-7^n` (program `A016177.P16704984265590064916`, by `A016177.P16704984265590064916.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016177.P16704984265590064916

`8^n-7^n`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016177

/-- `8^n-7^n` -/
def P16704984265590064916.Spec : Prop :=
  ∀ n, P16704984265590064916.a n = A016177 n

theorem P16704984265590064916.correct : P16704984265590064916.Spec := by
  intro n
  simp only [A016177]

end A016177

/-! ## A016177.P3440260574289669226

`ogf(x/(1-15x+56x^2))`
-/

namespace A016177.P3440260574289669226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -15, 56] n

end

end A016177.P3440260574289669226

namespace A016177

/-- `ogf(x/(1-15x+56x^2))` -/
def P3440260574289669226.Spec : Prop :=
  ∀ n, P3440260574289669226.a n = A016177 n

/-- Found by the tactic `generating_function`. -/
theorem P3440260574289669226.correct : P3440260574289669226.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016177, Nat.add_sub_cancel, A016177.P3440260574289669226.a, A016177.P16704984265590064916.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016177

/-! ## A016177.P8242432473246222097

`15*a(n-1)-56*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A016177.P8242432473246222097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  15 * a (n - 1) - 56 * a (n - 2)

end

end A016177.P8242432473246222097

namespace A016177

/-- `15*a(n-1)-56*a(n-2)` -/
def P8242432473246222097.Spec : Prop :=
  ∀ n, P8242432473246222097.a n = A016177 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8242432473246222097.correct : P8242432473246222097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016177, Nat.add_sub_cancel, A016177.P8242432473246222097.a, A016177.P16704984265590064916.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016177, Nat.add_sub_cancel, A016177.P8242432473246222097.a, A016177.P16704984265590064916.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016177

/-! ## A016177.P13227402890002864335

`abs(1-A155659(n))`
-/

namespace A016177.P13227402890002864335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A155659 n|

end

end A016177.P13227402890002864335

namespace A016177

/-- `abs(1-A155659(n))` -/
def P13227402890002864335.Spec : Prop :=
  ∀ n, P13227402890002864335.a n = A016177 n

end A016177

/-! ## A016177.P15832456851081582834

`xor(A024075(n), A024088(n))`
-/

namespace A016177.P15832456851081582834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A024075 n) (A024088 n)

end

end A016177.P15832456851081582834

namespace A016177

/-- `xor(A024075(n), A024088(n))` -/
def P15832456851081582834.Spec : Prop :=
  ∀ n, P15832456851081582834.a n = A016177 n

end A016177

/-! ## A016177.P17462159688291076450

`abs(A000420(n)-A001018(n))`
-/

namespace A016177.P17462159688291076450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000420 n - A001018 n|

end

end A016177.P17462159688291076450

namespace A016177

/-- `abs(A000420(n)-A001018(n))` -/
def P17462159688291076450.Spec : Prop :=
  ∀ n, P17462159688291076450.a n = A016177 n

end A016177

/-! ## A016177.P8916041091038961186

`abs(A024076(n)-A024089(n))`
-/

namespace A016177.P8916041091038961186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024076 n - A024089 n|

end

end A016177.P8916041091038961186

namespace A016177

/-- `abs(A024076(n)-A024089(n))` -/
def P8916041091038961186.Spec : Prop :=
  ∀ n, P8916041091038961186.a n = A016177 n

end A016177

/-! ## A016177.P3540513755536464920

`abs(A034491(n)-A062395(n))`
-/

namespace A016177.P3540513755536464920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A034491 n - A062395 n|

end

end A016177.P3540513755536464920

namespace A016177

/-- `abs(A034491(n)-A062395(n))` -/
def P3540513755536464920.Spec : Prop :=
  ∀ n, P3540513755536464920.a n = A016177 n

end A016177

/-! ## A016177.P114251965072551288

`abs(A074503(n)-A074504(n))`
-/

namespace A016177.P114251965072551288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074503 n - A074504 n|

end

end A016177.P114251965072551288

namespace A016177

/-- `abs(A074503(n)-A074504(n))` -/
def P114251965072551288.Spec : Prop :=
  ∀ n, P114251965072551288.a n = A016177 n

end A016177

/-! ## A016177.P2908806571648289464

`abs(A074534(n)-A074535(n))`
-/

namespace A016177.P2908806571648289464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074534 n - A074535 n|

end

end A016177.P2908806571648289464

namespace A016177

/-- `abs(A074534(n)-A074535(n))` -/
def P2908806571648289464.Spec : Prop :=
  ∀ n, P2908806571648289464.a n = A016177 n

end A016177

/-! ## A016177.P8818317549370709464

`abs(A074538(n)-A074539(n))`
-/

namespace A016177.P8818317549370709464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074538 n - A074539 n|

end

end A016177.P8818317549370709464

namespace A016177

/-- `abs(A074538(n)-A074539(n))` -/
def P8818317549370709464.Spec : Prop :=
  ∀ n, P8818317549370709464.a n = A016177 n

end A016177

/-! ## A016177.P4117696197704414534

`abs(A074541(n)-A074542(n))`
-/

namespace A016177.P4117696197704414534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074541 n - A074542 n|

end

end A016177.P4117696197704414534

namespace A016177

/-- `abs(A074541(n)-A074542(n))` -/
def P4117696197704414534.Spec : Prop :=
  ∀ n, P4117696197704414534.a n = A016177 n

end A016177

/-! ## A016177.P3676439355143085883

`abs(A155628(n)-A155629(n))`
-/

namespace A016177.P3676439355143085883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155628 n - A155629 n|

end

end A016177.P3676439355143085883

namespace A016177

/-- `abs(A155628(n)-A155629(n))` -/
def P3676439355143085883.Spec : Prop :=
  ∀ n, P3676439355143085883.a n = A016177 n

end A016177

/-! ## A016177.P8530229055332984294

`abs(A155634(n)-A155635(n))`
-/

namespace A016177.P8530229055332984294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155634 n - A155635 n|

end

end A016177.P8530229055332984294

namespace A016177

/-- `abs(A155634(n)-A155635(n))` -/
def P8530229055332984294.Spec : Prop :=
  ∀ n, P8530229055332984294.a n = A016177 n

end A016177

/-! ## A016177.P690779093716962782

`abs(A155640(n)-A155641(n))`
-/

namespace A016177.P690779093716962782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155640 n - A155641 n|

end

end A016177.P690779093716962782

namespace A016177

/-- `abs(A155640(n)-A155641(n))` -/
def P690779093716962782.Spec : Prop :=
  ∀ n, P690779093716962782.a n = A016177 n

end A016177

/-! ## A016177.P16074058225582046865

`abs(A155645(n)-A155646(n))`
-/

namespace A016177.P16074058225582046865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155645 n - A155646 n|

end

end A016177.P16074058225582046865

namespace A016177

/-- `abs(A155645(n)-A155646(n))` -/
def P16074058225582046865.Spec : Prop :=
  ∀ n, P16074058225582046865.a n = A016177 n

end A016177

/-! ## A016177.P11823095576522994736

`abs(A155650(n)-A155651(n))`
-/

namespace A016177.P11823095576522994736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155650 n - A155651 n|

end

end A016177.P11823095576522994736

namespace A016177

/-- `abs(A155650(n)-A155651(n))` -/
def P11823095576522994736.Spec : Prop :=
  ∀ n, P11823095576522994736.a n = A016177 n

end A016177

/-! ## A016177.P13105279139435108728

`∑[A055274(n)-A055272(n)]`
-/

namespace A016177.P13105279139435108728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055274 n - A055272 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016177.P13105279139435108728

namespace A016177

/-- `∑[A055274(n)-A055272(n)]` -/
def P13105279139435108728.Spec : Prop :=
  ∀ n, P13105279139435108728.a n = A016177 n

end A016177

/-! ## A016177.P8348404550066547900

`Δ[A023001(n)-A023000(n)]`
-/

namespace A016177.P8348404550066547900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023001 n - A023000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016177.P8348404550066547900

namespace A016177

/-- `Δ[A023001(n)-A023000(n)]` -/
def P8348404550066547900.Spec : Prop :=
  ∀ n, P8348404550066547900.a n = A016177 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8348404550066547900.correct : P8348404550066547900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016177] [A016177.P8348404550066547900.f1, A016177.P8348404550066547900.a, A016177.P16704984265590064916.a] [A023000, A023000.P211291010459174643.a, A023001, A023001.P9482498461707251472.a]

end A016177

/-! ## A016177.P9562927782994480134

`∑[A257288(n)]%A257288(n)`
-/

namespace A016177.P9562927782994480134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257288 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A257288 n)

end

end A016177.P9562927782994480134

namespace A016177

/-- `∑[A257288(n)]%A257288(n)` -/
def P9562927782994480134.Spec : Prop :=
  ∀ n, P9562927782994480134.a n = A016177 n

end A016177

/-!
# A016178: Expansion of g.f. 1/((1 - 7x)*(1 - 9x)).

The programs for A016178, the canonical program `A016178.P15154493142334479972` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016178 has offset 0).

The definition of A016178 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-16x+63x^2))` (program `A016178.P15154493142334479972`, by `A016178.P15154493142334479972.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016178.P15154493142334479972

`ogf(1/(1-16x+63x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016178

/-- `ogf(1/(1-16x+63x^2))` -/
def P15154493142334479972.Spec : Prop :=
  ∀ n, P15154493142334479972.a n = A016178 n

theorem P15154493142334479972.correct : P15154493142334479972.Spec := by
  intro n
  simp only [A016178]

end A016178

/-! ## A016178.P8565379569865310444

`9*a(n-1)+7^n` with `a(0)=1`
-/

namespace A016178.P8565379569865310444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  9 * a (n - 1) + 7 ^ n

end

end A016178.P8565379569865310444

namespace A016178

/-- `9*a(n-1)+7^n` -/
def P8565379569865310444.Spec : Prop :=
  ∀ n, (P8565379569865310444.a n : ℤ) = A016178 n

/-- Found by the tactic `generating_function`. -/
theorem P8565379569865310444.correct : P8565379569865310444.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016178, Nat.add_sub_cancel, A016178.P8565379569865310444.a, A016178.P15154493142334479972.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016178

/-! ## A016178.P8123376789457440739

`A081202(n+1)`
-/

namespace A016178.P8123376789457440739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081202 (n + 1)

end

end A016178.P8123376789457440739

namespace A016178

/-- `A081202(n+1)` -/
def P8123376789457440739.Spec : Prop :=
  ∀ n, P8123376789457440739.a n = A016178 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8123376789457440739.correct : P8123376789457440739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016178, Nat.add_sub_cancel, A016178.P8123376789457440739.a, A016178.P15154493142334479972.a, A081202, A081202.P8128029862768796515.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -16, 63] [1] [1, -16, 63] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, 1] [1, -16, 63] [1] [1, -16, 63] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016178

/-! ## A016178.P758929301344025563

`(9^(n+1)-7^(n+1))/2`
-/

namespace A016178.P758929301344025563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((9 ^ (n + 1) : ℤ) - (7 ^ (n + 1) : ℤ) : ℚ) / 2

end

end A016178.P758929301344025563

namespace A016178

/-- `(9^(n+1)-7^(n+1))/2` -/
def P758929301344025563.Spec : Prop :=
  ∀ n, P758929301344025563.a n = (A016178 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P758929301344025563.correct : P758929301344025563.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016178, Nat.add_sub_cancel, A016178.P758929301344025563.a, A016178.P15154493142334479972.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016178

/-! ## A016178.P13576078265057123926

`lcm(7, a(n-1))+9^n` with `a(0)=1`
-/

namespace A016178.P13576078265057123926
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 7 (a (n - 1)) + 9 ^ n

end

end A016178.P13576078265057123926

namespace A016178

/-- `lcm(7, a(n-1))+9^n` -/
def P13576078265057123926.Spec : Prop :=
  ∀ n, (P13576078265057123926.a n : ℤ) = A016178 n

end A016178

/-! ## A016178.P14955246291044852690

`∑[abs(Δ[A081202(n)])]`
-/

namespace A016178.P14955246291044852690
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081202 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016178.P14955246291044852690

namespace A016178

/-- `∑[abs(Δ[A081202(n)])]` -/
def P14955246291044852690.Spec : Prop :=
  ∀ n, P14955246291044852690.a n = A016178 n

end A016178

/-! ## A016178.P2862320547794355467

`record[A081202(abs(1-n))]`
-/

namespace A016178.P2862320547794355467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081202 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016178.P2862320547794355467

namespace A016178

/-- `record[A081202(abs(1-n))]` -/
def P2862320547794355467.Spec : Prop :=
  ∀ n, P2862320547794355467.a n = A016178 n

end A016178

/-! ## A016178.P14036452395148192386

`A081035(n)-a(n-1)` with `a(0)=1`
-/

namespace A016178.P14036452395148192386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A081035 n - a (n - 1)

end

end A016178.P14036452395148192386

namespace A016178

/-- `A081035(n)-a(n-1)` -/
def P14036452395148192386.Spec : Prop :=
  ∀ n, P14036452395148192386.a n = A016178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14036452395148192386.correct : P14036452395148192386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016178] [A016178.P14036452395148192386.a, A016178.P15154493142334479972.a] [A081035, A081035.P10676189065735272062.a]

end A016178

/-! ## A016178.P10320841160712485486

`A081035(n)-A081202(n)`
-/

namespace A016178.P10320841160712485486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081035 n - A081202 n

end

end A016178.P10320841160712485486

namespace A016178

/-- `A081035(n)-A081202(n)` -/
def P10320841160712485486.Spec : Prop :=
  ∀ n, P10320841160712485486.a n = A016178 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10320841160712485486.correct : P10320841160712485486.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016178, Nat.add_sub_cancel, A016178.P10320841160712485486.a, A016178.P15154493142334479972.a, A081035, A081035.P10676189065735272062.a, A081202, A081202.P8128029862768796515.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -16, 63] [1] [1, -16, 63] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [0, 1] [1, -16, 63] [1] [1, -16, 63] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016178

/-! ## A016178.P6153436129399243600

`A025551(n+1)-A081336(n+1)`
-/

namespace A016178.P6153436129399243600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025551 (n + 1) - A081336 (n + 1)

end

end A016178.P6153436129399243600

namespace A016178

/-- `A025551(n+1)-A081336(n+1)` -/
def P6153436129399243600.Spec : Prop :=
  ∀ n, P6153436129399243600.a n = A016178 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6153436129399243600.correct : P6153436129399243600.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016178, Nat.add_sub_cancel, A016178.P6153436129399243600.a, A016178.P15154493142334479972.a, A025551, A025551.P139496393551194041.a, A081336, A081336.P4785163197925752901.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 63] [1, -12, 27] [1, -28, 282, -1188, 1701] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016178

/-! ## A016178.P2607955138274802211

`A191681(n+1)-A120741(n+1)`
-/

namespace A016178.P2607955138274802211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191681 (n + 1) - A120741 (n + 1)

end

end A016178.P2607955138274802211

namespace A016178

/-- `A191681(n+1)-A120741(n+1)` -/
def P2607955138274802211.Spec : Prop :=
  ∀ n, P2607955138274802211.a n = A016178 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2607955138274802211.correct : P2607955138274802211.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016178, Nat.add_sub_cancel, A016178.P2607955138274802211.a, A016178.P15154493142334479972.a, A120741, A120741.P5110243079029674494.a, A191681, A191681.P8699073646742784318.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -16, 63] [1, -8, 7] [1, -24, 198, -616, 441] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016178

/-! ## A016178.P2266113315232373882

`floor(A155660(n+1)/2)`
-/

namespace A016178.P2266113315232373882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155660 (n + 1) : ℚ) / 2⌋

end

end A016178.P2266113315232373882

namespace A016178

/-- `floor(A155660(n+1)/2)` -/
def P2266113315232373882.Spec : Prop :=
  ∀ n, P2266113315232373882.a n = A016178 n

end A016178

/-! ## A016178.P2949631270109325774

`A001019(n+1)-A081190(n+1)`
-/

namespace A016178.P2949631270109325774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001019 (n + 1) - A081190 (n + 1)

end

end A016178.P2949631270109325774

namespace A016178

/-- `A001019(n+1)-A081190(n+1)` -/
def P2949631270109325774.Spec : Prop :=
  ∀ n, P2949631270109325774.a n = A016178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2949631270109325774.correct : P2949631270109325774.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016178] [A016178.P2949631270109325774.a, A016178.P15154493142334479972.a] [A001019, A001019.P4632907595368420400.a, A081190, A081190.P453273933665986565.a]

end A016178

/-! ## A016178.P18413194536032755290

`A074623(n+1)/2-A000420(n+1)`
-/

namespace A016178.P18413194536032755290
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A074623 (n + 1) : ℚ) / 2 - (A000420 (n + 1) : ℚ)

end

end A016178.P18413194536032755290

namespace A016178

/-- `A074623(n+1)/2-A000420(n+1)` -/
def P18413194536032755290.Spec : Prop :=
  ∀ n, P18413194536032755290.a n = (A016178 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18413194536032755290.correct : P18413194536032755290.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016178] [A016178.P18413194536032755290.a, A016178.P15154493142334479972.a] [A000420, A000420.P3695589171832359676.a, A074623, A074623.P12972122544469744375.a]

end A016178

/-!
# A016179: Inverse of 2170th cyclotomic polynomial.

The programs for A016179, there is no canonical definition to state claims against.
-/

/-! ## A016179.P14777369567739242256

`A015094(n)*A033999(n)`
-/

namespace A016179.P14777369567739242256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015094 n * A033999 n

end

end A016179.P14777369567739242256

/-!
# A016180: Inverse of 2171st cyclotomic polynomial.

The programs for A016180, there is no canonical definition to state claims against.
-/

/-! ## A016180.P3121779818382150558

`row(C(2, A326596(n)))`
-/

namespace A016180.P3121779818382150558
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P3121779818382150558

/-! ## A016180.P7706206682472349193

`A000045(C(2, A326596(n)))`
-/

namespace A016180.P7706206682472349193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P7706206682472349193

/-! ## A016180.P17305940234210892312

`A000120(C(2, A326596(n)))`
-/

namespace A016180.P17305940234210892312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P17305940234210892312

/-! ## A016180.P10425137041993883135

`A004525(C(2, A326596(n)))`
-/

namespace A016180.P10425137041993883135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P10425137041993883135

/-! ## A016180.P10896555121440654177

`A005165(C(2, A326596(n)))`
-/

namespace A016180.P10896555121440654177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005165 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P10896555121440654177

/-! ## A016180.P16546734514059593821

`A008687(C(2, A326596(n)))`
-/

namespace A016180.P16546734514059593821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008687 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P16546734514059593821

/-! ## A016180.P8281771561416608695

`A010060(C(2, A326596(n)))`
-/

namespace A016180.P8281771561416608695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P8281771561416608695

/-! ## A016180.P2824609340899235055

`A057427(C(2, A326596(n)))`
-/

namespace A016180.P2824609340899235055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P2824609340899235055

/-! ## A016180.P13077359563549908559

`A220080(C(2, A326596(n)))`
-/

namespace A016180.P13077359563549908559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220080 (Nat.choose 2 (A326596 n).toNat)

end

end A016180.P13077359563549908559

/-! ## A016180.P9992261989731045310

`C(A331910(n+1), A326596(n))`
-/

namespace A016180.P9992261989731045310
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A331910 (n + 1)).toNat (A326596 n).toNat

end

end A016180.P9992261989731045310

/-! ## A016180.P5278415833740064714

`C(A001285(A264987(n)), A326596(n))`
-/

namespace A016180.P5278415833740064714
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001285 (A264987 n).toNat).toNat (A326596 n).toNat

end

end A016180.P5278415833740064714

/-! ## A016180.P1327205269738627838

`C(A030363(A003961(n+1)), A326596(n))`
-/

namespace A016180.P1327205269738627838
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A030363 (A003961 (n + 1)).toNat).toNat (A326596 n).toNat

end

end A016180.P1327205269738627838

/-! ## A016180.P419596561724962766

`C(A033762(A036036(n+1)), A326596(n))`
-/

namespace A016180.P419596561724962766
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A033762 (A036036 (n + 1)).toNat).toNat (A326596 n).toNat

end

end A016180.P419596561724962766

/-! ## A016180.P14317445861704393061

`C(A033762(A059998(n+1)), A326596(n))`
-/

namespace A016180.P14317445861704393061
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A033762 (A059998 (n + 1)).toNat).toNat (A326596 n).toNat

end

end A016180.P14317445861704393061

/-! ## A016180.P1350319042474738476

`and(1, A371460(A161076(n+1)))`
-/

namespace A016180.P1350319042474738476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 1 (A371460 (A161076 (n + 1)).toNat)

end

end A016180.P1350319042474738476

/-! ## A016180.P12743512671718253332

`C(120, A052787(A001156(n)))`
-/

namespace A016180.P12743512671718253332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 120 (A052787 (A001156 n).toNat).toNat

end

end A016180.P12743512671718253332

/-! ## A016180.P15736707779657898216

`C(A001285(n), A000389(A001156(n)))`
-/

namespace A016180.P15736707779657898216
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001285 n).toNat (A000389 (A001156 n).toNat).toNat

end

end A016180.P15736707779657898216

/-! ## A016180.P7590307904929172310

`C(A299924(n+1), A000389(A001156(n)))`
-/

namespace A016180.P7590307904929172310
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A299924 (n + 1)).toNat (A000389 (A001156 n).toNat).toNat

end

end A016180.P7590307904929172310

/-! ## A016180.P6707470747698643461

`C(A001055(A001055(2*(n+2))), A326591(n))`
-/

namespace A016180.P6707470747698643461
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A001055 (A001055 (2 * (n + 2))).toNat).toNat (A326591 n).toNat

end

end A016180.P6707470747698643461

/-!
# A016181: Expansion of g.f. 1/((1-7*x)*(1-10*x)).

The programs for A016181, the canonical program `A016181.P17332339650957561193` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016181 has offset 0).

The definition of A016181 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-17x+70x^2))` (program `A016181.P17332339650957561193`, by `A016181.P17332339650957561193.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016181.P17332339650957561193

`ogf(1/(1-17x+70x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016181

/-- `ogf(1/(1-17x+70x^2))` -/
def P17332339650957561193.Spec : Prop :=
  ∀ n, P17332339650957561193.a n = A016181 n

theorem P17332339650957561193.correct : P17332339650957561193.Spec := by
  intro n
  simp only [A016181]

end A016181

/-! ## A016181.P12717746842307707311

`10*a(n-1)+7^n` with `a(0)=1`
-/

namespace A016181.P12717746842307707311
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + 7 ^ n

end

end A016181.P12717746842307707311

namespace A016181

/-- `10*a(n-1)+7^n` -/
def P12717746842307707311.Spec : Prop :=
  ∀ n, (P12717746842307707311.a n : ℤ) = A016181 n

/-- Found by the tactic `generating_function`. -/
theorem P12717746842307707311.correct : P12717746842307707311.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016181, Nat.add_sub_cancel, A016181.P12717746842307707311.a, A016181.P17332339650957561193.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016181

/-! ## A016181.P2624272726980037427

`(10^(n+1)-7^(n+1))/3`
-/

namespace A016181.P2624272726980037427
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 1) : ℤ) - (7 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016181.P2624272726980037427

namespace A016181

/-- `(10^(n+1)-7^(n+1))/3` -/
def P2624272726980037427.Spec : Prop :=
  ∀ n, P2624272726980037427.a n = (A016181 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P2624272726980037427.correct : P2624272726980037427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016181, Nat.add_sub_cancel, A016181.P2624272726980037427.a, A016181.P17332339650957561193.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016181

/-! ## A016181.P1411162562453819261

`lcm(7, a(n-1))+10^n` with `a(0)=1`
-/

namespace A016181.P1411162562453819261
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 7 (a (n - 1)) + 10 ^ n

end

end A016181.P1411162562453819261

namespace A016181

/-- `lcm(7, a(n-1))+10^n` -/
def P1411162562453819261.Spec : Prop :=
  ∀ n, (P1411162562453819261.a n : ℤ) = A016181 n

end A016181

/-! ## A016181.P4266113112559769449

`1/3*A248341(n+1)`
-/

namespace A016181.P4266113112559769449
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 3 * (A248341 (n + 1) : ℚ)

end

end A016181.P4266113112559769449

namespace A016181

/-- `1/3*A248341(n+1)` -/
def P4266113112559769449.Spec : Prop :=
  ∀ n, P4266113112559769449.a n = (A016181 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4266113112559769449.correct : P4266113112559769449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016181, Nat.add_sub_cancel, A016181.P4266113112559769449.a, A016181.P17332339650957561193.a, A248341, A248341.P6912478645886946724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -17, 70] [1] [1, -17, 70] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016181

/-! ## A016181.P17452520547570549721

`A000420(n)+5*2*a(n-1)` with `a(0)=1`
-/

namespace A016181.P17452520547570549721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000420 n + 5 * (2 * a (n - 1))

end

end A016181.P17452520547570549721

namespace A016181

/-- `A000420(n)+5*2*a(n-1)` -/
def P17452520547570549721.Spec : Prop :=
  ∀ n, P17452520547570549721.a n = A016181 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17452520547570549721.correct : P17452520547570549721.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016181] [A016181.P17452520547570549721.a, A016181.P17332339650957561193.a] [A000420, A000420.P3695589171832359676.a]

end A016181

/-! ## A016181.P672401447385976686

`A102752(Δ[A000292(n+8)]-n+2*n+1)`
-/

namespace A016181.P672401447385976686
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 8)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102752 (f1 (n + 1) - f1 n - (n : ℤ) + (2 * n + 1 : ℤ)).toNat

end

end A016181.P672401447385976686

namespace A016181

/-- `A102752(Δ[A000292(n+8)]-n+2*n+1)` -/
def P672401447385976686.Spec : Prop :=
  ∀ n, P672401447385976686.a n = A016181 n

end A016181

/-!
# A016182: Inverse of 2173rd cyclotomic polynomial.

The programs for A016182, there is no canonical definition to state claims against.
-/

/-! ## A016182.P6771217474454747243

`A015970((A043091(n)+n-2)%A177859(n+1))`
-/

namespace A016182.P6771217474454747243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (Int.tmod (A043091 n + ((n : ℤ) - 2)) (A177859 (n + 1))).toNat

end

end A016182.P6771217474454747243

/-! ## A016182.P4484417301043151076

`A015280(n-A181834(n+4))`
-/

namespace A016182.P4484417301043151076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015280 ((n : ℤ) - A181834 (n + 4)).toNat

end

end A016182.P4484417301043151076

/-! ## A016182.P13429625074636198322

`A015546(n)^A280542(A394447(n))`
-/

namespace A016182.P13429625074636198322
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015546 n : ℚ) ^ (A280542 (A394447 n).toNat : ℤ)

end

end A016182.P13429625074636198322

/-! ## A016182.P7790002976240268088

`2-floor((A032556(n+1)+4)/5)`
-/

namespace A016182.P7790002976240268088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ⌊(A032556 (n + 1) + 4 : ℚ) / 5⌋

end

end A016182.P7790002976240268088

/-! ## A016182.P7775359242797666909

`2-A000034(A105360(n+5))`
-/

namespace A016182.P7775359242797666909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000034 (A105360 (n + 5)).toNat

end

end A016182.P7775359242797666909

/-! ## A016182.P3172966296846946639

`A000034(A105360(5+n))%2`
-/

namespace A016182.P3172966296846946639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000034 (A105360 (5 + n)).toNat) 2

end

end A016182.P3172966296846946639

/-! ## A016182.P10090120960715557915

`A175860(floor(sqrt(A169866(1+n))))`
-/

namespace A016182.P10090120960715557915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175860 (Int.sqrt (A169866 (1 + n))).toNat

end

end A016182.P10090120960715557915

/-! ## A016182.P4338665616291224246

`∑[A014562(∑[A140446(n+1)])]`
-/

namespace A016182.P4338665616291224246
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140446 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014562 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016182.P4338665616291224246

/-! ## A016182.P7353975544267289593

`A294934(row(row(A095273(n+1))))`
-/

namespace A016182.P7353975544267289593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294934 (SequenceMachineLib.triRow (SequenceMachineLib.triRow (A095273 (n + 1)).toNat))

end

end A016182.P7353975544267289593

/-! ## A016182.P6403180767906259641

`A010052(C(A268708(2*n+1), 17))`
-/

namespace A016182.P6403180767906259641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (Nat.choose (A268708 (2 * n + 1)).toNat 17)

end

end A016182.P6403180767906259641

/-!
# A016183: Expansion of g.f. 1/((1-7*x)*(1-11*x)).

The programs for A016183, the canonical program `A016183.P622619719106556234` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016183 has offset 0).

The definition of A016183 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+77x^2))` (program `A016183.P622619719106556234`, by `A016183.P622619719106556234.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016183.P622619719106556234

`ogf(1/(1-18x+77x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016183

/-- `ogf(1/(1-18x+77x^2))` -/
def P622619719106556234.Spec : Prop :=
  ∀ n, P622619719106556234.a n = A016183 n

theorem P622619719106556234.correct : P622619719106556234.Spec := by
  intro n
  simp only [A016183]

end A016183

/-! ## A016183.P6986817148517752649

`11*a(n-1)+7^n` with `a(0)=1`
-/

namespace A016183.P6986817148517752649
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + 7 ^ n

end

end A016183.P6986817148517752649

namespace A016183

/-- `11*a(n-1)+7^n` -/
def P6986817148517752649.Spec : Prop :=
  ∀ n, (P6986817148517752649.a n : ℤ) = A016183 n

/-- Found by the tactic `generating_function`. -/
theorem P6986817148517752649.correct : P6986817148517752649.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016183, Nat.add_sub_cancel, A016183.P6986817148517752649.a, A016183.P622619719106556234.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016183

/-! ## A016183.P1343213564027291674

`(11^(n+1)-7^(n+1))/4`
-/

namespace A016183.P1343213564027291674
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (7 ^ (n + 1) : ℤ) : ℚ) / 4

end

end A016183.P1343213564027291674

namespace A016183

/-- `(11^(n+1)-7^(n+1))/4` -/
def P1343213564027291674.Spec : Prop :=
  ∀ n, P1343213564027291674.a n = (A016183 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1343213564027291674.correct : P1343213564027291674.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016183, Nat.add_sub_cancel, A016183.P1343213564027291674.a, A016183.P622619719106556234.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016183

/-! ## A016183.P5566440689464991453

`7^n+lcm(11, a(n-1))` with `a(0)=1`
-/

namespace A016183.P5566440689464991453
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  7 ^ n + Nat.lcm 11 (a (n - 1))

end

end A016183.P5566440689464991453

namespace A016183

/-- `7^n+lcm(11, a(n-1))` -/
def P5566440689464991453.Spec : Prop :=
  ∀ n, (P5566440689464991453.a n : ℤ) = A016183 n

end A016183

/-! ## A016183.P12933889943668499935

`Δ[18*a(n-1)-77*a(n-2)+1]` with `a(0)=0, a(1)=1, a(2)=19`
-/

namespace A016183.P12933889943668499935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 19] fun n f1 =>
  18 * f1 (n - 1) - 77 * f1 (n - 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016183.P12933889943668499935

namespace A016183

/-- `Δ[18*a(n-1)-77*a(n-2)+1]` -/
def P12933889943668499935.Spec : Prop :=
  ∀ n, P12933889943668499935.a n = A016183 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12933889943668499935.correct : P12933889943668499935.Spec := by
  sequence_tactic Tactics.keepers_merged [A016183] [A016183.P12933889943668499935.f1, A016183.P12933889943668499935.a, A016183.P622619719106556234.a] []

end A016183

/-! ## A016183.P15901430592058685518

`∑[Δ[A155662(n)]/4]`
-/

namespace A016183.P15901430592058685518
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155662 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016183.P15901430592058685518

namespace A016183

/-- `∑[Δ[A155662(n)]/4]` -/
def P15901430592058685518.Spec : Prop :=
  ∀ n, P15901430592058685518.a n = (A016183 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15901430592058685518.correct : P15901430592058685518.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016183] [A016183.P15901430592058685518.f2, A016183.P15901430592058685518.f1, A016183.P15901430592058685518.a, A016183.P622619719106556234.a] [A155662, A155662.P18208564133742314565.a]

end A016183

/-! ## A016183.P11279719050157440695

`a(n-1)+A000420(n)+5*2*a(n-1)` with `a(0)=1`
-/

namespace A016183.P11279719050157440695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A000420 n + 5 * (2 * a (n - 1)))

end

end A016183.P11279719050157440695

namespace A016183

/-- `a(n-1)+A000420(n)+5*2*a(n-1)` -/
def P11279719050157440695.Spec : Prop :=
  ∀ n, P11279719050157440695.a n = A016183 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11279719050157440695.correct : P11279719050157440695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016183] [A016183.P11279719050157440695.a, A016183.P622619719106556234.a] [A000420, A000420.P3695589171832359676.a]

end A016183

/-! ## A016183.P1729189831328655629

`2*A016146(n)-A016138(n)`
-/

namespace A016183.P1729189831328655629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016146 n - A016138 n

end

end A016183.P1729189831328655629

namespace A016183

/-- `2*A016146(n)-A016138(n)` -/
def P1729189831328655629.Spec : Prop :=
  ∀ n, P1729189831328655629.a n = A016183 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1729189831328655629.correct : P1729189831328655629.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016183, Nat.add_sub_cancel, A016183.P1729189831328655629.a, A016183.P622619719106556234.a, A016138, A016138.P16394303589190341108.a, A016146, A016146.P3732498993138726248.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -18, 77] [1, -10, 21] [1, -28, 278, -1148, 1617] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 33] [1, -14, 49] [1, -28, 278, -1148, 1617] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -10, 21] [1, -18, 77] [1, -28, 278, -1148, 1617] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016183

/-! ## A016183.P763881607839536138

`A398697(n+1)-A397937(n+1)`
-/

namespace A016183.P763881607839536138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398697 (n + 1) - A397937 (n + 1)

end

end A016183.P763881607839536138

namespace A016183

/-- `A398697(n+1)-A397937(n+1)` -/
def P763881607839536138.Spec : Prop :=
  ∀ n, P763881607839536138.a n = A016183 n

end A016183

/-!
# A016184: Expansion of 1/((1-7*x)*(1-12*x)).

The programs for A016184, the canonical program `A016184.P7537934679533340713` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016184 has offset 0).

The definition of A016184 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+84x^2))` (program `A016184.P7537934679533340713`, by `A016184.P7537934679533340713.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016184.P7537934679533340713

`ogf(1/(1-19x+84x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016184

/-- `ogf(1/(1-19x+84x^2))` -/
def P7537934679533340713.Spec : Prop :=
  ∀ n, P7537934679533340713.a n = A016184 n

theorem P7537934679533340713.correct : P7537934679533340713.Spec := by
  intro n
  simp only [A016184]

end A016184

/-! ## A016184.P11653724415668287470

`12*a(n-1)+7^n` with `a(0)=1`
-/

namespace A016184.P11653724415668287470
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + 7 ^ n

end

end A016184.P11653724415668287470

namespace A016184

/-- `12*a(n-1)+7^n` -/
def P11653724415668287470.Spec : Prop :=
  ∀ n, (P11653724415668287470.a n : ℤ) = A016184 n

/-- Found by the tactic `generating_function`. -/
theorem P11653724415668287470.correct : P11653724415668287470.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016184, Nat.add_sub_cancel, A016184.P11653724415668287470.a, A016184.P7537934679533340713.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016184

/-! ## A016184.P14774697566565257484

`(12^(n+1)-7^(n+1))/5`
-/

namespace A016184.P14774697566565257484
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 1) : ℤ) - (7 ^ (n + 1) : ℤ) : ℚ) / 5

end

end A016184.P14774697566565257484

namespace A016184

/-- `(12^(n+1)-7^(n+1))/5` -/
def P14774697566565257484.Spec : Prop :=
  ∀ n, P14774697566565257484.a n = (A016184 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14774697566565257484.correct : P14774697566565257484.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016184, Nat.add_sub_cancel, A016184.P14774697566565257484.a, A016184.P7537934679533340713.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016184

/-! ## A016184.P11376960208158890775

`lcm(7, a(n-1))+12^n` with `a(0)=1`
-/

namespace A016184.P11376960208158890775
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 7 (a (n - 1)) + 12 ^ n

end

end A016184.P11376960208158890775

namespace A016184

/-- `lcm(7, a(n-1))+12^n` -/
def P11376960208158890775.Spec : Prop :=
  ∀ n, (P11376960208158890775.a n : ℤ) = A016184 n

end A016184

/-! ## A016184.P11340230308316589657

`A024075(n)+xor(1, 12*a(n-1))` with `a(0)=1`
-/

namespace A016184.P11340230308316589657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024075 n + Int.xor 1 (12 * a (n - 1))

end

end A016184.P11340230308316589657

namespace A016184

/-- `A024075(n)+xor(1, 12*a(n-1))` -/
def P11340230308316589657.Spec : Prop :=
  ∀ n, P11340230308316589657.a n = A016184 n

end A016184

/-! ## A016184.P18444808099164378914

`2*A016136(n)-A016130(n)`
-/

namespace A016184.P18444808099164378914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A016136 n - A016130 n

end

end A016184.P18444808099164378914

namespace A016184

/-- `2*A016136(n)-A016130(n)` -/
def P18444808099164378914.Spec : Prop :=
  ∀ n, P18444808099164378914.a n = A016184 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18444808099164378914.correct : P18444808099164378914.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016184, Nat.add_sub_cancel, A016184.P18444808099164378914.a, A016184.P7537934679533340713.a, A016130, A016130.P3892296667253208942.a, A016136, A016136.P1139936891097867026.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -19, 84] [1, -9, 14] [1, -28, 269, -1022, 1176] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -14, 24] [1, -14, 49] [1, -28, 269, -1022, 1176] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, -9, 14] [1, -19, 84] [1, -28, 269, -1022, 1176] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016184

/-!
# A016185: a(n) = 9^n - 8^n.

The programs for A016185, the canonical program `A016185.P15454333231645791196` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016185 has offset 0).

The definition of A016185 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `9^n-8^n` (program `A016185.P15454333231645791196`, by `A016185.P15454333231645791196.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016185.P15454333231645791196

`9^n-8^n`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016185

/-- `9^n-8^n` -/
def P15454333231645791196.Spec : Prop :=
  ∀ n, P15454333231645791196.a n = A016185 n

theorem P15454333231645791196.correct : P15454333231645791196.Spec := by
  intro n
  simp only [A016185]

end A016185

/-! ## A016185.P14990199041379300932

`ogf(x/(1-17x+72x^2))`
-/

namespace A016185.P14990199041379300932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -17, 72] n

end

end A016185.P14990199041379300932

namespace A016185

/-- `ogf(x/(1-17x+72x^2))` -/
def P14990199041379300932.Spec : Prop :=
  ∀ n, P14990199041379300932.a n = A016185 n

/-- Found by the tactic `generating_function`. -/
theorem P14990199041379300932.correct : P14990199041379300932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016185, Nat.add_sub_cancel, A016185.P14990199041379300932.a, A016185.P15454333231645791196.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016185

/-! ## A016185.P1554743531971967551

`17*a(n-1)-72*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A016185.P1554743531971967551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  17 * a (n - 1) - 72 * a (n - 2)

end

end A016185.P1554743531971967551

namespace A016185

/-- `17*a(n-1)-72*a(n-2)` -/
def P1554743531971967551.Spec : Prop :=
  ∀ n, P1554743531971967551.a n = A016185 n

/-- Found by the tactic `recursion_induction`. -/
theorem P1554743531971967551.correct : P1554743531971967551.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016185, Nat.add_sub_cancel, A016185.P1554743531971967551.a, A016185.P15454333231645791196.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016185, Nat.add_sub_cancel, A016185.P1554743531971967551.a, A016185.P15454333231645791196.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016185

/-! ## A016185.P16398117409364395120

`abs(1-A155666(n))`
-/

namespace A016185.P16398117409364395120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A155666 n|

end

end A016185.P16398117409364395120

namespace A016185

/-- `abs(1-A155666(n))` -/
def P16398117409364395120.Spec : Prop :=
  ∀ n, P16398117409364395120.a n = A016185 n

end A016185

/-! ## A016185.P13926478530216858814

`abs(A001018(n)-A001019(n))`
-/

namespace A016185.P13926478530216858814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001018 n - A001019 n|

end

end A016185.P13926478530216858814

namespace A016185

/-- `abs(A001018(n)-A001019(n))` -/
def P13926478530216858814.Spec : Prop :=
  ∀ n, P13926478530216858814.a n = A016185 n

end A016185

/-! ## A016185.P9909170747629315504

`abs(A024089(n)-A024102(n))`
-/

namespace A016185.P9909170747629315504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024089 n - A024102 n|

end

end A016185.P9909170747629315504

namespace A016185

/-- `abs(A024089(n)-A024102(n))` -/
def P9909170747629315504.Spec : Prop :=
  ∀ n, P9909170747629315504.a n = A016185 n

end A016185

/-! ## A016185.P15562065392249761993

`abs(A062395(n)-A062396(n))`
-/

namespace A016185.P15562065392249761993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A062395 n - A062396 n|

end

end A016185.P15562065392249761993

namespace A016185

/-- `abs(A062395(n)-A062396(n))` -/
def P15562065392249761993.Spec : Prop :=
  ∀ n, P15562065392249761993.a n = A016185 n

end A016185

/-! ## A016185.P2569942550610766737

`abs(A074504(n)-A074505(n))`
-/

namespace A016185.P2569942550610766737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074504 n - A074505 n|

end

end A016185.P2569942550610766737

namespace A016185

/-- `abs(A074504(n)-A074505(n))` -/
def P2569942550610766737.Spec : Prop :=
  ∀ n, P2569942550610766737.a n = A016185 n

end A016185

/-! ## A016185.P17234258961176008911

`abs(A074514(n)-A074515(n))`
-/

namespace A016185.P17234258961176008911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074514 n - A074515 n|

end

end A016185.P17234258961176008911

namespace A016185

/-- `abs(A074514(n)-A074515(n))` -/
def P17234258961176008911.Spec : Prop :=
  ∀ n, P17234258961176008911.a n = A016185 n

end A016185

/-! ## A016185.P16986709043066587355

`abs(A074518(n)-A074519(n))`
-/

namespace A016185.P16986709043066587355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074518 n - A074519 n|

end

end A016185.P16986709043066587355

namespace A016185

/-- `abs(A074518(n)-A074519(n))` -/
def P16986709043066587355.Spec : Prop :=
  ∀ n, P16986709043066587355.a n = A016185 n

end A016185

/-! ## A016185.P18261045736403767094

`abs(A074535(n)-A074536(n))`
-/

namespace A016185.P18261045736403767094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074535 n - A074536 n|

end

end A016185.P18261045736403767094

namespace A016185

/-- `abs(A074535(n)-A074536(n))` -/
def P18261045736403767094.Spec : Prop :=
  ∀ n, P18261045736403767094.a n = A016185 n

end A016185

/-! ## A016185.P1472027600709958570

`abs(A074539(n)-A074540(n))`
-/

namespace A016185.P1472027600709958570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074539 n - A074540 n|

end

end A016185.P1472027600709958570

namespace A016185

/-- `abs(A074539(n)-A074540(n))` -/
def P1472027600709958570.Spec : Prop :=
  ∀ n, P1472027600709958570.a n = A016185 n

end A016185

/-! ## A016185.P3685632451055909857

`abs(A074542(n)-A074543(n))`
-/

namespace A016185.P3685632451055909857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074542 n - A074543 n|

end

end A016185.P3685632451055909857

namespace A016185

/-- `abs(A074542(n)-A074543(n))` -/
def P3685632451055909857.Spec : Prop :=
  ∀ n, P3685632451055909857.a n = A016185 n

end A016185

/-! ## A016185.P16935633485426569864

`abs(A074566(n)-A074567(n))`
-/

namespace A016185.P16935633485426569864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074566 n - A074567 n|

end

end A016185.P16935633485426569864

namespace A016185

/-- `abs(A074566(n)-A074567(n))` -/
def P16935633485426569864.Spec : Prop :=
  ∀ n, P16935633485426569864.a n = A016185 n

end A016185

/-! ## A016185.P5563317470553703193

`abs(A155635(n)-A155636(n))`
-/

namespace A016185.P5563317470553703193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155635 n - A155636 n|

end

end A016185.P5563317470553703193

namespace A016185

/-- `abs(A155635(n)-A155636(n))` -/
def P5563317470553703193.Spec : Prop :=
  ∀ n, P5563317470553703193.a n = A016185 n

end A016185

/-! ## A016185.P8817571247217109486

`abs(A155641(n)-A155642(n))`
-/

namespace A016185.P8817571247217109486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155641 n - A155642 n|

end

end A016185.P8817571247217109486

namespace A016185

/-- `abs(A155641(n)-A155642(n))` -/
def P8817571247217109486.Spec : Prop :=
  ∀ n, P8817571247217109486.a n = A016185 n

end A016185

/-! ## A016185.P16340044183256165493

`abs(A155646(n)-A155647(n))`
-/

namespace A016185.P16340044183256165493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155646 n - A155647 n|

end

end A016185.P16340044183256165493

namespace A016185

/-- `abs(A155646(n)-A155647(n))` -/
def P16340044183256165493.Spec : Prop :=
  ∀ n, P16340044183256165493.a n = A016185 n

end A016185

/-! ## A016185.P3325510379095654842

`abs(A155651(n)-A155652(n))`
-/

namespace A016185.P3325510379095654842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155651 n - A155652 n|

end

end A016185.P3325510379095654842

namespace A016185

/-- `abs(A155651(n)-A155652(n))` -/
def P3325510379095654842.Spec : Prop :=
  ∀ n, P3325510379095654842.a n = A016185 n

end A016185

/-! ## A016185.P16791938190247410296

`abs(A155655(n)-A155656(n))`
-/

namespace A016185.P16791938190247410296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155655 n - A155656 n|

end

end A016185.P16791938190247410296

namespace A016185

/-- `abs(A155655(n)-A155656(n))` -/
def P16791938190247410296.Spec : Prop :=
  ∀ n, P16791938190247410296.a n = A016185 n

end A016185

/-! ## A016185.P9258815827480279397

`abs(A155659(n)-A155660(n))`
-/

namespace A016185.P9258815827480279397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155659 n - A155660 n|

end

end A016185.P9258815827480279397

namespace A016185

/-- `abs(A155659(n)-A155660(n))` -/
def P9258815827480279397.Spec : Prop :=
  ∀ n, P9258815827480279397.a n = A016185 n

end A016185

/-!
# A016186: Expansion of 1/((1-8*x)*(1-10*x)).

The programs for A016186, the canonical program `A016186.P10502437946572276164` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016186 has offset 0).

The definition of A016186 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-18x+80x^2))` (program `A016186.P10502437946572276164`, by `A016186.P10502437946572276164.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016186.P10502437946572276164

`ogf(1/(1-18x+80x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016186

/-- `ogf(1/(1-18x+80x^2))` -/
def P10502437946572276164.Spec : Prop :=
  ∀ n, P10502437946572276164.a n = A016186 n

theorem P10502437946572276164.correct : P10502437946572276164.Spec := by
  intro n
  simp only [A016186]

end A016186

/-! ## A016186.P11069675427174903073

`5*10^n-4*8^n`
-/

namespace A016186.P11069675427174903073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * 10 ^ n : ℤ) - (4 * 8 ^ n : ℤ)

end

end A016186.P11069675427174903073

namespace A016186

/-- `5*10^n-4*8^n` -/
def P11069675427174903073.Spec : Prop :=
  ∀ n, P11069675427174903073.a n = A016186 n

/-- Found by the tactic `generating_function`. -/
theorem P11069675427174903073.correct : P11069675427174903073.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016186, Nat.add_sub_cancel, A016186.P11069675427174903073.a, A016186.P10502437946572276164.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016186

/-! ## A016186.P5338373224729647640

`18*a(n-1)-80*a(n-2)` with `a(0)=1, a(1)=18`
-/

namespace A016186.P5338373224729647640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 18] fun n a =>
  18 * a (n - 1) - 80 * a (n - 2)

end

end A016186.P5338373224729647640

namespace A016186

/-- `18*a(n-1)-80*a(n-2)` -/
def P5338373224729647640.Spec : Prop :=
  ∀ n, P5338373224729647640.a n = A016186 n

/-- Found by the tactic `generating_function`. -/
theorem P5338373224729647640.correct : P5338373224729647640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016186, Nat.add_sub_cancel, A016186.P5338373224729647640.a, A016186.P10502437946572276164.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016186

/-! ## A016186.P18233138972793519908

`A081203(n+1)`
-/

namespace A016186.P18233138972793519908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081203 (n + 1)

end

end A016186.P18233138972793519908

namespace A016186

/-- `A081203(n+1)` -/
def P18233138972793519908.Spec : Prop :=
  ∀ n, P18233138972793519908.a n = A016186 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18233138972793519908.correct : P18233138972793519908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016186, Nat.add_sub_cancel, A016186.P18233138972793519908.a, A016186.P10502437946572276164.a, A081203, A081203.P10701753157426835903.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -18, 80] [1] [1, -18, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016186

/-! ## A016186.P12127775281953594672

`∑[abs(Δ[A081203(n)])]`
-/

namespace A016186.P12127775281953594672
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081203 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016186.P12127775281953594672

namespace A016186

/-- `∑[abs(Δ[A081203(n)])]` -/
def P12127775281953594672.Spec : Prop :=
  ∀ n, P12127775281953594672.a n = A016186 n

end A016186

/-! ## A016186.P1331306797083929951

`A248343(n+1)/2`
-/

namespace A016186.P1331306797083929951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A248343 (n + 1) : ℚ) / 2

end

end A016186.P1331306797083929951

namespace A016186

/-- `A248343(n+1)/2` -/
def P1331306797083929951.Spec : Prop :=
  ∀ n, P1331306797083929951.a n = (A016186 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P1331306797083929951.correct : P1331306797083929951.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016186, Nat.add_sub_cancel, A016186.P1331306797083929951.a, A016186.P10502437946572276164.a, A248343, A248343.P14688977293311773913.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -18, 80] [1] [1, -18, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016186

/-! ## A016186.P3390981173085751988

`record[A081203(abs(1-n))]`
-/

namespace A016186.P3390981173085751988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081203 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016186.P3390981173085751988

namespace A016186

/-- `record[A081203(abs(1-n))]` -/
def P3390981173085751988.Spec : Prop :=
  ∀ n, P3390981173085751988.a n = A016186 n

end A016186

/-! ## A016186.P15728986646357919862

`floor(A155667(n+1)/2)`
-/

namespace A016186.P15728986646357919862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A155667 (n + 1) : ℚ) / 2⌋

end

end A016186.P15728986646357919862

namespace A016186

/-- `floor(A155667(n+1)/2)` -/
def P15728986646357919862.Spec : Prop :=
  ∀ n, P15728986646357919862.a n = A016186 n

end A016186

/-! ## A016186.P5461082662820978587

`∑[A257285(n)]*2^n`
-/

namespace A016186.P5461082662820978587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257285 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (2 ^ n : ℤ)

end

end A016186.P5461082662820978587

namespace A016186

/-- `∑[A257285(n)]*2^n` -/
def P5461082662820978587.Spec : Prop :=
  ∀ n, P5461082662820978587.a n = A016186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5461082662820978587.correct : P5461082662820978587.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016186] [A016186.P5461082662820978587.f1, A016186.P5461082662820978587.a, A016186.P10502437946572276164.a] [A257285, A257285.P2550582451569983230.a]

end A016186

/-! ## A016186.P4403253511702128857

`abs(A011557(n)+8*a(n-1))` with `a(0)=1`
-/

namespace A016186.P4403253511702128857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A011557 n + 8 * a (n - 1)|

end

end A016186.P4403253511702128857

namespace A016186

/-- `abs(A011557(n)+8*a(n-1))` -/
def P4403253511702128857.Spec : Prop :=
  ∀ n, P4403253511702128857.a n = A016186 n

end A016186

/-! ## A016186.P17737223895467684901

`A000079(n)*A005060(n+1)`
-/

namespace A016186.P17737223895467684901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A005060 (n + 1)

end

end A016186.P17737223895467684901

namespace A016186

/-- `A000079(n)*A005060(n+1)` -/
def P17737223895467684901.Spec : Prop :=
  ∀ n, P17737223895467684901.a n = A016186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17737223895467684901.correct : P17737223895467684901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016186] [A016186.P17737223895467684901.a, A016186.P10502437946572276164.a] [A000079, A000079.P10855139691139572931.a, A005060, A005060.P7488201636543484447.a]

end A016186

/-! ## A016186.P1801573740308464646

`A005060(n+1)*A011782(n+1)`
-/

namespace A016186.P1801573740308464646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 (n + 1) * A011782 (n + 1)

end

end A016186.P1801573740308464646

namespace A016186

/-- `A005060(n+1)*A011782(n+1)` -/
def P1801573740308464646.Spec : Prop :=
  ∀ n, P1801573740308464646.a n = A016186 n

end A016186

/-! ## A016186.P7297408045377918787

`(A054401(n+1)+1)*A000079(n)`
-/

namespace A016186.P7297408045377918787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054401 (n + 1) + 1) * A000079 n

end

end A016186.P7297408045377918787

namespace A016186

/-- `(A054401(n+1)+1)*A000079(n)` -/
def P7297408045377918787.Spec : Prop :=
  ∀ n, P7297408045377918787.a n = A016186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7297408045377918787.correct : P7297408045377918787.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016186] [A016186.P7297408045377918787.a, A016186.P10502437946572276164.a] [A000079, A000079.P10855139691139572931.a, A054401, A054401.P516365639106465424.a]

end A016186

/-! ## A016186.P7782761289520283028

`A005060(n+1)*A131577(n+1)`
-/

namespace A016186.P7782761289520283028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005060 (n + 1) * A131577 (n + 1)

end

end A016186.P7782761289520283028

namespace A016186

/-- `A005060(n+1)*A131577(n+1)` -/
def P7782761289520283028.Spec : Prop :=
  ∀ n, P7782761289520283028.a n = A016186 n

end A016186

/-! ## A016186.P16386682648297065142

`(A054401(n+1)+1)*Δ[A000225(n)]`
-/

namespace A016186.P16386682648297065142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A054401 (n + 1) + 1) * (f1 (n + 1) - f1 n)

end

end A016186.P16386682648297065142

namespace A016186

/-- `(A054401(n+1)+1)*Δ[A000225(n)]` -/
def P16386682648297065142.Spec : Prop :=
  ∀ n, P16386682648297065142.a n = A016186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16386682648297065142.correct : P16386682648297065142.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016186] [A016186.P16386682648297065142.f1, A016186.P16386682648297065142.a, A016186.P10502437946572276164.a] [A000225, A000225.P6535533121115206393.a, A054401, A054401.P516365639106465424.a]

end A016186

/-! ## A016186.P7606479907932745332

`(A011557(n+1)-A001018(n+1))/2`
-/

namespace A016186.P7606479907932745332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011557 (n + 1) - A001018 (n + 1) : ℚ) / 2

end

end A016186.P7606479907932745332

namespace A016186

/-- `(A011557(n+1)-A001018(n+1))/2` -/
def P7606479907932745332.Spec : Prop :=
  ∀ n, P7606479907932745332.a n = (A016186 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7606479907932745332.correct : P7606479907932745332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016186] [A016186.P7606479907932745332.a, A016186.P10502437946572276164.a] [A001018, A001018.P5588564631493008987.a, A011557, A011557.P11220211478167790856.a]

end A016186

/-! ## A016186.P4090554522625741191

`(A024115(n+1)-A024089(n+1))/2`
-/

namespace A016186.P4090554522625741191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024115 (n + 1) - A024089 (n + 1) : ℚ) / 2

end

end A016186.P4090554522625741191

namespace A016186

/-- `(A024115(n+1)-A024089(n+1))/2` -/
def P4090554522625741191.Spec : Prop :=
  ∀ n, P4090554522625741191.a n = (A016186 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P4090554522625741191.correct : P4090554522625741191.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016186, Nat.add_sub_cancel, A016186.P4090554522625741191.a, A016186.P10502437946572276164.a, A024089, A024089.P6271714123966524924.a, A024115, A024115.P7224267279248567987.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -18, 80] [1] [1, -18, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016186

/-! ## A016186.P5145854818634991548

`(A155601(n+1)-A155599(n+1))/2`
-/

namespace A016186.P5145854818634991548
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A155601 (n + 1) - A155599 (n + 1) : ℚ) / 2

end

end A016186.P5145854818634991548

namespace A016186

/-- `(A155601(n+1)-A155599(n+1))/2` -/
def P5145854818634991548.Spec : Prop :=
  ∀ n, P5145854818634991548.a n = (A016186 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P5145854818634991548.correct : P5145854818634991548.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016186, Nat.add_sub_cancel, A016186.P5145854818634991548.a, A016186.P10502437946572276164.a, A155599, A155599.P14257603641218183126.a, A155601, A155601.P5202583027568048052.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1] [1, -18, 80] [1] [1, -18, 80] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016186

/-! ## A016186.P11684399754304241017

`(A000351(n+1)-A000302(n+1))*A000079(n)`
-/

namespace A016186.P11684399754304241017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000351 (n + 1) - A000302 (n + 1)) * A000079 n

end

end A016186.P11684399754304241017

namespace A016186

/-- `(A000351(n+1)-A000302(n+1))*A000079(n)` -/
def P11684399754304241017.Spec : Prop :=
  ∀ n, P11684399754304241017.a n = A016186 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11684399754304241017.correct : P11684399754304241017.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016186] [A016186.P11684399754304241017.a, A016186.P10502437946572276164.a] [A000079, A000079.P10855139691139572931.a, A000302, A000302.P5166485833484575275.a, A000351, A000351.P3157381177678935815.a]

end A016186

/-!
# A016187: Expansion of 1/((1-8*x)*(1-11*x)).

The programs for A016187, the canonical program `A016187.P14001934905028497990` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016187 has offset 0).

The definition of A016187 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-19x+88x^2))` (program `A016187.P14001934905028497990`, by `A016187.P14001934905028497990.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016187.P14001934905028497990

`ogf(1/(1-19x+88x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016187

/-- `ogf(1/(1-19x+88x^2))` -/
def P14001934905028497990.Spec : Prop :=
  ∀ n, P14001934905028497990.a n = A016187 n

theorem P14001934905028497990.correct : P14001934905028497990.Spec := by
  intro n
  simp only [A016187]

end A016187

/-! ## A016187.P11001811723133386944

`11*a(n-1)+8^n` with `a(0)=1`
-/

namespace A016187.P11001811723133386944
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + 8 ^ n

end

end A016187.P11001811723133386944

namespace A016187

/-- `11*a(n-1)+8^n` -/
def P11001811723133386944.Spec : Prop :=
  ∀ n, (P11001811723133386944.a n : ℤ) = A016187 n

/-- Found by the tactic `generating_function`. -/
theorem P11001811723133386944.correct : P11001811723133386944.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016187, Nat.add_sub_cancel, A016187.P11001811723133386944.a, A016187.P14001934905028497990.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016187

/-! ## A016187.P11871065456752845932

`(11^(n+1)-8^(n+1))/3`
-/

namespace A016187.P11871065456752845932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (8 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016187.P11871065456752845932

namespace A016187

/-- `(11^(n+1)-8^(n+1))/3` -/
def P11871065456752845932.Spec : Prop :=
  ∀ n, P11871065456752845932.a n = (A016187 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P11871065456752845932.correct : P11871065456752845932.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016187, Nat.add_sub_cancel, A016187.P11871065456752845932.a, A016187.P14001934905028497990.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016187

/-! ## A016187.P7703712537434477585

`lcm(11, a(n-1))+8^n` with `a(0)=1`
-/

namespace A016187.P7703712537434477585
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lcm 11 (a (n - 1)) + 8 ^ n

end

end A016187.P7703712537434477585

namespace A016187

/-- `lcm(11, a(n-1))+8^n` -/
def P7703712537434477585.Spec : Prop :=
  ∀ n, (P7703712537434477585.a n : ℤ) = A016187 n

end A016187

/-!
# A016188: Expansion of 1/((1-8*x)*(1-12*x)).

The programs for A016188, the canonical program `A016188.P7165968794941986801` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016188 has offset 0).

The definition of A016188 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+96x^2))` (program `A016188.P7165968794941986801`, by `A016188.P7165968794941986801.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016188.P7165968794941986801

`ogf(1/(1-20x+96x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016188

/-- `ogf(1/(1-20x+96x^2))` -/
def P7165968794941986801.Spec : Prop :=
  ∀ n, P7165968794941986801.a n = A016188 n

theorem P7165968794941986801.correct : P7165968794941986801.Spec := by
  intro n
  simp only [A016188]

end A016188

/-! ## A016188.P11987215803781121672

`3*12^n-2*8^n`
-/

namespace A016188.P11987215803781121672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * 12 ^ n : ℤ) - (2 * 8 ^ n : ℤ)

end

end A016188.P11987215803781121672

namespace A016188

/-- `3*12^n-2*8^n` -/
def P11987215803781121672.Spec : Prop :=
  ∀ n, P11987215803781121672.a n = A016188 n

/-- Found by the tactic `generating_function`. -/
theorem P11987215803781121672.correct : P11987215803781121672.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016188, Nat.add_sub_cancel, A016188.P11987215803781121672.a, A016188.P7165968794941986801.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016188

/-! ## A016188.P10657051963794622430

`20*a(n-1)-96*a(n-2)` with `a(0)=1, a(1)=20`
-/

namespace A016188.P10657051963794622430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 20] fun n a =>
  20 * a (n - 1) - 96 * a (n - 2)

end

end A016188.P10657051963794622430

namespace A016188

/-- `20*a(n-1)-96*a(n-2)` -/
def P10657051963794622430.Spec : Prop :=
  ∀ n, P10657051963794622430.a n = A016188 n

/-- Found by the tactic `generating_function`. -/
theorem P10657051963794622430.correct : P10657051963794622430.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016188, Nat.add_sub_cancel, A016188.P10657051963794622430.a, A016188.P7165968794941986801.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016188

/-! ## A016188.P11858060939264676086

`2^n*A016149(n)`
-/

namespace A016188.P11858060939264676086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A016149 n

end

end A016188.P11858060939264676086

namespace A016188

/-- `2^n*A016149(n)` -/
def P11858060939264676086.Spec : Prop :=
  ∀ n, P11858060939264676086.a n = A016188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11858060939264676086.correct : P11858060939264676086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016188] [A016188.P11858060939264676086.a, A016188.P7165968794941986801.a] [A016149, A016149.P6860525270807941389.a]

end A016188

/-! ## A016188.P16850547119615368495

`4^n*∑[A027649(n)]`
-/

namespace A016188.P16850547119615368495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016188.P16850547119615368495

namespace A016188

/-- `4^n*∑[A027649(n)]` -/
def P16850547119615368495.Spec : Prop :=
  ∀ n, P16850547119615368495.a n = A016188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16850547119615368495.correct : P16850547119615368495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016188] [A016188.P16850547119615368495.f1, A016188.P16850547119615368495.a, A016188.P7165968794941986801.a] [A027649, A027649.P2434933350896167885.a]

end A016188

/-! ## A016188.P11266027244994728189

`2^n*A081199(n+1)`
-/

namespace A016188.P11266027244994728189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A081199 (n + 1)

end

end A016188.P11266027244994728189

namespace A016188

/-- `2^n*A081199(n+1)` -/
def P11266027244994728189.Spec : Prop :=
  ∀ n, P11266027244994728189.a n = A016188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11266027244994728189.correct : P11266027244994728189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016188] [A016188.P11266027244994728189.a, A016188.P7165968794941986801.a] [A081199, A081199.P13504535584202629676.a]

end A016188

/-! ## A016188.P14003756420682527451

`4^n*A001047(n+1)`
-/

namespace A016188.P14003756420682527451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 ^ n : ℤ) * A001047 (n + 1)

end

end A016188.P14003756420682527451

namespace A016188

/-- `4^n*A001047(n+1)` -/
def P14003756420682527451.Spec : Prop :=
  ∀ n, P14003756420682527451.a n = A016188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14003756420682527451.correct : P14003756420682527451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016188] [A016188.P14003756420682527451.a, A016188.P7165968794941986801.a] [A001047, A001047.P13659031121335709313.a]

end A016188

/-! ## A016188.P12255839803507049057

`Δ[A134063(n+1)]*4^n`
-/

namespace A016188.P12255839803507049057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134063 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (4 ^ n : ℤ)

end

end A016188.P12255839803507049057

namespace A016188

/-- `Δ[A134063(n+1)]*4^n` -/
def P12255839803507049057.Spec : Prop :=
  ∀ n, P12255839803507049057.a n = A016188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12255839803507049057.correct : P12255839803507049057.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016188] [A016188.P12255839803507049057.f1, A016188.P12255839803507049057.a, A016188.P7165968794941986801.a] [A134063, A134063.P4682340820159510411.a]

end A016188

/-! ## A016188.P1557291772073231098

`lcm(A122803(n)², A016149(n))`
-/

namespace A016188.P1557291772073231098
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A122803 n ^ 2) (A016149 n)

end

end A016188.P1557291772073231098

namespace A016188

/-- `lcm(A122803(n)², A016149(n))` -/
def P1557291772073231098.Spec : Prop :=
  ∀ n, (P1557291772073231098.a n : ℤ) = A016188 n

end A016188

/-! ## A016188.P7550466519315560359

`∑[A027649(n)]*A000302(n)`
-/

namespace A016188.P7550466519315560359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000302 n

end

end A016188.P7550466519315560359

namespace A016188

/-- `∑[A027649(n)]*A000302(n)` -/
def P7550466519315560359.Spec : Prop :=
  ∀ n, P7550466519315560359.a n = A016188 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7550466519315560359.correct : P7550466519315560359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016188] [A016188.P7550466519315560359.f1, A016188.P7550466519315560359.a, A016188.P7165968794941986801.a] [A000302, A000302.P5166485833484575275.a, A027649, A027649.P2434933350896167885.a]

end A016188

/-!
# A016189: a(n) = 10^n - 9^n.

The programs for A016189, the canonical program `A016189.P6022811113108631722` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016189 has offset 0).

The definition of A016189 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10^n-9^n` (program `A016189.P6022811113108631722`, by `A016189.P6022811113108631722.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016189.P6022811113108631722

`10^n-9^n`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016189

/-- `10^n-9^n` -/
def P6022811113108631722.Spec : Prop :=
  ∀ n, P6022811113108631722.a n = A016189 n

theorem P6022811113108631722.correct : P6022811113108631722.Spec := by
  intro n
  simp only [A016189]

end A016189

/-! ## A016189.P8764137600468757601

`ogf(x/(1-19x+90x^2))`
-/

namespace A016189.P8764137600468757601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -19, 90] n

end

end A016189.P8764137600468757601

namespace A016189

/-- `ogf(x/(1-19x+90x^2))` -/
def P8764137600468757601.Spec : Prop :=
  ∀ n, P8764137600468757601.a n = A016189 n

/-- Found by the tactic `generating_function`. -/
theorem P8764137600468757601.correct : P8764137600468757601.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016189, Nat.add_sub_cancel, A016189.P8764137600468757601.a, A016189.P6022811113108631722.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016189

/-! ## A016189.P17343892776333898205

`19*a(n-1)-90*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A016189.P17343892776333898205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  19 * a (n - 1) - 90 * a (n - 2)

end

end A016189.P17343892776333898205

namespace A016189

/-- `19*a(n-1)-90*a(n-2)` -/
def P17343892776333898205.Spec : Prop :=
  ∀ n, P17343892776333898205.a n = A016189 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17343892776333898205.correct : P17343892776333898205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016189, Nat.add_sub_cancel, A016189.P17343892776333898205.a, A016189.P6022811113108631722.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016189, Nat.add_sub_cancel, A016189.P17343892776333898205.a, A016189.P6022811113108631722.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016189

/-! ## A016189.P4507045669119175159

`abs(1-A155671(n))`
-/

namespace A016189.P4507045669119175159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A155671 n|

end

end A016189.P4507045669119175159

namespace A016189

/-- `abs(1-A155671(n))` -/
def P4507045669119175159.Spec : Prop :=
  ∀ n, P4507045669119175159.a n = A016189 n

end A016189

/-! ## A016189.P5772743765135625986

`abs(A001019(n)-A011557(n))`
-/

namespace A016189.P5772743765135625986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001019 n - A011557 n|

end

end A016189.P5772743765135625986

namespace A016189

/-- `abs(A001019(n)-A011557(n))` -/
def P5772743765135625986.Spec : Prop :=
  ∀ n, P5772743765135625986.a n = A016189 n

end A016189

/-! ## A016189.P10540995758169832570

`abs(A024102(n)-A024115(n))`
-/

namespace A016189.P10540995758169832570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024102 n - A024115 n|

end

end A016189.P10540995758169832570

namespace A016189

/-- `abs(A024102(n)-A024115(n))` -/
def P10540995758169832570.Spec : Prop :=
  ∀ n, P10540995758169832570.a n = A016189 n

end A016189

/-! ## A016189.P1168268078140143943

`abs(A024105(n)-A024118(n))`
-/

namespace A016189.P1168268078140143943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024105 n - A024118 n|

end

end A016189.P1168268078140143943

namespace A016189

/-- `abs(A024105(n)-A024118(n))` -/
def P1168268078140143943.Spec : Prop :=
  ∀ n, P1168268078140143943.a n = A016189 n

end A016189

/-! ## A016189.P10864428790646018242

`abs(A155614(n)-A155615(n))`
-/

namespace A016189.P10864428790646018242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155614 n - A155615 n|

end

end A016189.P10864428790646018242

namespace A016189

/-- `abs(A155614(n)-A155615(n))` -/
def P10864428790646018242.Spec : Prop :=
  ∀ n, P10864428790646018242.a n = A016189 n

end A016189

/-! ## A016189.P1261541059873119577

`abs(A155642(n)-A155643(n))`
-/

namespace A016189.P1261541059873119577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155642 n - A155643 n|

end

end A016189.P1261541059873119577

namespace A016189

/-- `abs(A155642(n)-A155643(n))` -/
def P1261541059873119577.Spec : Prop :=
  ∀ n, P1261541059873119577.a n = A016189 n

end A016189

/-! ## A016189.P9551554557092998035

`abs(A155652(n)-A155653(n))`
-/

namespace A016189.P9551554557092998035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155652 n - A155653 n|

end

end A016189.P9551554557092998035

namespace A016189

/-- `abs(A155652(n)-A155653(n))` -/
def P9551554557092998035.Spec : Prop :=
  ∀ n, P9551554557092998035.a n = A016189 n

end A016189

/-! ## A016189.P6514082344827938170

`record[A286507(n)-A000244(n)]`
-/

namespace A016189.P6514082344827938170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286507 n - A000244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016189.P6514082344827938170

namespace A016189

/-- `record[A286507(n)-A000244(n)]` -/
def P6514082344827938170.Spec : Prop :=
  ∀ n, P6514082344827938170.a n = A016189 n

end A016189

/-! ## A016189.P12631674475953259856

`Δ[A217094(n)/9]`
-/

namespace A016189.P12631674475953259856
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217094 n : ℚ) / 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016189.P12631674475953259856

namespace A016189

/-- `Δ[A217094(n)/9]` -/
def P12631674475953259856.Spec : Prop :=
  ∀ n, P12631674475953259856.a n = (A016189 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12631674475953259856.correct : P12631674475953259856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016189] [A016189.P12631674475953259856.f1, A016189.P12631674475953259856.a, A016189.P6022811113108631722.a] [A217094, A217094.P11038775916532384985.a]

end A016189

/-! ## A016189.P555797101078285639

`A050720(2*(n+1))/9`
-/

namespace A016189.P555797101078285639
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050720 (2 * (n + 1)) : ℚ) / 9

end

end A016189.P555797101078285639

namespace A016189

/-- `A050720(2*(n+1))/9` -/
def P555797101078285639.Spec : Prop :=
  ∀ n, P555797101078285639.a n = (A016189 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P555797101078285639.correct : P555797101078285639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016189] [A016189.P555797101078285639.a, A016189.P6022811113108631722.a] [A050720, A050720.P2053884758720307842.a]

end A016189

/-! ## A016189.P66299371218284804

`abs(A062396(n)-A062397(n))`
-/

namespace A016189.P66299371218284804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A062396 n - A062397 n|

end

end A016189.P66299371218284804

namespace A016189

/-- `abs(A062396(n)-A062397(n))` -/
def P66299371218284804.Spec : Prop :=
  ∀ n, P66299371218284804.a n = A016189 n

end A016189

/-! ## A016189.P7390479888009979447

`abs(A155593(n)-A155594(n))`
-/

namespace A016189.P7390479888009979447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155593 n - A155594 n|

end

end A016189.P7390479888009979447

namespace A016189

/-- `abs(A155593(n)-A155594(n))` -/
def P7390479888009979447.Spec : Prop :=
  ∀ n, P7390479888009979447.a n = A016189 n

end A016189

/-! ## A016189.P5784721770348863948

`abs(A155607(n)-A155608(n))`
-/

namespace A016189.P5784721770348863948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155607 n - A155608 n|

end

end A016189.P5784721770348863948

namespace A016189

/-- `abs(A155607(n)-A155608(n))` -/
def P5784721770348863948.Spec : Prop :=
  ∀ n, P5784721770348863948.a n = A016189 n

end A016189

/-! ## A016189.P5980621406790412872

`abs(A155636(n)-A155637(n))`
-/

namespace A016189.P5980621406790412872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155636 n - A155637 n|

end

end A016189.P5980621406790412872

namespace A016189

/-- `abs(A155636(n)-A155637(n))` -/
def P5980621406790412872.Spec : Prop :=
  ∀ n, P5980621406790412872.a n = A016189 n

end A016189

/-! ## A016189.P5190094752261096596

`abs(A155647(n)-A155648(n))`
-/

namespace A016189.P5190094752261096596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155647 n - A155648 n|

end

end A016189.P5190094752261096596

namespace A016189

/-- `abs(A155647(n)-A155648(n))` -/
def P5190094752261096596.Spec : Prop :=
  ∀ n, P5190094752261096596.a n = A016189 n

end A016189

/-! ## A016189.P12548569113714534562

`abs(A155656(n)-A155657(n))`
-/

namespace A016189.P12548569113714534562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155656 n - A155657 n|

end

end A016189.P12548569113714534562

namespace A016189

/-- `abs(A155656(n)-A155657(n))` -/
def P12548569113714534562.Spec : Prop :=
  ∀ n, P12548569113714534562.a n = A016189 n

end A016189

/-!
# A016190: Expansion of 1/((1-9*x)*(1-11*x)).

The programs for A016190, the canonical program `A016190.P9198965646890380271` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016190 has offset 0).

The definition of A016190 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-20x+99x^2))` (program `A016190.P9198965646890380271`, by `A016190.P9198965646890380271.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016190.P9198965646890380271

`ogf(1/(1-20x+99x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016190

/-- `ogf(1/(1-20x+99x^2))` -/
def P9198965646890380271.Spec : Prop :=
  ∀ n, P9198965646890380271.a n = A016190 n

theorem P9198965646890380271.correct : P9198965646890380271.Spec := by
  intro n
  simp only [A016190]

end A016190

/-! ## A016190.P18065768570277983494

`11*a(n-1)+9^n` with `a(0)=1`
-/

namespace A016190.P18065768570277983494
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  11 * a (n - 1) + 9 ^ n

end

end A016190.P18065768570277983494

namespace A016190

/-- `11*a(n-1)+9^n` -/
def P18065768570277983494.Spec : Prop :=
  ∀ n, (P18065768570277983494.a n : ℤ) = A016190 n

/-- Found by the tactic `generating_function`. -/
theorem P18065768570277983494.correct : P18065768570277983494.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016190, Nat.add_sub_cancel, A016190.P18065768570277983494.a, A016190.P9198965646890380271.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016190

/-! ## A016190.P3923873619362987097

`(11^(n+1)-9^(n+1))/2`
-/

namespace A016190.P3923873619362987097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((11 ^ (n + 1) : ℤ) - (9 ^ (n + 1) : ℤ) : ℚ) / 2

end

end A016190.P3923873619362987097

namespace A016190

/-- `(11^(n+1)-9^(n+1))/2` -/
def P3923873619362987097.Spec : Prop :=
  ∀ n, P3923873619362987097.a n = (A016190 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P3923873619362987097.correct : P3923873619362987097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016190, Nat.add_sub_cancel, A016190.P3923873619362987097.a, A016190.P9198965646890380271.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016190

/-! ## A016190.P454529102693947345

`Δ[20*a(n-1)-99*a(n-2)+1]` with `a(0)=0, a(1)=1, a(2)=21`
-/

namespace A016190.P454529102693947345
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 21] fun n f1 =>
  20 * f1 (n - 1) - 99 * f1 (n - 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A016190.P454529102693947345

namespace A016190

/-- `Δ[20*a(n-1)-99*a(n-2)+1]` -/
def P454529102693947345.Spec : Prop :=
  ∀ n, P454529102693947345.a n = A016190 n

/-- Found by the tactic `keepers_merged`. -/
theorem P454529102693947345.correct : P454529102693947345.Spec := by
  sequence_tactic Tactics.keepers_merged [A016190] [A016190.P454529102693947345.f1, A016190.P454529102693947345.a, A016190.P9198965646890380271.a] []

end A016190

/-! ## A016190.P6693793115409470387

`A161999(2*n+3)`
-/

namespace A016190.P6693793115409470387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161999 (2 * n + 3)

end

end A016190.P6693793115409470387

namespace A016190

/-- `A161999(2*n+3)` -/
def P6693793115409470387.Spec : Prop :=
  ∀ n, P6693793115409470387.a n = A016190 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6693793115409470387.correct : P6693793115409470387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016190] [A016190.P6693793115409470387.a, A016190.P9198965646890380271.a] [A161999, A161999.P832693226404572067.a]

end A016190

/-! ## A016190.P13021502741639236822

`record[A161999(and(n, n+1)+3)]`
-/

namespace A016190.P13021502741639236822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161999 (Nat.land n (n + 1) + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016190.P13021502741639236822

namespace A016190

/-- `record[A161999(and(n, n+1)+3)]` -/
def P13021502741639236822.Spec : Prop :=
  ∀ n, P13021502741639236822.a n = A016190 n

end A016190

/-! ## A016190.P946940014398699922

`record[A161999(A004442(n+3))]`
-/

namespace A016190.P946940014398699922
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161999 (A004442 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A016190.P946940014398699922

namespace A016190

/-- `record[A161999(A004442(n+3))]` -/
def P946940014398699922.Spec : Prop :=
  ∀ n, P946940014398699922.a n = A016190 n

end A016190

/-! ## A016190.P917967989079076009

`A081192(n+1)-A001019(n+1)`
-/

namespace A016190.P917967989079076009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081192 (n + 1) - A001019 (n + 1)

end

end A016190.P917967989079076009

namespace A016190

/-- `A081192(n+1)-A001019(n+1)` -/
def P917967989079076009.Spec : Prop :=
  ∀ n, P917967989079076009.a n = A016190 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P917967989079076009.correct : P917967989079076009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016190] [A016190.P917967989079076009.a, A016190.P9198965646890380271.a] [A001019, A001019.P4632907595368420400.a, A081192, A081192.P15740551207536898250.a]

end A016190

/-! ## A016190.P15109046840499213757

`A001020(n+1)-A081192(n+1)`
-/

namespace A016190.P15109046840499213757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001020 (n + 1) - A081192 (n + 1)

end

end A016190.P15109046840499213757

namespace A016190

/-- `A001020(n+1)-A081192(n+1)` -/
def P15109046840499213757.Spec : Prop :=
  ∀ n, P15109046840499213757.a n = A016190 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15109046840499213757.correct : P15109046840499213757.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016190] [A016190.P15109046840499213757.a, A016190.P9198965646890380271.a] [A001020, A001020.P6110418391945528251.a, A081192, A081192.P15740551207536898250.a]

end A016190

/-!
# A016191: Expansion of g.f. 1/((1-9*x)*(1-12*x)).

The programs for A016191, the canonical program `A016191.P257375239609437461` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016191 has offset 0).

The definition of A016191 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-21x+108x^2))` (program `A016191.P257375239609437461`, by `A016191.P257375239609437461.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016191.P257375239609437461

`ogf(1/(1-21x+108x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016191

/-- `ogf(1/(1-21x+108x^2))` -/
def P257375239609437461.Spec : Prop :=
  ∀ n, P257375239609437461.a n = A016191 n

theorem P257375239609437461.correct : P257375239609437461.Spec := by
  intro n
  simp only [A016191]

end A016191

/-! ## A016191.P11087920460936311115

`12*a(n-1)+9^n` with `a(0)=1`
-/

namespace A016191.P11087920460936311115
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  12 * a (n - 1) + 9 ^ n

end

end A016191.P11087920460936311115

namespace A016191

/-- `12*a(n-1)+9^n` -/
def P11087920460936311115.Spec : Prop :=
  ∀ n, (P11087920460936311115.a n : ℤ) = A016191 n

/-- Found by the tactic `generating_function`. -/
theorem P11087920460936311115.correct : P11087920460936311115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016191, Nat.add_sub_cancel, A016191.P11087920460936311115.a, A016191.P257375239609437461.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016191

/-! ## A016191.P9864055057855158330

`(12^(n+1)-9^(n+1))/3`
-/

namespace A016191.P9864055057855158330
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((12 ^ (n + 1) : ℤ) - (9 ^ (n + 1) : ℤ) : ℚ) / 3

end

end A016191.P9864055057855158330

namespace A016191

/-- `(12^(n+1)-9^(n+1))/3` -/
def P9864055057855158330.Spec : Prop :=
  ∀ n, P9864055057855158330.a n = (A016191 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9864055057855158330.correct : P9864055057855158330.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016191, Nat.add_sub_cancel, A016191.P9864055057855158330.a, A016191.P257375239609437461.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016191

/-! ## A016191.P1783052194727039464

`3^n*A005061(n+1)`
-/

namespace A016191.P1783052194727039464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A005061 (n + 1)

end

end A016191.P1783052194727039464

namespace A016191

/-- `3^n*A005061(n+1)` -/
def P1783052194727039464.Spec : Prop :=
  ∀ n, P1783052194727039464.a n = A016191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1783052194727039464.correct : P1783052194727039464.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016191] [A016191.P1783052194727039464.a, A016191.P257375239609437461.a] [A005061, A005061.P16496871994776631977.a]

end A016191

/-! ## A016191.P9168112331094999770

`A024101(n)+xor(1, 12*a(n-1))` with `a(0)=1`
-/

namespace A016191.P9168112331094999770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A024101 n + Int.xor 1 (12 * a (n - 1))

end

end A016191.P9168112331094999770

namespace A016191

/-- `A024101(n)+xor(1, 12*a(n-1))` -/
def P9168112331094999770.Spec : Prop :=
  ∀ n, P9168112331094999770.a n = A016191 n

end A016191

/-! ## A016191.P9520846325200525901

`lcm(∑[A255463(n)], A000244(n))`
-/

namespace A016191.P9520846325200525901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A000244 n)

end

end A016191.P9520846325200525901

namespace A016191

/-- `lcm(∑[A255463(n)], A000244(n))` -/
def P9520846325200525901.Spec : Prop :=
  ∀ n, (P9520846325200525901.a n : ℤ) = A016191 n

end A016191

/-! ## A016191.P10861394699908833506

`A005061(n+1)*A083658(2*n)`
-/

namespace A016191.P10861394699908833506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A083658 (2 * n)

end

end A016191.P10861394699908833506

namespace A016191

/-- `A005061(n+1)*A083658(2*n)` -/
def P10861394699908833506.Spec : Prop :=
  ∀ n, P10861394699908833506.a n = A016191 n

end A016191

/-! ## A016191.P5154138719787494437

`A005061(n+1)*A108411(2*n)`
-/

namespace A016191.P5154138719787494437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A108411 (2 * n)

end

end A016191.P5154138719787494437

namespace A016191

/-- `A005061(n+1)*A108411(2*n)` -/
def P5154138719787494437.Spec : Prop :=
  ∀ n, P5154138719787494437.a n = A016191 n

end A016191

/-! ## A016191.P5601684638375296842

`A005061(n+1)*A254006(2*n)`
-/

namespace A016191.P5601684638375296842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A254006 (2 * n)

end

end A016191.P5601684638375296842

namespace A016191

/-- `A005061(n+1)*A254006(2*n)` -/
def P5601684638375296842.Spec : Prop :=
  ∀ n, P5601684638375296842.a n = A016191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5601684638375296842.correct : P5601684638375296842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016191] [A016191.P5601684638375296842.a, A016191.P257375239609437461.a] [A005061, A005061.P16496871994776631977.a, A254006, A254006.P8582869198979241148.a]

end A016191

/-! ## A016191.P3391450954692387978

`(A099621(n+1)+A099621(n))*A000244(n)`
-/

namespace A016191.P3391450954692387978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A099621 (n + 1) + A099621 n) * A000244 n

end

end A016191.P3391450954692387978

namespace A016191

/-- `(A099621(n+1)+A099621(n))*A000244(n)` -/
def P3391450954692387978.Spec : Prop :=
  ∀ n, P3391450954692387978.a n = A016191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3391450954692387978.correct : P3391450954692387978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016191] [A016191.P3391450954692387978.a, A016191.P257375239609437461.a] [A000244, A000244.P17162167222172810417.a, A099621, A099621.P16145661402150636597.a]

end A016191

/-!
# A016192: Inverse of 2183rd cyclotomic polynomial.

The programs for A016192, there is no canonical definition to state claims against.
-/

/-! ## A016192.P14491514547160399998

`1-floor(∑[A086016(A354803(n+1))]/3)`
-/

namespace A016192.P14491514547160399998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086016 (A354803 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A016192.P14491514547160399998

/-! ## A016192.P6656764935267861276

`A015970(A140200(3+n)+5)`
-/

namespace A016192.P6656764935267861276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015970 (A140200 (3 + n) + 5).toNat

end

end A016192.P6656764935267861276

/-! ## A016192.P17915659558644207427

`∑[A011602(A001844(n))²]-n`
-/

namespace A016192.P17915659558644207427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011602 (A001844 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A016192.P17915659558644207427

/-! ## A016192.P9777036352661573949

`A016266(row(∑[A236674(n+1)]))`
-/

namespace A016192.P9777036352661573949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236674 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016266 (SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j).toNat)

end

end A016192.P9777036352661573949

/-! ## A016192.P1602974207135429627

`C(n, comp[A272382(xor(1, n+4))])`
-/

namespace A016192.P1602974207135429627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272382 (Nat.xor 1 (n + 4))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A016192.P1602974207135429627

/-! ## A016192.P8793438920849013490

`ceil((n-A077470(n+1))/98)+1`
-/

namespace A016192.P8793438920849013490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - A077470 (n + 1) : ℚ) / 98⌉ + 1

end

end A016192.P8793438920849013490

/-! ## A016192.P10351556630208602505

`round(ceil(sqrt(2*n+3)+n)/A367917(n+4))`
-/

namespace A016192.P10351556630208602505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((⌈Real.sqrt (2 * n + 3 : ℝ) + (n : ℝ)⌉ : ℚ) / (A367917 (n + 4) : ℚ))

end

end A016192.P10351556630208602505

/-! ## A016192.P278014423521894164

`A326499(C(A046693(n), 11))`
-/

namespace A016192.P278014423521894164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326499 (Nat.choose (A046693 n).toNat 11 + 51)

end

end A016192.P278014423521894164

/-! ## A016192.P11828486032906529552

`3-A055642(A375408(n+1))`
-/

namespace A016192.P11828486032906529552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A055642 (A375408 (n + 1)).toNat

end

end A016192.P11828486032906529552

/-! ## A016192.P1502905750200985345

`A286400(A022296(n+7)+1)`
-/

namespace A016192.P1502905750200985345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286400 (A022296 (n + 7) + 1).toNat

end

end A016192.P1502905750200985345

/-!
# A016193: Inverse of 2184th cyclotomic polynomial.

The programs for A016193, there is no canonical definition to state claims against.
-/

/-! ## A016193.P17954225173258096806

`A015101(A004525(n))`
-/

namespace A016193.P17954225173258096806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015101 (A004525 n).toNat

end

end A016193.P17954225173258096806

/-! ## A016193.P15203191741871622569

`A015101(gcd(n, ∑[n]))`
-/

namespace A016193.P15203191741871622569
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015101 (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A016193.P15203191741871622569

/-! ## A016193.P15374441050912430564

`A015647(A160079(n))`
-/

namespace A016193.P15374441050912430564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015647 (A160079 n).toNat

end

end A016193.P15374441050912430564

/-!
# A016194: Inverse of 2185th cyclotomic polynomial.

The programs for A016194, there is no canonical definition to state claims against.
-/

/-! ## A016194.P16733410512145247950

`A011647(A222228(n))^A004729(n)`
-/

namespace A016194.P16733410512145247950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011647 (A222228 n).toNat : ℚ) ^ (A004729 n : ℤ)

end

end A016194.P16733410512145247950

/-! ## A016194.P16667112884422329491

`A011647(A256577(n))`
-/

namespace A016194.P16667112884422329491
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011647 (A256577 n).toNat

end

end A016194.P16667112884422329491

/-!
# A016195: a(n) = 11^n - 10^n.

The programs for A016195, the canonical program `A016195.P8271494490478180578` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016195 has offset 0).

The definition of A016195 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11^n-10^n` (program `A016195.P8271494490478180578`, by `A016195.P8271494490478180578.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016195.P8271494490478180578

`11^n-10^n`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016195

/-- `11^n-10^n` -/
def P8271494490478180578.Spec : Prop :=
  ∀ n, P8271494490478180578.a n = A016195 n

theorem P8271494490478180578.correct : P8271494490478180578.Spec := by
  intro n
  simp only [A016195]

end A016195

/-! ## A016195.P212587222112113891

`ogf(x/(1-21x+110x^2))`
-/

namespace A016195.P212587222112113891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -21, 110] n

end

end A016195.P212587222112113891

namespace A016195

/-- `ogf(x/(1-21x+110x^2))` -/
def P212587222112113891.Spec : Prop :=
  ∀ n, P212587222112113891.a n = A016195 n

/-- Found by the tactic `generating_function`. -/
theorem P212587222112113891.correct : P212587222112113891.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016195, Nat.add_sub_cancel, A016195.P212587222112113891.a, A016195.P8271494490478180578.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016195

/-! ## A016195.P2263932223033614170

`21*a(n-1)-110*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A016195.P2263932223033614170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  21 * a (n - 1) - 110 * a (n - 2)

end

end A016195.P2263932223033614170

namespace A016195

/-- `21*a(n-1)-110*a(n-2)` -/
def P2263932223033614170.Spec : Prop :=
  ∀ n, P2263932223033614170.a n = A016195 n

/-- Found by the tactic `recursion_induction`. -/
theorem P2263932223033614170.correct : P2263932223033614170.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016195, Nat.add_sub_cancel, A016195.P2263932223033614170.a, A016195.P8271494490478180578.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016195, Nat.add_sub_cancel, A016195.P2263932223033614170.a, A016195.P8271494490478180578.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016195

/-! ## A016195.P14767817440790956146

`abs(1-A155674(n))`
-/

namespace A016195.P14767817440790956146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A155674 n|

end

end A016195.P14767817440790956146

namespace A016195

/-- `abs(1-A155674(n))` -/
def P14767817440790956146.Spec : Prop :=
  ∀ n, P14767817440790956146.a n = A016195 n

end A016195

/-! ## A016195.P13861567718654759563

`abs(A024115(n)-A024128(n))`
-/

namespace A016195.P13861567718654759563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024115 n - A024128 n|

end

end A016195.P13861567718654759563

namespace A016195

/-- `abs(A024115(n)-A024128(n))` -/
def P13861567718654759563.Spec : Prop :=
  ∀ n, P13861567718654759563.a n = A016195 n

end A016195

/-! ## A016195.P11813939932607017372

`abs(A024118(n)-A024131(n))`
-/

namespace A016195.P11813939932607017372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024118 n - A024131 n|

end

end A016195.P11813939932607017372

namespace A016195

/-- `abs(A024118(n)-A024131(n))` -/
def P11813939932607017372.Spec : Prop :=
  ∀ n, P11813939932607017372.a n = A016195 n

end A016195

/-! ## A016195.P10251577379716292240

`abs(A024119(n)-A024132(n))`
-/

namespace A016195.P10251577379716292240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024119 n - A024132 n|

end

end A016195.P10251577379716292240

namespace A016195

/-- `abs(A024119(n)-A024132(n))` -/
def P10251577379716292240.Spec : Prop :=
  ∀ n, P10251577379716292240.a n = A016195 n

end A016195

/-! ## A016195.P3450939646464594923

`abs(A155594(n)-A155595(n))`
-/

namespace A016195.P3450939646464594923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155594 n - A155595 n|

end

end A016195.P3450939646464594923

namespace A016195

/-- `abs(A155594(n)-A155595(n))` -/
def P3450939646464594923.Spec : Prop :=
  ∀ n, P3450939646464594923.a n = A016195 n

end A016195

/-! ## A016195.P6566649757593430788

`abs(A155601(n)-A155622(n))`
-/

namespace A016195.P6566649757593430788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155601 n - A155622 n|

end

end A016195.P6566649757593430788

namespace A016195

/-- `abs(A155601(n)-A155622(n))` -/
def P6566649757593430788.Spec : Prop :=
  ∀ n, P6566649757593430788.a n = A016195 n

end A016195

/-! ## A016195.P14983094533268517947

`abs(A155608(n)-A155623(n))`
-/

namespace A016195.P14983094533268517947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155608 n - A155623 n|

end

end A016195.P14983094533268517947

namespace A016195

/-- `abs(A155608(n)-A155623(n))` -/
def P14983094533268517947.Spec : Prop :=
  ∀ n, P14983094533268517947.a n = A016195 n

end A016195

/-!
# A016196: Expansion of 1/((1-10*x)*(1-12*x)).

The programs for A016196, the canonical program `A016196.P17568209083229454691` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016196 has offset 0).

The definition of A016196 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-22x+120x^2))` (program `A016196.P17568209083229454691`, by `A016196.P17568209083229454691.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016196.P17568209083229454691

`ogf(1/(1-22x+120x^2))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016196

/-- `ogf(1/(1-22x+120x^2))` -/
def P17568209083229454691.Spec : Prop :=
  ∀ n, P17568209083229454691.a n = A016196 n

theorem P17568209083229454691.correct : P17568209083229454691.Spec := by
  intro n
  simp only [A016196]

end A016196

/-! ## A016196.P9158668606139153897

`6*12^n-5*10^n`
-/

namespace A016196.P9158668606139153897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * 12 ^ n : ℤ) - (5 * 10 ^ n : ℤ)

end

end A016196.P9158668606139153897

namespace A016196

/-- `6*12^n-5*10^n` -/
def P9158668606139153897.Spec : Prop :=
  ∀ n, P9158668606139153897.a n = A016196 n

/-- Found by the tactic `generating_function`. -/
theorem P9158668606139153897.correct : P9158668606139153897.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016196, Nat.add_sub_cancel, A016196.P9158668606139153897.a, A016196.P17568209083229454691.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 2) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016196

/-! ## A016196.P4943071604199358453

`22*a(n-1)-120*a(n-2)` with `a(0)=1, a(1)=22`
-/

namespace A016196.P4943071604199358453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 22] fun n a =>
  22 * a (n - 1) - 120 * a (n - 2)

end

end A016196.P4943071604199358453

namespace A016196

/-- `22*a(n-1)-120*a(n-2)` -/
def P4943071604199358453.Spec : Prop :=
  ∀ n, P4943071604199358453.a n = A016196 n

/-- Found by the tactic `generating_function`. -/
theorem P4943071604199358453.correct : P4943071604199358453.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016196, Nat.add_sub_cancel, A016196.P4943071604199358453.a, A016196.P17568209083229454691.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016196

/-! ## A016196.P7133001511420318648

`2^n*∑[A257286(n)]`
-/

namespace A016196.P7133001511420318648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A016196.P7133001511420318648

namespace A016196

/-- `2^n*∑[A257286(n)]` -/
def P7133001511420318648.Spec : Prop :=
  ∀ n, P7133001511420318648.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7133001511420318648.correct : P7133001511420318648.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P7133001511420318648.f1, A016196.P7133001511420318648.a, A016196.P17568209083229454691.a] [A257286, A257286.P16793242784399166819.a]

end A016196

/-! ## A016196.P14378713598940485434

`2^n*A005062(n+1)`
-/

namespace A016196.P14378713598940485434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A005062 (n + 1)

end

end A016196.P14378713598940485434

namespace A016196

/-- `2^n*A005062(n+1)` -/
def P14378713598940485434.Spec : Prop :=
  ∀ n, P14378713598940485434.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14378713598940485434.correct : P14378713598940485434.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P14378713598940485434.a, A016196.P17568209083229454691.a] [A005062, A005062.P7032567066321491039.a]

end A016196

/-! ## A016196.P11981304032497784521

`∑[A257286(n)]*A000079(n)`
-/

namespace A016196.P11981304032497784521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257286 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000079 n

end

end A016196.P11981304032497784521

namespace A016196

/-- `∑[A257286(n)]*A000079(n)` -/
def P11981304032497784521.Spec : Prop :=
  ∀ n, P11981304032497784521.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11981304032497784521.correct : P11981304032497784521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P11981304032497784521.f1, A016196.P11981304032497784521.a, A016196.P17568209083229454691.a] [A000079, A000079.P10855139691139572931.a, A257286, A257286.P16793242784399166819.a]

end A016196

/-! ## A016196.P9790319796663260022

`∑[A257286(n)]*Δ[A000225(n)]`
-/

namespace A016196.P9790319796663260022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257286 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (f2 (n + 1) - f2 n)

end

end A016196.P9790319796663260022

namespace A016196

/-- `∑[A257286(n)]*Δ[A000225(n)]` -/
def P9790319796663260022.Spec : Prop :=
  ∀ n, P9790319796663260022.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9790319796663260022.correct : P9790319796663260022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P9790319796663260022.f1, A016196.P9790319796663260022.f2, A016196.P9790319796663260022.a, A016196.P17568209083229454691.a] [A000225, A000225.P6535533121115206393.a, A257286, A257286.P16793242784399166819.a]

end A016196

/-! ## A016196.P10141313866872334836

`floor(10*a(n-1)+A000079(n)*A000400(n))` with `a(0)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A016196.P10141313866872334836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  10 * a (n - 1) + A000079 n * A000400 n

end

end A016196.P10141313866872334836

namespace A016196

/-- `floor(10*a(n-1)+A000079(n)*A000400(n))` -/
def P10141313866872334836.Spec : Prop :=
  ∀ n, P10141313866872334836.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10141313866872334836.correct : P10141313866872334836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P10141313866872334836.a, A016196.P17568209083229454691.a] [A000079, A000079.P10855139691139572931.a, A000400, A000400.P10889281521385558416.a]

end A016196

/-! ## A016196.P7973037883126981609

`(A000400(n+1)-A000351(n+1))*A000079(n)`
-/

namespace A016196.P7973037883126981609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000400 (n + 1) - A000351 (n + 1)) * A000079 n

end

end A016196.P7973037883126981609

namespace A016196

/-- `(A000400(n+1)-A000351(n+1))*A000079(n)` -/
def P7973037883126981609.Spec : Prop :=
  ∀ n, P7973037883126981609.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7973037883126981609.correct : P7973037883126981609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P7973037883126981609.a, A016196.P17568209083229454691.a] [A000079, A000079.P10855139691139572931.a, A000351, A000351.P3157381177678935815.a, A000400, A000400.P10889281521385558416.a]

end A016196

/-! ## A016196.P14262976400756288129

`(A155597(n+1)-A155596(n+1))*A000079(n)`
-/

namespace A016196.P14262976400756288129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155597 (n + 1) - A155596 (n + 1)) * A000079 n

end

end A016196.P14262976400756288129

namespace A016196

/-- `(A155597(n+1)-A155596(n+1))*A000079(n)` -/
def P14262976400756288129.Spec : Prop :=
  ∀ n, P14262976400756288129.a n = A016196 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14262976400756288129.correct : P14262976400756288129.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016196] [A016196.P14262976400756288129.a, A016196.P17568209083229454691.a] [A000079, A000079.P10855139691139572931.a, A155596, A155596.P8688873619706975239.a, A155597, A155597.P8396953069529146360.a]

end A016196

/-!
# A016197: a(n) = 12^n - 11^n.

The programs for A016197, the canonical program `A016197.P3762851250638389126` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016197 has offset 0).

The definition of A016197 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12^n-11^n` (program `A016197.P3762851250638389126`, by `A016197.P3762851250638389126.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016197.P3762851250638389126

`12^n-11^n`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016197

/-- `12^n-11^n` -/
def P3762851250638389126.Spec : Prop :=
  ∀ n, P3762851250638389126.a n = A016197 n

theorem P3762851250638389126.correct : P3762851250638389126.Spec := by
  intro n
  simp only [A016197]

end A016197

/-! ## A016197.P5181537047180662923

`ogf(x/(1-23x+132x^2))`
-/

namespace A016197.P5181537047180662923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -23, 132] n

end

end A016197.P5181537047180662923

namespace A016197

/-- `ogf(x/(1-23x+132x^2))` -/
def P5181537047180662923.Spec : Prop :=
  ∀ n, P5181537047180662923.a n = A016197 n

/-- Found by the tactic `generating_function`. -/
theorem P5181537047180662923.correct : P5181537047180662923.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016197, Nat.add_sub_cancel, A016197.P5181537047180662923.a, A016197.P3762851250638389126.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016197

/-! ## A016197.P11409619572030417587

`23*a(n-1)-132*a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A016197.P11409619572030417587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  23 * a (n - 1) - 132 * a (n - 2)

end

end A016197.P11409619572030417587

namespace A016197

/-- `23*a(n-1)-132*a(n-2)` -/
def P11409619572030417587.Spec : Prop :=
  ∀ n, P11409619572030417587.a n = A016197 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11409619572030417587.correct : P11409619572030417587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A016197, Nat.add_sub_cancel, A016197.P11409619572030417587.a, A016197.P3762851250638389126.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A016197, Nat.add_sub_cancel, A016197.P11409619572030417587.a, A016197.P3762851250638389126.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A016197

/-! ## A016197.P15283056824910848072

`abs(A001020(n)-A001021(n))`
-/

namespace A016197.P15283056824910848072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001020 n - A001021 n|

end

end A016197.P15283056824910848072

namespace A016197

/-- `abs(A001020(n)-A001021(n))` -/
def P15283056824910848072.Spec : Prop :=
  ∀ n, P15283056824910848072.a n = A016197 n

end A016197

/-! ## A016197.P2810426818336255010

`abs(A024127(n)-A024140(n))`
-/

namespace A016197.P2810426818336255010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024127 n - A024140 n|

end

end A016197.P2810426818336255010

namespace A016197

/-- `abs(A024127(n)-A024140(n))` -/
def P2810426818336255010.Spec : Prop :=
  ∀ n, P2810426818336255010.a n = A016197 n

end A016197

/-! ## A016197.P12123607013289892225

`abs(A024128(n)-A024141(n))`
-/

namespace A016197.P12123607013289892225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024128 n - A024141 n|

end

end A016197.P12123607013289892225

namespace A016197

/-- `abs(A024128(n)-A024141(n))` -/
def P12123607013289892225.Spec : Prop :=
  ∀ n, P12123607013289892225.a n = A016197 n

end A016197

/-! ## A016197.P15751567631214372025

`abs(A024129(n)-A024142(n))`
-/

namespace A016197.P15751567631214372025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024129 n - A024142 n|

end

end A016197.P15751567631214372025

namespace A016197

/-- `abs(A024129(n)-A024142(n))` -/
def P15751567631214372025.Spec : Prop :=
  ∀ n, P15751567631214372025.a n = A016197 n

end A016197

/-! ## A016197.P17092572065580480941

`abs(A024130(n)-A024143(n))`
-/

namespace A016197.P17092572065580480941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024130 n - A024143 n|

end

end A016197.P17092572065580480941

namespace A016197

/-- `abs(A024130(n)-A024143(n))` -/
def P17092572065580480941.Spec : Prop :=
  ∀ n, P17092572065580480941.a n = A016197 n

end A016197

/-! ## A016197.P17012330533156357730

`abs(A024131(n)-A024144(n))`
-/

namespace A016197.P17012330533156357730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024131 n - A024144 n|

end

end A016197.P17012330533156357730

namespace A016197

/-- `abs(A024131(n)-A024144(n))` -/
def P17012330533156357730.Spec : Prop :=
  ∀ n, P17012330533156357730.a n = A016197 n

end A016197

/-! ## A016197.P14487959948723940754

`abs(A024132(n)-A024145(n))`
-/

namespace A016197.P14487959948723940754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024132 n - A024145 n|

end

end A016197.P14487959948723940754

namespace A016197

/-- `abs(A024132(n)-A024145(n))` -/
def P14487959948723940754.Spec : Prop :=
  ∀ n, P14487959948723940754.a n = A016197 n

end A016197

/-!
# A016198: Expansion of g.f. 1/((1-x)*(1-2*x)*(1-5*x)).

The programs for A016198, the canonical program `A016198.P4926417984542034305` is in `Seq.B000.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A016198 has offset 0).

The definition of A016198 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-8x+17x^2-10x^3))` (program `A016198.P4926417984542034305`, by `A016198.P4926417984542034305.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A016198.P4926417984542034305

`ogf(1/(1-8x+17x^2-10x^3))`

The canonical program, it is in `Seq.B000.C003`.
-/

namespace A016198

/-- `ogf(1/(1-8x+17x^2-10x^3))` -/
def P4926417984542034305.Spec : Prop :=
  ∀ n, P4926417984542034305.a n = A016198 n

theorem P4926417984542034305.correct : P4926417984542034305.Spec := by
  intro n
  simp only [A016198]

end A016198

/-! ## A016198.P16055918176478223726

`5*a(n-1)+2^(n+1)-1` with `a(0)=1`
-/

namespace A016198.P16055918176478223726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * a (n - 1) + (2 ^ (n + 1) : ℤ) - 1

end

end A016198.P16055918176478223726

namespace A016198

/-- `5*a(n-1)+2^(n+1)-1` -/
def P16055918176478223726.Spec : Prop :=
  ∀ n, P16055918176478223726.a n = A016198 n

/-- Found by the tactic `generating_function`. -/
theorem P16055918176478223726.correct : P16055918176478223726.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016198, Nat.add_sub_cancel, A016198.P16055918176478223726.a, A016198.P4926417984542034305.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A016198

/-! ## A016198.P17616084581205101378

`(25*5^n-16*2^n+3)/12`
-/

namespace A016198.P17616084581205101378
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((25 * 5 ^ n : ℤ) - (16 * 2 ^ n : ℤ) + 3 : ℚ) / 12

end

end A016198.P17616084581205101378

namespace A016198

/-- `(25*5^n-16*2^n+3)/12` -/
def P17616084581205101378.Spec : Prop :=
  ∀ n, P17616084581205101378.a n = (A016198 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17616084581205101378.correct : P17616084581205101378.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016198, Nat.add_sub_cancel, A016198.P17616084581205101378.a, A016198.P4926417984542034305.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A016198

/-! ## A016198.P17450449576922140060

`A016127(n+1)-A003463(n+2)`
-/

namespace A016198.P17450449576922140060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016127 (n + 1) - A003463 (n + 2)

end

end A016198.P17450449576922140060

namespace A016198

/-- `A016127(n+1)-A003463(n+2)` -/
def P17450449576922140060.Spec : Prop :=
  ∀ n, P17450449576922140060.a n = A016198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17450449576922140060.correct : P17450449576922140060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016198] [A016198.P17450449576922140060.a, A016198.P4926417984542034305.a] [A003463, A003463.P9179413395597355560.a, A016127, A016127.P11311616760606984199.a]

end A016198

/-! ## A016198.P13859450323532807229

`∑[ogf(1/(1-7x+10x^2))]`
-/

namespace A016198.P13859450323532807229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -7, 10] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016198.P13859450323532807229

namespace A016198

/-- `∑[ogf(1/(1-7x+10x^2))]` -/
def P13859450323532807229.Spec : Prop :=
  ∀ n, P13859450323532807229.a n = A016198 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13859450323532807229.correct : P13859450323532807229.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016198, Nat.add_sub_cancel, A016198.P13859450323532807229.f1, A016198.P13859450323532807229.a, A016198.P4926417984542034305.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -8, 17, -10] [1] [1, -8, 17, -10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -7, 10] [1] [1, -7, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016198

/-! ## A016198.P13734144345048630785

`∑[2^n+5*a(n-1)]` with `a(0)=1`
-/

namespace A016198.P13734144345048630785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 ^ n + 5 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016198.P13734144345048630785

namespace A016198

/-- `∑[2^n+5*a(n-1)]` -/
def P13734144345048630785.Spec : Prop :=
  ∀ n, (P13734144345048630785.a n : ℤ) = A016198 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13734144345048630785.correct : P13734144345048630785.Spec := by
  sequence_tactic Tactics.keepers_merged [A016198] [A016198.P13734144345048630785.f1, A016198.P13734144345048630785.a, A016198.P4926417984542034305.a] []

end A016198

/-! ## A016198.P12932876532732794663

`∑[2*a(n-1)]+5*a(n-1)` with `a(0)=1`
-/

namespace A016198.P12932876532732794663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 5 * a (n - 1)

end

end A016198.P12932876532732794663

namespace A016198

/-- `∑[2*a(n-1)]+5*a(n-1)` -/
def P12932876532732794663.Spec : Prop :=
  ∀ n, (P12932876532732794663.a n : ℤ) = A016198 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12932876532732794663.correct : P12932876532732794663.Spec := by
  sequence_tactic Tactics.keepers_merged [A016198] [A016198.P12932876532732794663.f1, A016198.P12932876532732794663.a, A016198.P4926417984542034305.a] []

end A016198

/-! ## A016198.P16632594196179816800

`a(n-1)+∑[5^n]+a(n-1)` with `a(0)=1`
-/

namespace A016198.P16632594196179816800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 ^ n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A016198.P16632594196179816800

namespace A016198

/-- `a(n-1)+∑[5^n]+a(n-1)` -/
def P16632594196179816800.Spec : Prop :=
  ∀ n, (P16632594196179816800.a n : ℤ) = A016198 n

/-- Found by the tactic `generating_function`. -/
theorem P16632594196179816800.correct : P16632594196179816800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016198, Nat.add_sub_cancel, A016198.P16632594196179816800.f1, A016198.P16632594196179816800.a, A016198.P4926417984542034305.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A016198

/-! ## A016198.P14890583636003760767

`∑[A016127(n)]`
-/

namespace A016198.P14890583636003760767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A016198.P14890583636003760767

namespace A016198

/-- `∑[A016127(n)]` -/
def P14890583636003760767.Spec : Prop :=
  ∀ n, P14890583636003760767.a n = A016198 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14890583636003760767.correct : P14890583636003760767.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A016198, Nat.add_sub_cancel, A016198.P14890583636003760767.f1, A016198.P14890583636003760767.a, A016198.P4926417984542034305.a, A016127, A016127.P11311616760606984199.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -8, 17, -10] [1] [1, -8, 17, -10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, -7, 10] [1] [1, -7, 10] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A016198

/-! ## A016198.P13487682833223020819

`A083421(n)+a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A016198.P13487682833223020819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  A083421 n + a (n - 2)

end

end A016198.P13487682833223020819

namespace A016198

/-- `A083421(n)+a(n-2)` -/
def P13487682833223020819.Spec : Prop :=
  ∀ n, P13487682833223020819.a n = A016198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13487682833223020819.correct : P13487682833223020819.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016198] [A016198.P13487682833223020819.a, A016198.P4926417984542034305.a] [A083421, A083421.P1399992890581231993.a]

end A016198

/-! ## A016198.P8335168317165281501

`2*a(n-1)+A104891(n)+1` with `a(0)=1`
-/

namespace A016198.P8335168317165281501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + (A104891 n + 1)

end

end A016198.P8335168317165281501

namespace A016198

/-- `2*a(n-1)+A104891(n)+1` -/
def P8335168317165281501.Spec : Prop :=
  ∀ n, P8335168317165281501.a n = A016198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8335168317165281501.correct : P8335168317165281501.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016198] [A016198.P8335168317165281501.a, A016198.P4926417984542034305.a] [A104891, A104891.P2863939410417364905.a]

end A016198

/-! ## A016198.P11101259720751191358

`A052955(2*n)+5*a(n-1)` with `a(0)=1`
-/

namespace A016198.P11101259720751191358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052955 (2 * n) + 5 * a (n - 1)

end

end A016198.P11101259720751191358

namespace A016198

/-- `A052955(2*n)+5*a(n-1)` -/
def P11101259720751191358.Spec : Prop :=
  ∀ n, P11101259720751191358.a n = A016198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11101259720751191358.correct : P11101259720751191358.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016198] [A016198.P11101259720751191358.a, A016198.P4926417984542034305.a] [A052955, A052955.P5313474801376957548.a]

end A016198

/-! ## A016198.P3726247063824884809

`A093953(n)-(a(n-1)+a(n-1))` with `a(0)=1`
-/

namespace A016198.P3726247063824884809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A093953 n - (a (n - 1) + a (n - 1))

end

end A016198.P3726247063824884809

namespace A016198

/-- `A093953(n)-(a(n-1)+a(n-1))` -/
def P3726247063824884809.Spec : Prop :=
  ∀ n, P3726247063824884809.a n = A016198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3726247063824884809.correct : P3726247063824884809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016198] [A016198.P3726247063824884809.a, A016198.P4926417984542034305.a] [A093953, A093953.P10061457739164183707.a]

end A016198

/-! ## A016198.P5292056702765917487

`A039302(n+1)-A005578(n+2)`
-/

namespace A016198.P5292056702765917487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039302 (n + 1) - A005578 (n + 2)

end

end A016198.P5292056702765917487

namespace A016198

/-- `A039302(n+1)-A005578(n+2)` -/
def P5292056702765917487.Spec : Prop :=
  ∀ n, P5292056702765917487.a n = A016198 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5292056702765917487.correct : P5292056702765917487.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A016198] [A016198.P5292056702765917487.a, A016198.P4926417984542034305.a] [A005578, A005578.P2291364383458398663.a, A039302, A039302.P18336168607247130194.a]

end A016198

/-! ## A016198.P5337137362460493451

`A033115(n+1)+A033115(n+1)-A000975(n+1)`
-/

namespace A016198.P5337137362460493451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033115 (n + 1) + (A033115 (n + 1) - A000975 (n + 1))

end

end A016198.P5337137362460493451

namespace A016198

/-- `A033115(n+1)+A033115(n+1)-A000975(n+1)` -/
def P5337137362460493451.Spec : Prop :=
  ∀ n, P5337137362460493451.a n = A016198 n

end A016198

/-!
# A016199: Inverse of 2190th cyclotomic polynomial.

The programs for A016199, there is no canonical definition to state claims against.
-/

/-! ## A016199.P16210508674588020092

`A015104(n)*A015111(A005811(n))`
-/

namespace A016199.P16210508674588020092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015104 n * A015111 (A005811 n).toNat

end

end A016199.P16210508674588020092

/-! ## A016199.P10923595160249860067

`A015348(A115728(n))*A016139(n)`
-/

namespace A016199.P10923595160249860067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015348 (A115728 n).toNat * A016139 n

end

end A016199.P10923595160249860067

/-! ## A016199.P15345033809089723232

`A015749(2*n)*A015760(A089851(n))`
-/

namespace A016199.P15345033809089723232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015749 (2 * n) * A015760 (A089851 n).toNat

end

end A016199.P15345033809089723232

/-! ## A016199.P2574731513154588269

`A015760(n)^A115728(n)*A015779(n)`
-/

namespace A016199.P2574731513154588269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015760 n : ℚ) ^ (A115728 n : ℤ) * (A015779 n : ℚ)

end

end A016199.P2574731513154588269

/-! ## A016199.P9932258287693049318

`A015918(n)^A115728(n)*A015779(n)`
-/

namespace A016199.P9932258287693049318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A015918 n : ℚ) ^ (A115728 n : ℤ) * (A015779 n : ℚ)

end

end A016199.P9932258287693049318

/-! ## A016199.P6633014561203917684

`A016168(n)^A115728(n)*A015779(n)`
-/

namespace A016199.P6633014561203917684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016168 n : ℚ) ^ (A115728 n : ℤ) * (A015779 n : ℚ)

end

end A016199.P6633014561203917684

/-! ## A016199.P7596312946773249602

`A016236(n)^A115728(n)*A015779(n)`
-/

namespace A016199.P7596312946773249602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016236 n : ℚ) ^ (A115728 n : ℤ) * (A015779 n : ℚ)

end

end A016199.P7596312946773249602

/-! ## A016199.P16863122873900463244

`A015779(n)*A015826(A087554(n+1))`
-/

namespace A016199.P16863122873900463244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015779 n * A015826 (A087554 (n + 1)).toNat

end

end A016199.P16863122873900463244

/-! ## A016199.P2803618233702799025

`A014560(floor((A228233(n+1)+1)/7)²)*A014579(n)`
-/

namespace A016199.P2803618233702799025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014560 (⌊(A228233 (n + 1) + 1 : ℚ) / 7⌋ ^ 2).toNat * A014579 n

end

end A016199.P2803618233702799025

