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
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C052
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C001
import Seq.B006.C002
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
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C015
import Seq.Opaque.C016
import Seq.Opaque.C017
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
# A390304: E.g.f. A(x) satisfies A(x) = exp( x/(1-x^2)^3 * A(x)^2 ).

The programs for A390304, there is no canonical definition to state claims against.
-/

/-! ## A390304.P17641106463330033903

`A028310(A390061(n))`
-/

namespace A390304.P17641106463330033903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A390061 n).toNat

end

end A390304.P17641106463330033903

/-!
# A390305: Numbers > 0 whose binary indices have strictly increasing first differences.

The programs for A390305, there is no canonical definition to state claims against.
-/

/-! ## A390305.P6272167925374945723

`∩[A335524(n+1), A114994(n)+1]`
-/

namespace A390305.P6272167925374945723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114994 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390305.P6272167925374945723

/-! ## A390305.P4550604573940582001

`A261226(A004736(n+3))+lt[n, A374684(2*n+1)²]`
-/

namespace A390305.P4550604573940582001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374684 (2 * n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261226 (A004736 (n + 3)).toNat + (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℤ)

end

end A390305.P4550604573940582001

/-!
# A390306: Numbers > 0 whose binary indices have strictly decreasing first differences.

The programs for A390306, there is no canonical definition to state claims against.
-/

/-! ## A390306.P16424948843152037542

`lt[A345770(A323505(n)), A345770(3*n+1)]`
-/

namespace A390306.P16424948843152037542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345770 (A323505 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345770 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390306.P16424948843152037542

/-! ## A390306.P6117693858496157361

`lt[A048881(A005187(n)), 1-A357624(2*n+1)]`
-/

namespace A390306.P6117693858496157361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (A005187 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A357624 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390306.P6117693858496157361

/-! ## A390306.P14786484722153742494

`lt[A346633(A346702(n)), 1-A357624(2*n+1)]`
-/

namespace A390306.P14786484722153742494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346633 (A346702 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A357624 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390306.P14786484722153742494

/-! ## A390306.P16522583655794119767

`record[A318950(n+1)+A181019(n+1)]`
-/

namespace A390306.P16522583655794119767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318950 (n + 1) + A181019 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390306.P16522583655794119767

/-! ## A390306.P3898839007056098121

`lt[A306286(n), A197354(A333939(3*n))]`
-/

namespace A390306.P3898839007056098121
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306286 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A197354 (A333939 (3 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390306.P3898839007056098121

/-!
# A390308: Irregular triangle read by rows where row n lists the first sums minus 1 of the 1-prepended prime indices of n.

The programs for A390308, there is no canonical definition to state claims against.
-/

/-! ## A390308.P18319391439143058783

`A005843(A112798(2+n))-A358169(n+2)`
-/

namespace A390308.P18319391439143058783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A112798 (2 + n)).toNat - A358169 (n + 2)

end

end A390308.P18319391439143058783

/-! ## A390308.P3869159610754726953

`A112798(n+2)+A112798(n+2)-A358169(n+2)`
-/

namespace A390308.P3869159610754726953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112798 (n + 2) + A112798 (n + 2) - A358169 (n + 2)

end

end A390308.P3869159610754726953

/-! ## A390308.P14885027236403903604

`A295659(A103297(n))+A112798(n+2)`
-/

namespace A390308.P14885027236403903604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295659 (A103297 n).toNat + A112798 (n + 2)

end

end A390308.P14885027236403903604

/-! ## A390308.P7531118098379603541

`A386586(A048993(n))+A112798(n+2)`
-/

namespace A390308.P7531118098379603541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386586 (A048993 n).toNat + A112798 (n + 2)

end

end A390308.P7531118098379603541

/-! ## A390308.P10721740166840226037

`A186745(A291883(n))+A112798(n+2)`
-/

namespace A390308.P10721740166840226037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186745 (A291883 n).toNat + A112798 (n + 2)

end

end A390308.P10721740166840226037

/-!
# A390309: Heinz number of first sums minus 1 of the 1-prepended prime indices of n.

The programs for A390309, there is no canonical definition to state claims against.
-/

/-! ## A390309.P12040369018715851074

`A020639(n+1)*A064989(A390449(n+1))`
-/

namespace A390309.P12040369018715851074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 1) * A064989 (A390449 (n + 1)).toNat

end

end A390309.P12040369018715851074

/-! ## A390309.P16639777372029222600

`A064989(A390449(2*(1+n)))`
-/

namespace A390309.P16639777372029222600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064989 (A390449 (2 * (1 + n))).toNat

end

end A390309.P16639777372029222600

/-! ## A390309.P17760566195550789519

`A253565(A333220(n+1)%A153663(n+1))`
-/

namespace A390309.P17760566195550789519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253565 (Int.tmod (A333220 (n + 1)) (A153663 (n + 1))).toNat

end

end A390309.P17760566195550789519

/-!
# A390310: a(n) = if(n mod 3 = 0, n/3, 4 * n + (-1)^(n mod 3)).

The programs for A390310, the canonical program `A390310.P263605750338287511` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390310 has offset 0).

The definition of A390310 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390310.P13296946652074306772

`ogf((3x+9x^2+x^3+9x^4+3x^5)/(1-2x^3+x^6))`
-/

namespace A390310.P13296946652074306772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 3, 9, 1, 9, 3] [1, 0, 0, -2, 0, 0, 1] n

end

end A390310.P13296946652074306772

namespace A390310

/-- `ogf((3x+9x^2+x^3+9x^4+3x^5)/(1-2x^3+x^6))` -/
def P13296946652074306772.Spec : Prop :=
  ∀ n, P13296946652074306772.a n = A390310 n

/-- Found by the tactic `generating_function`. -/
theorem P13296946652074306772.correct : P13296946652074306772.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390310, Nat.add_sub_cancel, A390310.P13296946652074306772.a, A390310.P263605750338287511.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A390310

/-! ## A390310.P263605750338287511

`2*a(n-3)-a(n-6)` with `a(0)=0, a(1)=3, a(2)=9, a(3)=1, a(4)=15, a(5)=21`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390310

/-- `2*a(n-3)-a(n-6)` -/
def P263605750338287511.Spec : Prop :=
  ∀ n, P263605750338287511.a n = A390310 n

theorem P263605750338287511.correct : P263605750338287511.Spec := by
  intro n
  simp only [A390310]

end A390310

/-! ## A390310.P17376319778544188471

`A001281(A006369(n))+abs(A102283(n))`
-/

namespace A390310.P17376319778544188471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A006369 n).toNat + |A102283 n|

end

end A390310.P17376319778544188471

namespace A390310

/-- `A001281(A006369(n))+abs(A102283(n))` -/
def P17376319778544188471.Spec : Prop :=
  ∀ n, P17376319778544188471.a n = A390310 n

end A390310

/-! ## A390310.P16674535663999246764

`A301686(A301686(3*n))%A310358(3*n)`
-/

namespace A390310.P16674535663999246764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A301686 (A301686 (3 * n)).toNat) (A310358 (3 * n))

end

end A390310.P16674535663999246764

namespace A390310

/-- `A301686(A301686(3*n))%A310358(3*n)` -/
def P16674535663999246764.Spec : Prop :=
  ∀ n, P16674535663999246764.a n = A390310 n

end A390310

/-!
# A390311: a(n) = n!*(4^(n+1) - 3^(n+1)).

The programs for A390311, the canonical program `A390311.P13234706816563629693` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390311 has offset 0).

The definition of A390311 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!*(4^(n+1)-3^(n+1))` (program `A390311.P13234706816563629693`, by `A390311.P13234706816563629693.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390311.P13234706816563629693

`n!*(4^(n+1)-3^(n+1))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390311

/-- `n!*(4^(n+1)-3^(n+1))` -/
def P13234706816563629693.Spec : Prop :=
  ∀ n, P13234706816563629693.a n = A390311 n

theorem P13234706816563629693.correct : P13234706816563629693.Spec := by
  intro n
  simp only [A390311]

end A390311

/-! ## A390311.P14844152374267754546

`∑{#}[n, C(n, #)*3^#*#!*4^(n-#)*(n-#)!]`
-/

namespace A390311.P14844152374267754546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k * 3 ^ k * Nat.factorial k : ℚ) * (4 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)

end

end A390311.P14844152374267754546

namespace A390311

/-- `∑{#}[n, C(n, #)*3^#*#!*4^(n-#)*(n-#)!]` -/
def P14844152374267754546.Spec : Prop :=
  ∀ n, P14844152374267754546.a n = (A390311 n : ℚ)

end A390311

/-! ## A390311.P1572837236066463216

`A005061(n+1)*n!`
-/

namespace A390311.P1572837236066463216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * (Nat.factorial n : ℤ)

end

end A390311.P1572837236066463216

namespace A390311

/-- `A005061(n+1)*n!` -/
def P1572837236066463216.Spec : Prop :=
  ∀ n, P1572837236066463216.a n = A390311 n

/-- Found by the tactic `unfold_references`. -/
theorem P1572837236066463216.correct : P1572837236066463216.Spec := by
  intro n
  simp only [A390311, Nat.add_sub_cancel, A390311.P1572837236066463216.a, A390311.P13234706816563629693.a, A005061, A005061.P16496871994776631977.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A390311

/-! ## A390311.P1954555863792283492

`∑[A255463(n)]*∑{#}[n, (-1)^#*(n-#)^n*C(n, #)]`
-/

namespace A390311.P1954555863792283492
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (∑ k ∈ Finset.range (f2 n + 1), (-1) ^ k * ((n : ℤ) - (k : ℤ)) ^ n * (Nat.choose n k : ℤ))

end

end A390311.P1954555863792283492

namespace A390311

/-- `∑[A255463(n)]*∑{#}[n, (-1)^#*(n-#)^n*C(n, #)]` -/
def P1954555863792283492.Spec : Prop :=
  ∀ n, P1954555863792283492.a n = A390311 n

end A390311

/-! ## A390311.P15566781785378600234

`∑[A255463(n)]*A000142(n)`
-/

namespace A390311.P15566781785378600234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A000142 n

end

end A390311.P15566781785378600234

namespace A390311

/-- `∑[A255463(n)]*A000142(n)` -/
def P15566781785378600234.Spec : Prop :=
  ∀ n, P15566781785378600234.a n = A390311 n

end A390311

/-! ## A390311.P12797169445839600570

`A000142(n)*A005061(n+1)`
-/

namespace A390311.P12797169445839600570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A005061 (n + 1)

end

end A390311.P12797169445839600570

namespace A390311

/-- `A000142(n)*A005061(n+1)` -/
def P12797169445839600570.Spec : Prop :=
  ∀ n, P12797169445839600570.a n = A390311 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12797169445839600570.correct : P12797169445839600570.Spec := by
  sequence_tactic Tactics.offset_window_closers [A390311] [A390311.P12797169445839600570.a, A390311.P13234706816563629693.a] []

end A390311

/-! ## A390311.P826598519723371865

`A000142(n)*A167762(2*(n+1))`
-/

namespace A390311.P826598519723371865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n * A167762 (2 * (n + 1))

end

end A390311.P826598519723371865

namespace A390311

/-- `A000142(n)*A167762(2*(n+1))` -/
def P826598519723371865.Spec : Prop :=
  ∀ n, P826598519723371865.a n = A390311 n

end A390311

/-! ## A390311.P18231213563876260053

`A005061(n+1)*A094638(A165007(2*n+5))`
-/

namespace A390311.P18231213563876260053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005061 (n + 1) * A094638 (A165007 (2 * n + 5)).toNat

end

end A390311.P18231213563876260053

namespace A390311

/-- `A005061(n+1)*A094638(A165007(2*n+5))` -/
def P18231213563876260053.Spec : Prop :=
  ∀ n, P18231213563876260053.a n = A390311 n

end A390311

/-!
# A390312: Numbers k such that sigma(k) has at least one prime factor larger than the largest prime factor of k.

The programs for A390312, the canonical program `A390312.P4179282321994300031` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390312 has offset 1).

The definition of A390312 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2588 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390312.P4179282321994300031

`lt[0, A336352(n+1)]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A390312

/-- `lt[0, A336352(n+1)]+1` -/
def P4179282321994300031.Spec : Prop :=
  ∀ n, (P4179282321994300031.a n : ℤ) = A390312 (n + 1)

theorem P4179282321994300031.correct : P4179282321994300031.Spec := by
  intro n
  simp only [A390312, Nat.add_sub_cancel]

end A390312

/-! ## A390312.P69245955051800736

`comp[A336353(n+1)-1]+1`
-/

namespace A390312.P69245955051800736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336353 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390312.P69245955051800736

namespace A390312

/-- `comp[A336353(n+1)-1]+1` -/
def P69245955051800736.Spec : Prop :=
  ∀ n, (P69245955051800736.a n : ℤ) = A390312 (n + 1)

end A390312

/-! ## A390312.P17194086333328113102

`lt[A006530(n+1), A071190(n+1)]+1`
-/

namespace A390312.P17194086333328113102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071190 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A390312.P17194086333328113102

namespace A390312

/-- `lt[A006530(n+1), A071190(n+1)]+1` -/
def P17194086333328113102.Spec : Prop :=
  ∀ n, (P17194086333328113102.a n : ℤ) = A390312 (n + 1)

end A390312

/-! ## A390312.P1963647730965821217

`eq[char[A336353(n+1)], A000007(n)]`
-/

namespace A390312.P1963647730965821217
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336353 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A390312.P1963647730965821217

namespace A390312

/-- `eq[char[A336353(n+1)], A000007(n)]` -/
def P1963647730965821217.Spec : Prop :=
  ∀ n, (P1963647730965821217.a n : ℤ) = A390312 (n + 1)

end A390312

/-! ## A390312.P9132054042569451167

`lt[A160400(n+1), A000120(A003215(n))]+1`
-/

namespace A390312.P9132054042569451167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160400 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A003215 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A390312.P9132054042569451167

namespace A390312

/-- `lt[A160400(n+1), A000120(A003215(n))]+1` -/
def P9132054042569451167.Spec : Prop :=
  ∀ n, (P9132054042569451167.a n : ℤ) = A390312 (n + 1)

end A390312

/-!
# A390315: Numbers m such that A390254(m) > c*(4/3)^m, where c = lim_{m->oo} A390254(m)/(4/3)^m = A390321.

The programs for A390315, there is no canonical definition to state claims against.
-/

/-! ## A390315.P11686575497338839585

`comp[A390316(1+n)]`
-/

namespace A390315.P11686575497338839585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390316 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A390315.P11686575497338839585

/-! ## A390315.P10272489052814693193

`lt[char[A390316(n+1)], A057427(n)]`
-/

namespace A390315.P10272489052814693193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390316 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f3 j) n

end

end A390315.P10272489052814693193

/-!
# A390316: Numbers m such that A390254(m) < c*(4/3)^m, where c = lim_{m->oo} A390254(m)/(4/3)^m = A390321.

The programs for A390316, there is no canonical definition to state claims against.
-/

/-! ## A390316.P15227524278803612461

`comp[A390315(1+n)]`
-/

namespace A390316.P15227524278803612461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390315 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A390316.P15227524278803612461

/-!
# A390317: Multiplicative sequence a(n) with a(p^e) = 2 + (p^e + p^(e-1) - 2) * (p+1) / (p-1) for prime p and e > 0.

The programs for A390317, the canonical program `A390317.P12726225618828404859` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390317 has offset 1).

The definition of A390317 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390317.P14922996284040315871

`∑{d}[n+1, A001615(#)*A034444((n+1)/#)]`
-/

namespace A390317.P14922996284040315871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001615 d * A034444 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P14922996284040315871

namespace A390317

/-- `∑{d}[n+1, A001615(#)*A034444((n+1)/#)]` -/
def P14922996284040315871.Spec : Prop :=
  ∀ n, P14922996284040315871.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P9894882388316616912

`∑{d}[n+1, A001616(#)*A034448((n+1)/#)]`
-/

namespace A390317.P9894882388316616912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A001616 d * A034448 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P9894882388316616912

namespace A390317

/-- `∑{d}[n+1, A001616(#)*A034448((n+1)/#)]` -/
def P9894882388316616912.Spec : Prop :=
  ∀ n, P9894882388316616912.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P51906421118221501

`∑{d}[n+1, A008966(#)*A060648((n+1)/#)]`
-/

namespace A390317.P51906421118221501
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008966 d * A060648 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P51906421118221501

namespace A390317

/-- `∑{d}[n+1, A008966(#)*A060648((n+1)/#)]` -/
def P51906421118221501.Spec : Prop :=
  ∀ n, P51906421118221501.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P6494846081830260790

`∑{d}[n+1, A048691(#)*A063659((n+1)/#)]`
-/

namespace A390317.P6494846081830260790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A048691 d * A063659 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P6494846081830260790

namespace A390317

/-- `∑{d}[n+1, A048691(#)*A063659((n+1)/#)]` -/
def P6494846081830260790.Spec : Prop :=
  ∀ n, P6494846081830260790.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P16702730544791809258

`∑{d}[n+1, A035116(#)*A130107((n+1)/#)]`
-/

namespace A390317.P16702730544791809258
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A035116 d * A130107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P16702730544791809258

namespace A390317

/-- `∑{d}[n+1, A035116(#)*A130107((n+1)/#)]` -/
def P16702730544791809258.Spec : Prop :=
  ∀ n, P16702730544791809258.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P16873198287956976429

`∑{d}[n+1, A000010(#)*A322328((n+1)/#)]`
-/

namespace A390317.P16873198287956976429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A322328 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P16873198287956976429

namespace A390317

/-- `∑{d}[n+1, A000010(#)*A322328((n+1)/#)]` -/
def P16873198287956976429.Spec : Prop :=
  ∀ n, P16873198287956976429.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P1929939694101504624

`∑{d}[n+1, A023900(#)*A306379((n+1)/#)]`
-/

namespace A390317.P1929939694101504624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A023900 d * A306379 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P1929939694101504624

namespace A390317

/-- `∑{d}[n+1, A023900(#)*A306379((n+1)/#)]` -/
def P1929939694101504624.Spec : Prop :=
  ∀ n, P1929939694101504624.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P12726225618828404859

`∑{d}[n+1, A060724(#)*A271102((n+1)/#)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A390317

/-- `∑{d}[n+1, A060724(#)*A271102((n+1)/#)]` -/
def P12726225618828404859.Spec : Prop :=
  ∀ n, P12726225618828404859.a n = A390317 (n + 1)

theorem P12726225618828404859.correct : P12726225618828404859.Spec := by
  intro n
  simp only [A390317, Nat.add_sub_cancel]

end A390317

/-! ## A390317.P15643875470430002769

`∑{d}[n+1, A062369(#)*A307445((n+1)/#)]`
-/

namespace A390317.P15643875470430002769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A062369 d * A307445 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P15643875470430002769

namespace A390317

/-- `∑{d}[n+1, A062369(#)*A307445((n+1)/#)]` -/
def P15643875470430002769.Spec : Prop :=
  ∀ n, P15643875470430002769.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P4043304765763074281

`∑{d}[n+1, A159634(#)*A304182((n+1)/#)]`
-/

namespace A390317.P4043304765763074281
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A159634 d * A304182 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P4043304765763074281

namespace A390317

/-- `∑{d}[n+1, A159634(#)*A304182((n+1)/#)]` -/
def P4043304765763074281.Spec : Prop :=
  ∀ n, P4043304765763074281.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P17517694048297558655

`∑{d}[n+1, A254981(#)*A387960((n+1)/#)]`
-/

namespace A390317.P17517694048297558655
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A254981 d * A387960 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P17517694048297558655

namespace A390317

/-- `∑{d}[n+1, A254981(#)*A387960((n+1)/#)]` -/
def P17517694048297558655.Spec : Prop :=
  ∀ n, P17517694048297558655.a n = A390317 (n + 1)

end A390317

/-! ## A390317.P12379875912319894696

`∑{d}[n+1, A328729(#)*A365649((n+1)/#)]`
-/

namespace A390317.P12379875912319894696
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A328729 d * A365649 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A390317.P12379875912319894696

namespace A390317

/-- `∑{d}[n+1, A328729(#)*A365649((n+1)/#)]` -/
def P12379875912319894696.Spec : Prop :=
  ∀ n, P12379875912319894696.a n = A390317 (n + 1)

end A390317

/-!
# A390318: a(n) = floor(gamma^(-n)) where gamma is Euler's constant A001620.

The programs for A390318, the canonical program `A390318.P14324731915381538911` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390318 has offset 0).

The definition of A390318 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 210 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390318.P14324731915381538911

`floor(sqrt(γ^-(2*n)))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390318

/-- `floor(sqrt(γ^-(2*n)))` -/
def P14324731915381538911.Spec : Prop :=
  ∀ n, P14324731915381538911.a n = A390318 n

theorem P14324731915381538911.correct : P14324731915381538911.Spec := by
  intro n
  simp only [A390318]

end A390318

/-! ## A390318.P7157504601344370783

`floor(γ^-n)%A227705(n)`
-/

namespace A390318.P7157504601344370783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊Real.eulerMascheroniConstant ^ (-(n : ℤ) : ℤ)⌋ (A227705 n)

end

end A390318.P7157504601344370783

namespace A390318

/-- `floor(γ^-n)%A227705(n)` -/
def P7157504601344370783.Spec : Prop :=
  ∀ n, P7157504601344370783.a n = A390318 n

end A390318

/-! ## A390318.P6765366699639094765

`A017913(n)-A178798(A128592(n))`
-/

namespace A390318.P6765366699639094765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017913 n - A178798 (A128592 n).toNat

end

end A390318.P6765366699639094765

namespace A390318

/-- `A017913(n)-A178798(A128592(n))` -/
def P6765366699639094765.Spec : Prop :=
  ∀ n, P6765366699639094765.a n = A390318 n

end A390318

/-! ## A390318.P4062738874695753526

`or(A017913(n), A357622(A255380(n)))`
-/

namespace A390318.P4062738874695753526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A017913 n) (A357622 (A255380 n).toNat)

end

end A390318.P4062738874695753526

namespace A390318

/-- `or(A017913(n), A357622(A255380(n)))` -/
def P4062738874695753526.Spec : Prop :=
  ∀ n, P4062738874695753526.a n = A390318 n

end A390318

/-! ## A390318.P14265336750222306144

`or(A018051(2*n), A035263(A042449(n)))`
-/

namespace A390318.P14265336750222306144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A018051 (2 * n)) (A035263 (A042449 n).toNat)

end

end A390318.P14265336750222306144

namespace A390318

/-- `or(A018051(2*n), A035263(A042449(n)))` -/
def P14265336750222306144.Spec : Prop :=
  ∀ n, P14265336750222306144.a n = A390318 n

end A390318

/-!
# A390320: Positive integers (not multiples of 10 and greater than 1) whose constant congruence speed is greater than the maximum of the constant congruence speeds of all their prime factors (see A373387 for the definition of "constant congruence speed").

The programs for A390320, there is no canonical definition to state claims against.
-/

/-! ## A390320.P8721997514271844915

`∩[A335469(n+1), A390601(n+1)]`
-/

namespace A390320.P8721997514271844915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335469 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390320.P8721997514271844915

/-! ## A390320.P6649059936465410881

`∩[A335524(n+1), A390601(n+1)]`
-/

namespace A390320.P6649059936465410881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390601 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390320.P6649059936465410881

/-!
# A390322: Column 1 of table A390148.

The programs for A390322, there is no canonical definition to state claims against.
-/

/-! ## A390322.P15985841657672308024

`A390148(4*n+1)`
-/

namespace A390322.P15985841657672308024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390148 (4 * n + 1)

end

end A390322.P15985841657672308024

/-!
# A390323: Sum of composite numbers coprime to n in the range 1 < k < n.

The programs for A390323, the canonical program `A390323.P3785006267349611144` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390323 has offset 1).

The definition of A390323 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023896, A034387, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A390323.P3785006267349611144

`A023896(n+1)-A034387(n+1)+A008472(n+1)-1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A390323

/-- `A023896(n+1)-A034387(n+1)+A008472(n+1)-1` -/
def P3785006267349611144.Spec : Prop :=
  ∀ n, P3785006267349611144.a n = A390323 (n + 1)

theorem P3785006267349611144.correct : P3785006267349611144.Spec := by
  intro n
  simp only [A390323, Nat.add_sub_cancel]

end A390323

/-! ## A390323.P3381790227780133969

`A083266(n+1)-A351827(n+1)`
-/

namespace A390323.P3381790227780133969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083266 (n + 1) - A351827 (n + 1)

end

end A390323.P3381790227780133969

namespace A390323

/-- `A083266(n+1)-A351827(n+1)` -/
def P3381790227780133969.Spec : Prop :=
  ∀ n, P3381790227780133969.a n = A390323 (n + 1)

end A390323

/-!
# A390325: Oblong numbers of the form 2^k*(2^k - 1) or 2^k*(2^k + 1).

The programs for A390325, the canonical program `A390325.P16081879559639106622` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390325 has offset 1).

The definition of A390325 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390325.P16081879559639106622

`2^ceil((n+1)/2)*(2^ceil((n+1)/2)+(-1)^(n+1))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390325

/-- `2^ceil((n+1)/2)*(2^ceil((n+1)/2)+(-1)^(n+1))` -/
def P16081879559639106622.Spec : Prop :=
  ∀ n, P16081879559639106622.a n = (A390325 (n + 1) : ℚ)

end A390325

/-! ## A390325.P2859596660898434282

`2*(A137173(n+2)-1)+2`
-/

namespace A390325.P2859596660898434282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A137173 (n + 2) - 1) + 2

end

end A390325.P2859596660898434282

namespace A390325

/-- `2*(A137173(n+2)-1)+2` -/
def P2859596660898434282.Spec : Prop :=
  ∀ n, P2859596660898434282.a n = A390325 (n + 1)

end A390325

/-! ## A390325.P12486796333123186462

`A097110(n)+A097110(n)²`
-/

namespace A390325.P12486796333123186462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097110 n + A097110 n ^ 2

end

end A390325.P12486796333123186462

namespace A390325

/-- `A097110(n)+A097110(n)²` -/
def P12486796333123186462.Spec : Prop :=
  ∀ n, P12486796333123186462.a n = A390325 (n + 1)

end A390325

/-! ## A390325.P16659374212303371731

`lcm(A016116(n+2), A086341(n))`
-/

namespace A390325.P16659374212303371731
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A016116 (n + 2)) (A086341 n)

end

end A390325.P16659374212303371731

namespace A390325

/-- `lcm(A016116(n+2), A086341(n))` -/
def P16659374212303371731.Spec : Prop :=
  ∀ n, (P16659374212303371731.a n : ℤ) = A390325 (n + 1)

end A390325

/-! ## A390325.P9506654829862738411

`A137173(n+2)+A137173(n+2)`
-/

namespace A390325.P9506654829862738411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137173 (n + 2) + A137173 (n + 2)

end

end A390325.P9506654829862738411

namespace A390325

/-- `A137173(n+2)+A137173(n+2)` -/
def P9506654829862738411.Spec : Prop :=
  ∀ n, P9506654829862738411.a n = A390325 (n + 1)

end A390325

/-! ## A390325.P2849348040017640096

`A152166(n+1)+A152166(n+1)²`
-/

namespace A390325.P2849348040017640096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152166 (n + 1) + A152166 (n + 1) ^ 2

end

end A390325.P2849348040017640096

namespace A390325

/-- `A152166(n+1)+A152166(n+1)²` -/
def P2849348040017640096.Spec : Prop :=
  ∀ n, P2849348040017640096.a n = A390325 (n + 1)

end A390325

/-! ## A390325.P4372759139362299731

`A152166(n+1)+A060546(n+1)*A060546(n+1)`
-/

namespace A390325.P4372759139362299731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152166 (n + 1) + A060546 (n + 1) * A060546 (n + 1)

end

end A390325.P4372759139362299731

namespace A390325

/-- `A152166(n+1)+A060546(n+1)*A060546(n+1)` -/
def P4372759139362299731.Spec : Prop :=
  ∀ n, P4372759139362299731.a n = A390325 (n + 1)

end A390325

/-! ## A390325.P14762606580079000364

`A251421(n+1)/A000034(n)`
-/

namespace A390325.P14762606580079000364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A251421 (n + 1) : ℚ) / (A000034 n : ℚ)

end

end A390325.P14762606580079000364

namespace A390325

/-- `A251421(n+1)/A000034(n)` -/
def P14762606580079000364.Spec : Prop :=
  ∀ n, P14762606580079000364.a n = (A390325 (n + 1) : ℚ)

end A390325

/-!
# A390326: Oblong numbers not of the forms 2^k*(2^k - 1) or 2^k*(2^k + 1).

The programs for A390326, the canonical program `A390326.P6519026074594775614` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390326 has offset 1).

The definition of A390326 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9973 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390326.P6519026074594775614

`A002378(lt[1, n+1-2^floor(log2(n+1))])`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A390326

/-- `A002378(lt[1, n+1-2^floor(log2(n+1))])` -/
def P6519026074594775614.Spec : Prop :=
  ∀ n, P6519026074594775614.a n = A390326 (n + 1)

theorem P6519026074594775614.correct : P6519026074594775614.Spec := by
  intro n
  simp only [A390326, Nat.add_sub_cancel]

end A390326

/-! ## A390326.P2633940896164419216

`record[A153152(n+4)*A153152(A153152(n+4))]`
-/

namespace A390326.P2633940896164419216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (n + 4) * A153152 (A153152 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390326.P2633940896164419216

namespace A390326

/-- `record[A153152(n+4)*A153152(A153152(n+4))]` -/
def P2633940896164419216.Spec : Prop :=
  ∀ n, P2633940896164419216.a n = A390326 (n + 1)

end A390326

/-! ## A390326.P17141455419787298766

`A002620(lt[A080542(n+1), n])`
-/

namespace A390326.P17141455419787298766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080542 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A390326.P17141455419787298766

namespace A390326

/-- `A002620(lt[A080542(n+1), n])` -/
def P17141455419787298766.Spec : Prop :=
  ∀ n, P17141455419787298766.a n = A390326 (n + 1)

end A390326

/-! ## A390326.P15145819166639309935

`A214630(lt[A080542(n+1), n])`
-/

namespace A390326.P15145819166639309935
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080542 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214630 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A390326.P15145819166639309935

namespace A390326

/-- `A214630(lt[A080542(n+1), n])` -/
def P15145819166639309935.Spec : Prop :=
  ∀ n, P15145819166639309935.a n = A390326 (n + 1)

end A390326

/-! ## A390326.P13291132195372374117

`∩[A281005(n+1), A002378(n)]`
-/

namespace A390326.P13291132195372374117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390326.P13291132195372374117

namespace A390326

/-- `∩[A281005(n+1), A002378(n)]` -/
def P13291132195372374117.Spec : Prop :=
  ∀ n, (P13291132195372374117.a n : ℤ) = A390326 (n + 1)

end A390326

/-! ## A390326.P14098934776468205263

`∩[A028690(n+1), A281005(n+1)]`
-/

namespace A390326.P14098934776468205263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390326.P14098934776468205263

namespace A390326

/-- `∩[A028690(n+1), A281005(n+1)]` -/
def P14098934776468205263.Spec : Prop :=
  ∀ n, (P14098934776468205263.a n : ℤ) = A390326 (n + 1)

end A390326

/-! ## A390326.P15650220734132097259

`∩[A060798(n+1), A281005(n+1)]`
-/

namespace A390326.P15650220734132097259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060798 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390326.P15650220734132097259

namespace A390326

/-- `∩[A060798(n+1), A281005(n+1)]` -/
def P15650220734132097259.Spec : Prop :=
  ∀ n, (P15650220734132097259.a n : ℤ) = A390326 (n + 1)

end A390326

/-! ## A390326.P8725945513829532180

`∩[A180291(n+2), A281005(n+1)]`
-/

namespace A390326.P8725945513829532180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180291 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281005 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390326.P8725945513829532180

namespace A390326

/-- `∩[A180291(n+2), A281005(n+1)]` -/
def P8725945513829532180.Spec : Prop :=
  ∀ n, (P8725945513829532180.a n : ℤ) = A390326 (n + 1)

end A390326

/-! ## A390326.P5155577984409613501

`filter[A281005(n+1), A005369(#)]`
-/

namespace A390326.P5155577984409613501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005369 (f1 j).toNat = 1) n)

end

end A390326.P5155577984409613501

namespace A390326

/-- `filter[A281005(n+1), A005369(#)]` -/
def P5155577984409613501.Spec : Prop :=
  ∀ n, P5155577984409613501.a n = A390326 (n + 1)

end A390326

/-!
# A390327: Numbers k such that the number of prime divisors of binomial(2k, k), including multiplicities, is even.

The programs for A390327, the canonical program `A390327.P754055862768863841` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390327 has offset 0).

The definition of A390327 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 307 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390327.P754055862768863841

`eq[1, (A023816(n)-1)%2]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A390327

/-- `eq[1, (A023816(n)-1)%2]` -/
def P754055862768863841.Spec : Prop :=
  ∀ n, (P754055862768863841.a n : ℤ) = A390327 n

theorem P754055862768863841.correct : P754055862768863841.Spec := by
  intro n
  simp only [A390327]

end A390327

/-! ## A390327.P3299560838201929479

`lt[(A023816(n+1)+xor(n, n))%2, 1]+1`
-/

namespace A390327.P3299560838201929479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023816 (n + 1) + (Nat.xor n n : ℤ)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390327.P3299560838201929479

namespace A390327

/-- `lt[(A023816(n+1)+xor(n, n))%2, 1]+1` -/
def P3299560838201929479.Spec : Prop :=
  ∀ n, (P3299560838201929479.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P2600627838613513891

`lt[1, A040001(A022559(2*n))]`
-/

namespace A390327.P2600627838613513891
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A022559 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A390327.P2600627838613513891

namespace A390327

/-- `lt[1, A040001(A022559(2*n))]` -/
def P2600627838613513891.Spec : Prop :=
  ∀ n, (P2600627838613513891.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P9696270032085678495

`eq[val(A022559(2*n)+3, 2), A000007(n)]`
-/

namespace A390327.P9696270032085678495
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A022559 (2 * n) + 3).toNat 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A390327.P9696270032085678495

namespace A390327

/-- `eq[val(A022559(2*n)+3, 2), A000007(n)]` -/
def P9696270032085678495.Spec : Prop :=
  ∀ n, (P9696270032085678495.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P892559917576018276

`eq[-1, A062157(A022559(2*(n+2)))]+2`
-/

namespace A390327.P892559917576018276
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A022559 (2 * (n + 2))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 2

end

end A390327.P892559917576018276

namespace A390327

/-- `eq[-1, A062157(A022559(2*(n+2)))]+2` -/
def P892559917576018276.Spec : Prop :=
  ∀ n, (P892559917576018276.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P11713593296175047932

`lt[(A023816(n+1)*A139962(n+1))%2, 1]+1`
-/

namespace A390327.P11713593296175047932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023816 (n + 1) * A139962 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390327.P11713593296175047932

namespace A390327

/-- `lt[(A023816(n+1)*A139962(n+1))%2, 1]+1` -/
def P11713593296175047932.Spec : Prop :=
  ∀ n, (P11713593296175047932.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P1630357844448415861

`lt[(A023816(n+1)*A167806(n+1))%2, 1]+1`
-/

namespace A390327.P1630357844448415861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023816 (n + 1) * A167806 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390327.P1630357844448415861

namespace A390327

/-- `lt[(A023816(n+1)*A167806(n+1))%2, 1]+1` -/
def P1630357844448415861.Spec : Prop :=
  ∀ n, (P1630357844448415861.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P16720007286249920521

`lt[A006370(A023816(n)), A023816(n)]`
-/

namespace A390327.P16720007286249920521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006370 (A023816 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023816 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390327.P16720007286249920521

namespace A390327

/-- `lt[A006370(A023816(n)), A023816(n)]` -/
def P16720007286249920521.Spec : Prop :=
  ∀ n, (P16720007286249920521.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P17077486116899345018

`lt[A022559(n), A025480(A022559(2*n))]`
-/

namespace A390327.P17077486116899345018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A022559 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390327.P17077486116899345018

namespace A390327

/-- `lt[A022559(n), A025480(A022559(2*n))]` -/
def P17077486116899345018.Spec : Prop :=
  ∀ n, (P17077486116899345018.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P4587952567430515382

`lt[A378309(n+3), A027642(A022559(2*n))]`
-/

namespace A390327.P4587952567430515382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378309 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027642 (A022559 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390327.P4587952567430515382

namespace A390327

/-- `lt[A378309(n+3), A027642(A022559(2*n))]` -/
def P4587952567430515382.Spec : Prop :=
  ∀ n, (P4587952567430515382.a n : ℤ) = A390327 n

end A390327

/-! ## A390327.P10412667424103827791

`comp[A390328(n+1)-1]+1`
-/

namespace A390327.P10412667424103827791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390328 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390327.P10412667424103827791

namespace A390327

/-- `comp[A390328(n+1)-1]+1` -/
def P10412667424103827791.Spec : Prop :=
  ∀ n, (P10412667424103827791.a n : ℤ) = A390327 n

end A390327

/-!
# A390328: Numbers k such that the number of prime divisors of binomial(2k, k), including multiplicities, is odd.

The programs for A390328, the canonical program `A390328.P16267295990974774674` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390328 has offset 1).

The definition of A390328 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 286 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390328.P8269033937592879662

`eq[1, A023816(n)%2]`
-/

namespace A390328.P8269033937592879662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023816 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A390328.P8269033937592879662

namespace A390328

/-- `eq[1, A023816(n)%2]` -/
def P8269033937592879662.Spec : Prop :=
  ∀ n, (P8269033937592879662.a n : ℤ) = A390328 (n + 1)

end A390328

/-! ## A390328.P14524810004650404137

`comp[A390327(n)-1]+1`
-/

namespace A390328.P14524810004650404137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390327 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390328.P14524810004650404137

namespace A390328

/-- `comp[A390327(n)-1]+1` -/
def P14524810004650404137.Spec : Prop :=
  ∀ n, (P14524810004650404137.a n : ℤ) = A390328 (n + 1)

end A390328

/-! ## A390328.P15575377006033123788

`eq[1, A022559(2*n)%2]`
-/

namespace A390328.P15575377006033123788
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A022559 (2 * n)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A390328.P15575377006033123788

namespace A390328

/-- `eq[1, A022559(2*n)%2]` -/
def P15575377006033123788.Spec : Prop :=
  ∀ n, (P15575377006033123788.a n : ℤ) = A390328 (n + 1)

end A390328

/-! ## A390328.P16427478177977045131

`lt[(A023816(n+1)+(2*n)²+1)%2, 1]+1`
-/

namespace A390328.P16427478177977045131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023816 (n + 1) + ((2 * n) ^ 2 + 1 : ℤ)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390328.P16427478177977045131

namespace A390328

/-- `lt[(A023816(n+1)+(2*n)²+1)%2, 1]+1` -/
def P16427478177977045131.Spec : Prop :=
  ∀ n, (P16427478177977045131.a n : ℤ) = A390328 (n + 1)

end A390328

/-! ## A390328.P16267295990974774674

`lt[0, A000035(A023816(n))]`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A390328

/-- `lt[0, A000035(A023816(n))]` -/
def P16267295990974774674.Spec : Prop :=
  ∀ n, (P16267295990974774674.a n : ℤ) = A390328 (n + 1)

theorem P16267295990974774674.correct : P16267295990974774674.Spec := by
  intro n
  simp only [A390328, Nat.add_sub_cancel]

end A390328

/-! ## A390328.P6857097857315524375

`eq[0, A267043(A022559(2*n))]`
-/

namespace A390328.P6857097857315524375
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267043 (A022559 (2 * n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A390328.P6857097857315524375

namespace A390328

/-- `eq[0, A267043(A022559(2*n))]` -/
def P6857097857315524375.Spec : Prop :=
  ∀ n, (P6857097857315524375.a n : ℤ) = A390328 (n + 1)

end A390328

/-! ## A390328.P3190239707575182131

`lt[(A023816(n+1)*A139962(n+1)+1)%2, 1]+1`
-/

namespace A390328.P3190239707575182131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A023816 (n + 1) * A139962 (n + 1) + 1) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390328.P3190239707575182131

namespace A390328

/-- `lt[(A023816(n+1)*A139962(n+1)+1)%2, 1]+1` -/
def P3190239707575182131.Spec : Prop :=
  ∀ n, (P3190239707575182131.a n : ℤ) = A390328 (n + 1)

end A390328

/-! ## A390328.P1393473014003844399

`lt[A022559(n), A318518(A022559(2*n)+1)]`
-/

namespace A390328.P1393473014003844399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022559 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318518 (A022559 (2 * n) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A390328.P1393473014003844399

namespace A390328

/-- `lt[A022559(n), A318518(A022559(2*n)+1)]` -/
def P1393473014003844399.Spec : Prop :=
  ∀ n, (P1393473014003844399.a n : ℤ) = A390328 (n + 1)

end A390328

/-!
# A390329: Numbers k such that the number of distinct prime divisors of binomial(2k, k) is even.

The programs for A390329, the canonical program `A390329.P2105305109020500693` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390329 has offset 1).

The definition of A390329 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 264 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390329.P11806971970278844553

`comp[A390330(n)-1]+1`
-/

namespace A390329.P11806971970278844553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390330 n - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390329.P11806971970278844553

namespace A390329

/-- `comp[A390330(n)-1]+1` -/
def P11806971970278844553.Spec : Prop :=
  ∀ n, (P11806971970278844553.a n : ℤ) = A390329 (n + 1)

end A390329

/-! ## A390329.P2105305109020500693

`lt[A067434(1+n)%2, 1]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A390329

/-- `lt[A067434(1+n)%2, 1]+1` -/
def P2105305109020500693.Spec : Prop :=
  ∀ n, (P2105305109020500693.a n : ℤ) = A390329 (n + 1)

theorem P2105305109020500693.correct : P2105305109020500693.Spec := by
  intro n
  simp only [A390329, Nat.add_sub_cancel]

end A390329

/-! ## A390329.P8437552495184671947

`eq[2, A020639(A067434(n+1))]+1`
-/

namespace A390329.P8437552495184671947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A067434 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390329.P8437552495184671947

namespace A390329

/-- `eq[2, A020639(A067434(n+1))]+1` -/
def P8437552495184671947.Spec : Prop :=
  ∀ n, (P8437552495184671947.a n : ℤ) = A390329 (n + 1)

end A390329

/-! ## A390329.P15859527724889828039

`lt[A067434(n+A000007(n))%2, 1]`
-/

namespace A390329.P15859527724889828039
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A067434 ((n : ℤ) + A000007 n).toNat) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A390329.P15859527724889828039

namespace A390329

/-- `lt[A067434(n+A000007(n))%2, 1]` -/
def P15859527724889828039.Spec : Prop :=
  ∀ n, (P15859527724889828039.a n : ℤ) = A390329 (n + 1)

end A390329

/-! ## A390329.P2514287512393181145

`eq[A001511(A067434(n+1)+1), 1]+1`
-/

namespace A390329.P2514287512393181145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A067434 (n + 1) + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℤ)) n + 1

end

end A390329.P2514287512393181145

namespace A390329

/-- `eq[A001511(A067434(n+1)+1), 1]+1` -/
def P2514287512393181145.Spec : Prop :=
  ∀ n, (P2514287512393181145.a n : ℤ) = A390329 (n + 1)

end A390329

/-!
# A390330: Numbers k such that the number of distinct prime divisors of binomial(2k, k) is odd.

The programs for A390330, the canonical program `A390330.P15860536857581709408` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390330 has offset 0).

The definition of A390330 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 321 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390330.P15860536857581709408

`lt[0, A067434(n+1)%2]+1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A390330

/-- `lt[0, A067434(n+1)%2]+1` -/
def P15860536857581709408.Spec : Prop :=
  ∀ n, (P15860536857581709408.a n : ℤ) = A390330 n

theorem P15860536857581709408.correct : P15860536857581709408.Spec := by
  intro n
  simp only [A390330]

end A390330

/-! ## A390330.P1063873838151677656

`lt[A394454(n+1)%2, 1]+1`
-/

namespace A390330.P1063873838151677656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A394454 (n + 1)) 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390330.P1063873838151677656

namespace A390330

/-- `lt[A394454(n+1)%2, 1]+1` -/
def P1063873838151677656.Spec : Prop :=
  ∀ n, (P1063873838151677656.a n : ℤ) = A390330 n

end A390330

/-! ## A390330.P16084744113958189820

`comp[A390329(n+1)-1]+1`
-/

namespace A390330.P16084744113958189820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390329 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390330.P16084744113958189820

namespace A390330

/-- `comp[A390329(n+1)-1]+1` -/
def P16084744113958189820.Spec : Prop :=
  ∀ n, (P16084744113958189820.a n : ℤ) = A390330 n

end A390330

/-! ## A390330.P18109003948491554731

`eq[A164555(A067434(n+1)), A000007(n)]+1`
-/

namespace A390330.P18109003948491554731
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164555 (A067434 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A390330.P18109003948491554731

namespace A390330

/-- `eq[A164555(A067434(n+1)), A000007(n)]+1` -/
def P18109003948491554731.Spec : Prop :=
  ∀ n, (P18109003948491554731.a n : ℤ) = A390330 n

end A390330

/-!
# A390331: Expansion of g/(1 - x*g)^2, where g = 1+x*g^4 is the g.f. of A002293.

The programs for A390331, the canonical program `A390331.P16560034456551969614` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390331 has offset 0).

The definition of A390331 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390331.P16560034456551969614

`∑{#}[n, (#+1)²*C(4*n-3*#+1, n-#)/(4*n-3*#+1)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390331

/-- `∑{#}[n, (#+1)²*C(4*n-3*#+1, n-#)/(4*n-3*#+1)]` -/
def P16560034456551969614.Spec : Prop :=
  ∀ n, P16560034456551969614.a n = (A390331 n : ℚ)

end A390331

/-! ## A390331.P7688135603839049221

`A261093(A106612(n)+A003169(n+1))`
-/

namespace A390331.P7688135603839049221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261093 (A106612 n + A003169 (n + 1)).toNat

end

end A390331.P7688135603839049221

namespace A390331

/-- `A261093(A106612(n)+A003169(n+1))` -/
def P7688135603839049221.Spec : Prop :=
  ∀ n, P7688135603839049221.a n = A390331 n

end A390331

/-!
# A390332: a(n) = Sum_{k=0..n} binomial(5*n+k,n-k).

The programs for A390332, the canonical program `A390332.P2589886488884129863` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390332 has offset 0).

The definition of A390332 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(5*n+#, n-#)]` (program `A390332.P2589886488884129863`, by `A390332.P2589886488884129863.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390332.P2589886488884129863

`∑{#}[n, C(5*n+#, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390332

/-- `∑{#}[n, C(5*n+#, n-#)]` -/
def P2589886488884129863.Spec : Prop :=
  ∀ n, (P2589886488884129863.a n : ℤ) = A390332 n

theorem P2589886488884129863.correct : P2589886488884129863.Spec := by
  intro n
  simp only [A390332]

end A390332

/-! ## A390332.P16902058249605188665

`A038730(A064225(n))`
-/

namespace A390332.P16902058249605188665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A064225 n).toNat

end

end A390332.P16902058249605188665

namespace A390332

/-- `A038730(A064225(n))` -/
def P16902058249605188665.Spec : Prop :=
  ∀ n, P16902058249605188665.a n = A390332 n

end A390332

/-! ## A390332.P3453480434340988091

`A054450(n*A016921(3*n+1))`
-/

namespace A390332.P3453480434340988091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054450 ((n : ℤ) * A016921 (3 * n + 1)).toNat

end

end A390332.P3453480434340988091

namespace A390332

/-- `A054450(n*A016921(3*n+1))` -/
def P3453480434340988091.Spec : Prop :=
  ∀ n, P3453480434340988091.a n = A390332 n

end A390332

/-!
# A390333: a(n) = Sum_{k=0..n} binomial(4*n+k+1,n-k).

The programs for A390333, the canonical program `A390333.P11892118736411704008` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390333 has offset 0).

The definition of A390333 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(4*n+#+1, n-#)]` (program `A390333.P11892118736411704008`, by `A390333.P11892118736411704008.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390333.P11892118736411704008

`∑{#}[n, C(4*n+#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390333

/-- `∑{#}[n, C(4*n+#+1, n-#)]` -/
def P11892118736411704008.Spec : Prop :=
  ∀ n, (P11892118736411704008.a n : ℤ) = A390333 n

theorem P11892118736411704008.correct : P11892118736411704008.Spec := by
  intro n
  simp only [A390333]

end A390333

/-! ## A390333.P12707766328386764973

`A193667(A139276(n))`
-/

namespace A390333.P12707766328386764973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193667 (A139276 n).toNat

end

end A390333.P12707766328386764973

namespace A390333

/-- `A193667(A139276(n))` -/
def P12707766328386764973.Spec : Prop :=
  ∀ n, P12707766328386764973.a n = A390333 n

end A390333

/-! ## A390333.P5782366698312072643

`A125171(A125201(n+1))`
-/

namespace A390333.P5782366698312072643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125171 (A125201 (n + 1)).toNat

end

end A390333.P5782366698312072643

namespace A390333

/-- `A125171(A125201(n+1))` -/
def P5782366698312072643.Spec : Prop :=
  ∀ n, P5782366698312072643.a n = A390333 n

end A390333

/-! ## A390333.P5525830947657074553

`A193923(A139272(n+1))`
-/

namespace A390333.P5525830947657074553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193923 (A139272 (n + 1)).toNat

end

end A390333.P5525830947657074553

namespace A390333

/-- `A193923(A139272(n+1))` -/
def P5525830947657074553.Spec : Prop :=
  ∀ n, P5525830947657074553.a n = A390333 n

end A390333

/-! ## A390333.P4631666073040902819

`A193924(A139273(n+1))`
-/

namespace A390333.P4631666073040902819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193924 (A139273 (n + 1)).toNat

end

end A390333.P4631666073040902819

namespace A390333

/-- `A193924(A139273(n+1))` -/
def P4631666073040902819.Spec : Prop :=
  ∀ n, P4631666073040902819.a n = A390333 n

end A390333

/-!
# A390334: a(n) = Sum_{k=0..n} binomial(5*n+k+1,n-k).

The programs for A390334, the canonical program `A390334.P10809035130739330948` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390334 has offset 0).

The definition of A390334 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(5*n+#+1, n-#)]` (program `A390334.P10809035130739330948`, by `A390334.P10809035130739330948.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390334.P10809035130739330948

`∑{#}[n, C(5*n+#+1, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390334

/-- `∑{#}[n, C(5*n+#+1, n-#)]` -/
def P10809035130739330948.Spec : Prop :=
  ∀ n, (P10809035130739330948.a n : ℤ) = A390334 n

theorem P10809035130739330948.correct : P10809035130739330948.Spec := by
  intro n
  simp only [A390334]

end A390334

/-! ## A390334.P6735458583768343256

`A038738(A064225(n))`
-/

namespace A390334.P6735458583768343256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038738 (A064225 n).toNat

end

end A390334.P6735458583768343256

namespace A390334

/-- `A038738(A064225(n))` -/
def P6735458583768343256.Spec : Prop :=
  ∀ n, P6735458583768343256.a n = A390334 n

end A390334

/-! ## A390334.P12554817851143552047

`A099573(A033573(n))`
-/

namespace A390334.P12554817851143552047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A033573 n).toNat

end

end A390334.P12554817851143552047

namespace A390334

/-- `A099573(A033573(n))` -/
def P12554817851143552047.Spec : Prop :=
  ∀ n, P12554817851143552047.a n = A390334 n

end A390334

/-!
# A390335: a(n) = Sum_{k=0..n} binomial(4*n+k+2,n-k).

The programs for A390335, the canonical program `A390335.P2231680482409506510` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390335 has offset 0).

The definition of A390335 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(4*n+#+2, n-#)]` (program `A390335.P2231680482409506510`, by `A390335.P2231680482409506510.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390335.P2231680482409506510

`∑{#}[n, C(4*n+#+2, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390335

/-- `∑{#}[n, C(4*n+#+2, n-#)]` -/
def P2231680482409506510.Spec : Prop :=
  ∀ n, (P2231680482409506510.a n : ℤ) = A390335 n

theorem P2231680482409506510.correct : P2231680482409506510.Spec := by
  intro n
  simp only [A390335]

end A390335

/-! ## A390335.P18273953099357452750

`A193667(A194268(n))`
-/

namespace A390335.P18273953099357452750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193667 (A194268 n).toNat

end

end A390335.P18273953099357452750

namespace A390335

/-- `A193667(A194268(n))` -/
def P18273953099357452750.Spec : Prop :=
  ∀ n, P18273953099357452750.a n = A390335 n

end A390335

/-! ## A390335.P8591411418289211240

`A125171(A139273(n+1))`
-/

namespace A390335.P8591411418289211240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125171 (A139273 (n + 1)).toNat

end

end A390335.P8591411418289211240

namespace A390335

/-- `A125171(A139273(n+1))` -/
def P8591411418289211240.Spec : Prop :=
  ∀ n, P8591411418289211240.a n = A390335 n

end A390335

/-! ## A390335.P5225316931575386632

`A193924(A139275(n+1))`
-/

namespace A390335.P5225316931575386632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193924 (A139275 (n + 1)).toNat

end

end A390335.P5225316931575386632

namespace A390335

/-- `A193924(A139275(n+1))` -/
def P5225316931575386632.Spec : Prop :=
  ∀ n, P5225316931575386632.a n = A390335 n

end A390335

/-! ## A390335.P11001792357429143935

`A125172(A360417(n+1))`
-/

namespace A390335.P11001792357429143935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125172 (A360417 (n + 1)).toNat

end

end A390335.P11001792357429143935

namespace A390335

/-- `A125172(A360417(n+1))` -/
def P11001792357429143935.Spec : Prop :=
  ∀ n, P11001792357429143935.a n = A390335 n

end A390335

/-!
# A390336: a(n) = Sum_{k=0..n} binomial(5*n+k+2,n-k).

The programs for A390336, the canonical program `A390336.P5343260717319171687` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390336 has offset 0).

The definition of A390336 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(5*n+#+2, n-#)]` (program `A390336.P5343260717319171687`, by `A390336.P5343260717319171687.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390336.P5343260717319171687

`∑{#}[n, C(5*n+#+2, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390336

/-- `∑{#}[n, C(5*n+#+2, n-#)]` -/
def P5343260717319171687.Spec : Prop :=
  ∀ n, (P5343260717319171687.a n : ℤ) = A390336 n

theorem P5343260717319171687.correct : P5343260717319171687.Spec := by
  intro n
  simp only [A390336]

end A390336

/-! ## A390336.P5611523933222873859

`A038730(A117625(n+1))`
-/

namespace A390336.P5611523933222873859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038730 (A117625 (n + 1)).toNat

end

end A390336.P5611523933222873859

namespace A390336

/-- `A038730(A117625(n+1))` -/
def P5611523933222873859.Spec : Prop :=
  ∀ n, P5611523933222873859.a n = A390336 n

end A390336

/-! ## A390336.P13867148528041533014

`A099573(A132209(3*n+1)-n)`
-/

namespace A390336.P13867148528041533014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A132209 (3 * n + 1) - (n : ℤ)).toNat

end

end A390336.P13867148528041533014

namespace A390336

/-- `A099573(A132209(3*n+1)-n)` -/
def P13867148528041533014.Spec : Prop :=
  ∀ n, P13867148528041533014.a n = A390336 n

end A390336

/-!
# A390337: a(n) = Sum_{k=0..n} binomial(3*n+k-1,n-k).

The programs for A390337, there is no canonical definition to state claims against.
-/

/-! ## A390337.P8495378307262990074

`A038738(A058331(n))`
-/

namespace A390337.P8495378307262990074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038738 (A058331 n).toNat

end

end A390337.P8495378307262990074

/-! ## A390337.P13134866483997915698

`A193667(A117625(n))`
-/

namespace A390337.P13134866483997915698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193667 (A117625 n).toNat

end

end A390337.P13134866483997915698

/-! ## A390337.P8702446180619351611

`A193923(A062725(n))`
-/

namespace A390337.P8702446180619351611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193923 (A062725 n).toNat

end

end A390337.P8702446180619351611

/-! ## A390337.P2386030617275831623

`A193924(A062728(n))`
-/

namespace A390337.P2386030617275831623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193924 (A062728 n).toNat

end

end A390337.P2386030617275831623

/-! ## A390337.P12610003310393868509

`A099573(A081585(n))`
-/

namespace A390337.P12610003310393868509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A081585 n).toNat

end

end A390337.P12610003310393868509

/-!
# A390338: a(n) = Sum_{k=0..n} binomial(4*n+k-1,n-k).

The programs for A390338, there is no canonical definition to state claims against.
-/

/-! ## A390338.P15300288609603721284

`A193923(A139276(n))`
-/

namespace A390338.P15300288609603721284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193923 (A139276 n).toNat

end

end A390338.P15300288609603721284

/-! ## A390338.P9479677389820172256

`A193924(A139277(n))`
-/

namespace A390338.P9479677389820172256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193924 (A139277 n).toNat

end

end A390338.P9479677389820172256

/-! ## A390338.P1330848923468144752

`A193667(A383464(n))`
-/

namespace A390338.P1330848923468144752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193667 (A383464 n).toNat

end

end A390338.P1330848923468144752

/-! ## A390338.P9641242813816647170

`A099573(A022282(n))`
-/

namespace A390338.P9641242813816647170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099573 (A022282 n).toNat

end

end A390338.P9641242813816647170

/-!
# A390339: a(n) = Sum_{k=0..n} binomial(5*n+k-1,n-k).

The programs for A390339, there is no canonical definition to state claims against.
-/

/-! ## A390339.P6467996422374975881

`A038738(A276819(n))`
-/

namespace A390339.P6467996422374975881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038738 (A276819 n).toNat

end

end A390339.P6467996422374975881

/-!
# A390340: Expansion of e.g.f. exp(3*x)*(exp(2*x) - x^2 - x).

The programs for A390340, the canonical program `A390340.P131117153685822912` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390340 has offset 0).

The definition of A390340 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390340.P6955577075151613232

`5^n-n*(n+2)*3^(n-2)`
-/

namespace A390340.P6955577075151613232
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 ^ n : ℚ) - (n * (n + 2) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - 2 : ℤ)

end

end A390340.P6955577075151613232

namespace A390340

/-- `5^n-n*(n+2)*3^(n-2)` -/
def P6955577075151613232.Spec : Prop :=
  ∀ n, P6955577075151613232.a n = (A390340 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6955577075151613232.correct : P6955577075151613232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A390340, Nat.add_sub_cancel, A390340.P6955577075151613232.a, A390340.P131117153685822912.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A390340, Nat.add_sub_cancel, A390340.P6955577075151613232.a, A390340.P131117153685822912.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A390340

/-! ## A390340.P429526857855235217

`ogf((1-10x+33x^2-32x^3)/(1-14x+72x^2-162x^3+135x^4))`
-/

namespace A390340.P429526857855235217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -10, 33, -32] [1, -14, 72, -162, 135] n

end

end A390340.P429526857855235217

namespace A390340

/-- `ogf((1-10x+33x^2-32x^3)/(1-14x+72x^2-162x^3+135x^4))` -/
def P429526857855235217.Spec : Prop :=
  ∀ n, P429526857855235217.a n = A390340 n

/-- Found by the tactic `generating_function`. -/
theorem P429526857855235217.correct : P429526857855235217.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390340, Nat.add_sub_cancel, A390340.P429526857855235217.a, A390340.P131117153685822912.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A390340

/-! ## A390340.P131117153685822912

`14*a(n-1)-72*a(n-2)+162*a(n-3)-135*a(n-4)` with `a(0)=1, a(1)=4, a(2)=17, a(3)=80`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390340

/-- `14*a(n-1)-72*a(n-2)+162*a(n-3)-135*a(n-4)` -/
def P131117153685822912.Spec : Prop :=
  ∀ n, P131117153685822912.a n = A390340 n

theorem P131117153685822912.correct : P131117153685822912.Spec := by
  intro n
  simp only [A390340]

end A390340

/-!
# A390341: Number of vertically centered alternating sign matrices of size 2*n+1.

The programs for A390341, there is no canonical definition to state claims against.
-/

/-! ## A390341.P13521242161527920814

`A047223((a(n-1)+n)²)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A390341.P13521242161527920814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  A047223 ((a (n - 1) + (n : ℤ)) ^ 2).toNat

end

end A390341.P13521242161527920814

/-!
# A390342: Upper (1/2)-midsequence of binomial(n,3) and binomial(n,2); see Comments.

The programs for A390342, the canonical program `A390342.P513797795397079055` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390342 has offset 0).

The definition of A390342 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390342.P513797795397079055

`ceil((n+1)*n*(n-1)/12)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390342

/-- `ceil((n+1)*n*(n-1)/12)` -/
def P513797795397079055.Spec : Prop :=
  ∀ n, P513797795397079055.a n = A390342 n

theorem P513797795397079055.correct : P513797795397079055.Spec := by
  intro n
  simp only [A390342]

end A390342

/-! ## A390342.P8497058416869213063

`ogf((x^2-x^3+2x^4)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`
-/

namespace A390342.P8497058416869213063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -1, 2] [1, -3, 3, -1, -1, 3, -3, 1] n

end

end A390342.P8497058416869213063

namespace A390342

/-- `ogf((x^2-x^3+2x^4)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P8497058416869213063.Spec : Prop :=
  ∀ n, P8497058416869213063.a n = A390342 n

end A390342

/-! ## A390342.P7640546398189468155

`ceil(∑[C(n, 2)/2])`
-/

namespace A390342.P7640546398189468155
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A390342.P7640546398189468155

namespace A390342

/-- `ceil(∑[C(n, 2)/2])` -/
def P7640546398189468155.Spec : Prop :=
  ∀ n, P7640546398189468155.a n = A390342 n

end A390342

/-! ## A390342.P846376728434952406

`round(∑[C(n, 2)/2])`
-/

namespace A390342.P846376728434952406
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A390342.P846376728434952406

namespace A390342

/-- `round(∑[C(n, 2)/2])` -/
def P846376728434952406.Spec : Prop :=
  ∀ n, P846376728434952406.a n = A390342 n

end A390342

/-! ## A390342.P7488217703814818883

`ceil(C(1+n, 3)/2)`
-/

namespace A390342.P7488217703814818883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (1 + n) 3 : ℚ) / 2⌉

end

end A390342.P7488217703814818883

namespace A390342

/-- `ceil(C(1+n, 3)/2)` -/
def P7488217703814818883.Spec : Prop :=
  ∀ n, P7488217703814818883.a n = A390342 n

end A390342

/-! ## A390342.P7969897144627892179

`round(C(n+1, 3)/2)`
-/

namespace A390342.P7969897144627892179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (n + 1) 3 : ℚ) / 2)

end

end A390342.P7969897144627892179

namespace A390342

/-- `round(C(n+1, 3)/2)` -/
def P7969897144627892179.Spec : Prop :=
  ∀ n, P7969897144627892179.a n = A390342 n

end A390342

/-! ## A390342.P14715791698224369545

`floor((∑[C(n, 2)]+1)/2)`
-/

namespace A390342.P14715791698224369545
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / 2⌋

end

end A390342.P14715791698224369545

namespace A390342

/-- `floor((∑[C(n, 2)]+1)/2)` -/
def P14715791698224369545.Spec : Prop :=
  ∀ n, P14715791698224369545.a n = A390342 n

end A390342

/-! ## A390342.P1394654504569088184

`floor((C(n+1, 3)+1)/2)`
-/

namespace A390342.P1394654504569088184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + 1) 3 + 1 : ℚ) / 2⌋

end

end A390342.P1394654504569088184

namespace A390342

/-- `floor((C(n+1, 3)+1)/2)` -/
def P1394654504569088184.Spec : Prop :=
  ∀ n, P1394654504569088184.a n = A390342 n

end A390342

/-! ## A390342.P3080222541313117268

`∑[∑[a(n-4)+2]]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0`
-/

namespace A390342.P3080222541313117268
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 0] fun n f2 =>
  f2 (n - 4) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390342.P3080222541313117268

namespace A390342

/-- `∑[∑[a(n-4)+2]]` -/
def P3080222541313117268.Spec : Prop :=
  ∀ n, (P3080222541313117268.a n : ℤ) = A390342 n

end A390342

/-! ## A390342.P2638900930840946028

`floor(∑[(1-n)²/2]-a(n-1))` with `a(0)=0`
-/

namespace A390342.P2638900930840946028
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 - (n : ℤ)) ^ 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j - (a (n - 1) : ℚ)⌋

end

end A390342.P2638900930840946028

namespace A390342

/-- `floor(∑[(1-n)²/2]-a(n-1))` -/
def P2638900930840946028.Spec : Prop :=
  ∀ n, P2638900930840946028.a n = A390342 n

end A390342

/-! ## A390342.P5732248672644534138

`∑[A398152(n)]-(n+1)²`
-/

namespace A390342.P5732248672644534138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398152 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ((n + 1) ^ 2 : ℤ)

end

end A390342.P5732248672644534138

namespace A390342

/-- `∑[A398152(n)]-(n+1)²` -/
def P5732248672644534138.Spec : Prop :=
  ∀ n, P5732248672644534138.a n = A390342 n

end A390342

/-! ## A390342.P3137272893588834570

`A054925(n)+A011894(n)`
-/

namespace A390342.P3137272893588834570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054925 n + A011894 n

end

end A390342.P3137272893588834570

namespace A390342

/-- `A054925(n)+A011894(n)` -/
def P3137272893588834570.Spec : Prop :=
  ∀ n, P3137272893588834570.a n = A390342 n

end A390342

/-! ## A390342.P6847742794020627678

`A390347(n)+A161680(n)`
-/

namespace A390342.P6847742794020627678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390347 n + A161680 n

end

end A390342.P6847742794020627678

namespace A390342

/-- `A390347(n)+A161680(n)` -/
def P6847742794020627678.Spec : Prop :=
  ∀ n, P6847742794020627678.a n = A390342 n

end A390342

/-! ## A390342.P1166007131325930722

`A000217(n)+A390343(n)-A000292(n)`
-/

namespace A390342.P1166007131325930722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n + (A390343 n - A000292 n)

end

end A390342.P1166007131325930722

namespace A390342

/-- `A000217(n)+A390343(n)-A000292(n)` -/
def P1166007131325930722.Spec : Prop :=
  ∀ n, P1166007131325930722.a n = A390342 n

end A390342

/-! ## A390342.P12535074397849640796

`A007290(n+1)-A011886(n+1)`
-/

namespace A390342.P12535074397849640796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007290 (n + 1) - A011886 (n + 1)

end

end A390342.P12535074397849640796

namespace A390342

/-- `A007290(n+1)-A011886(n+1)` -/
def P12535074397849640796.Spec : Prop :=
  ∀ n, P12535074397849640796.a n = A390342 n

end A390342

/-! ## A390342.P2562218823883623597

`A000292(n)-(A011894(n+1)+A000217(n))`
-/

namespace A390342.P2562218823883623597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n - (A011894 (n + 1) + A000217 n)

end

end A390342.P2562218823883623597

namespace A390342

/-- `A000292(n)-(A011894(n+1)+A000217(n))` -/
def P2562218823883623597.Spec : Prop :=
  ∀ n, P2562218823883623597.a n = A390342 n

end A390342

/-! ## A390342.P6334442217339150463

`A390343(n)-(A390345(n)+A011849(n+1))`
-/

namespace A390342.P6334442217339150463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390343 n - (A390345 n + A011849 (n + 1))

end

end A390342.P6334442217339150463

namespace A390342

/-- `A390343(n)-(A390345(n)+A011849(n+1))` -/
def P6334442217339150463.Spec : Prop :=
  ∀ n, P6334442217339150463.a n = A390342 n

end A390342

/-! ## A390342.P9499536053454115690

`A011894(n+1)+A390343(n)-A011886(n+1)`
-/

namespace A390342.P9499536053454115690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011894 (n + 1) + (A390343 n - A011886 (n + 1))

end

end A390342.P9499536053454115690

namespace A390342

/-- `A011894(n+1)+A390343(n)-A011886(n+1)` -/
def P9499536053454115690.Spec : Prop :=
  ∀ n, P9499536053454115690.a n = A390342 n

end A390342

/-!
# A390343: Upper (3/2)-midsequence of binomial(n,3) and binomial(n,2); see Comments.

The programs for A390343, the canonical program `A390343.P15987417995135165692` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390343 has offset 0).

The definition of A390343 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390343.P15987417995135165692

`ceil((n^3-n)/4)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390343

/-- `ceil((n^3-n)/4)` -/
def P15987417995135165692.Spec : Prop :=
  ∀ n, P15987417995135165692.a n = A390343 n

theorem P15987417995135165692.correct : P15987417995135165692.Spec := by
  intro n
  simp only [A390343]

end A390343

/-! ## A390343.P10926926015205375090

`ogf((2x^2+3x^4+x^5)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`
-/

namespace A390343.P10926926015205375090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 2, 0, 3, 1] [1, -3, 3, -1, -1, 3, -3, 1] n

end

end A390343.P10926926015205375090

namespace A390343

/-- `ogf((2x^2+3x^4+x^5)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P10926926015205375090.Spec : Prop :=
  ∀ n, P10926926015205375090.a n = A390343 n

end A390343

/-! ## A390343.P5650964353462548838

`round(3*∑[C(n, 2)/2])`
-/

namespace A390343.P5650964353462548838
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 * (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A390343.P5650964353462548838

namespace A390343

/-- `round(3*∑[C(n, 2)/2])` -/
def P5650964353462548838.Spec : Prop :=
  ∀ n, P5650964353462548838.a n = A390343 n

end A390343

/-! ## A390343.P906656894278496719

`round(Δ[C(C(n, 2), 2)/2])`
-/

namespace A390343.P906656894278496719
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Nat.choose n 2) 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A390343.P906656894278496719

namespace A390343

/-- `round(Δ[C(C(n, 2), 2)/2])` -/
def P906656894278496719.Spec : Prop :=
  ∀ n, P906656894278496719.a n = A390343 n

end A390343

/-! ## A390343.P2508632593290222405

`round(3/2*C(n+1, 3))`
-/

namespace A390343.P2508632593290222405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 : ℚ) / 2 * (Nat.choose (n + 1) 3 : ℚ))

end

end A390343.P2508632593290222405

namespace A390343

/-- `round(3/2*C(n+1, 3))` -/
def P2508632593290222405.Spec : Prop :=
  ∀ n, P2508632593290222405.a n = A390343 n

end A390343

/-! ## A390343.P17644565020368543159

`floor((∑[3*C(n, 2)]+1)/2)`
-/

namespace A390343.P17644565020368543159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / 2⌋

end

end A390343.P17644565020368543159

namespace A390343

/-- `floor((∑[3*C(n, 2)]+1)/2)` -/
def P17644565020368543159.Spec : Prop :=
  ∀ n, P17644565020368543159.a n = A390343 n

end A390343

/-! ## A390343.P13710478297384594481

`floor((1+(n+1)*C(n, 2))/2)`
-/

namespace A390343.P13710478297384594481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + (n + 1) * Nat.choose n 2 : ℚ) / 2⌋

end

end A390343.P13710478297384594481

namespace A390343

/-- `floor((1+(n+1)*C(n, 2))/2)` -/
def P13710478297384594481.Spec : Prop :=
  ∀ n, P13710478297384594481.a n = A390343 n

end A390343

/-! ## A390343.P6274268080704638528

`round((n+1)/4*lcm(n, n-1))`
-/

namespace A390343.P6274268080704638528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / 4 * (Int.lcm (n : ℤ) ((n : ℤ) - 1) : ℚ))

end

end A390343.P6274268080704638528

namespace A390343

/-- `round((n+1)/4*lcm(n, n-1))` -/
def P6274268080704638528.Spec : Prop :=
  ∀ n, P6274268080704638528.a n = A390343 n

end A390343

/-! ## A390343.P3046606159250684909

`floor(A158842(n)/2)`
-/

namespace A390343.P3046606159250684909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A158842 n : ℚ) / 2⌋

end

end A390343.P3046606159250684909

namespace A390343

/-- `floor(A158842(n)/2)` -/
def P3046606159250684909.Spec : Prop :=
  ∀ n, P3046606159250684909.a n = A390343 n

end A390343

/-! ## A390343.P16547324386818097929

`round(A135503(n)/2)`
-/

namespace A390343.P16547324386818097929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A135503 n : ℚ) / 2)

end

end A390343.P16547324386818097929

namespace A390343

/-- `round(A135503(n)/2)` -/
def P16547324386818097929.Spec : Prop :=
  ∀ n, P16547324386818097929.a n = A390343 n

end A390343

/-! ## A390343.P12728214977751671987

`A390347(n)+A005581(n)`
-/

namespace A390343.P12728214977751671987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390347 n + A005581 n

end

end A390343.P12728214977751671987

namespace A390343

/-- `A390347(n)+A005581(n)` -/
def P12728214977751671987.Spec : Prop :=
  ∀ n, P12728214977751671987.a n = A390343 n

end A390343

/-! ## A390343.P1775004482942402305

`A011934(n)-A319007(n+1)`
-/

namespace A390343.P1775004482942402305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011934 n - A319007 (n + 1)

end

end A390343.P1775004482942402305

namespace A390343

/-- `A011934(n)-A319007(n+1)` -/
def P1775004482942402305.Spec : Prop :=
  ∀ n, P1775004482942402305.a n = A390343 n

end A390343

/-! ## A390343.P5682541988993472099

`A000292(n)+A390342(n)-A000217(n)`
-/

namespace A390343.P5682541988993472099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n + (A390342 n - A000217 n)

end

end A390343.P5682541988993472099

namespace A390343

/-- `A000292(n)+A390342(n)-A000217(n)` -/
def P5682541988993472099.Spec : Prop :=
  ∀ n, P5682541988993472099.a n = A390343 n

end A390343

/-! ## A390343.P6559776556313631476

`A135503(n)-A011886(n+1)`
-/

namespace A390343.P6559776556313631476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135503 n - A011886 (n + 1)

end

end A390343.P6559776556313631476

namespace A390343

/-- `A135503(n)-A011886(n+1)` -/
def P6559776556313631476.Spec : Prop :=
  ∀ n, P6559776556313631476.a n = A390343 n

end A390343

/-! ## A390343.P3981395906573821551

`A011894(n+1)+2*A390342(n)`
-/

namespace A390343.P3981395906573821551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011894 (n + 1) + 2 * A390342 n

end

end A390343.P3981395906573821551

namespace A390343

/-- `A011894(n+1)+2*A390342(n)` -/
def P3981395906573821551.Spec : Prop :=
  ∀ n, P3981395906573821551.a n = A390343 n

end A390343

/-!
# A390344: Upper (1/3)-midsequence of binomial(n,3) and binomial(n,2); see Comments.

The programs for A390344, the canonical program `A390344.P7519425380196386925` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390344 has offset 0).

The definition of A390344 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390344.P7519425380196386925

`ceil((n^3-n)/18)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390344

/-- `ceil((n^3-n)/18)` -/
def P7519425380196386925.Spec : Prop :=
  ∀ n, P7519425380196386925.a n = A390344 n

theorem P7519425380196386925.correct : P7519425380196386925.Spec := by
  intro n
  simp only [A390344]

end A390344

/-! ## A390344.P4905858968319870162

`ogf((x^2-2x^3+2x^4-x^6+x^7)/(1-4x+6x^2-3x^3-3x^4+6x^5-3x^6-3x^7+6x^8-4x^9+x^10))`
-/

namespace A390344.P4905858968319870162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -2, 2, 0, -1, 1] [1, -4, 6, -3, -3, 6, -3, -3, 6, -4, 1] n

end

end A390344.P4905858968319870162

namespace A390344

/-- `ogf((x^2-2x^3+2x^4-x^6+x^7)/(1-4x+6x^2-3x^3-3x^4+6x^5-3x^6-3x^7+6x^8-4x^9+x^10))` -/
def P4905858968319870162.Spec : Prop :=
  ∀ n, P4905858968319870162.a n = A390344 n

end A390344

/-! ## A390344.P4423625302811551636

`ceil(∑[C(n, 2)]/3)`
-/

namespace A390344.P4423625302811551636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌉

end

end A390344.P4423625302811551636

namespace A390344

/-- `ceil(∑[C(n, 2)]/3)` -/
def P4423625302811551636.Spec : Prop :=
  ∀ n, P4423625302811551636.a n = A390344 n

end A390344

/-! ## A390344.P13487777940962769306

`ceil(C(1+n, 3)/3)`
-/

namespace A390344.P13487777940962769306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.choose (1 + n) 3 : ℚ) / 3⌉

end

end A390344.P13487777940962769306

namespace A390344

/-- `ceil(C(1+n, 3)/3)` -/
def P13487777940962769306.Spec : Prop :=
  ∀ n, P13487777940962769306.a n = A390344 n

end A390344

/-! ## A390344.P14911606889129231136

`floor((2+∑[C(n, 2)])/3)`
-/

namespace A390344.P14911606889129231136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 + ∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A390344.P14911606889129231136

namespace A390344

/-- `floor((2+∑[C(n, 2)])/3)` -/
def P14911606889129231136.Spec : Prop :=
  ∀ n, P14911606889129231136.a n = A390344 n

end A390344

/-! ## A390344.P12613010953710981988

`round((∑[C(n, 2)]+1)/3)`
-/

namespace A390344.P12613010953710981988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℚ) / 3)

end

end A390344.P12613010953710981988

namespace A390344

/-- `round((∑[C(n, 2)]+1)/3)` -/
def P12613010953710981988.Spec : Prop :=
  ∀ n, P12613010953710981988.a n = A390344 n

end A390344

/-! ## A390344.P7657267934586442055

`floor((2+C(n+1, 3))/3)`
-/

namespace A390344.P7657267934586442055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + Nat.choose (n + 1) 3 : ℚ) / 3⌋

end

end A390344.P7657267934586442055

namespace A390344

/-- `floor((2+C(n+1, 3))/3)` -/
def P7657267934586442055.Spec : Prop :=
  ∀ n, P7657267934586442055.a n = A390344 n

end A390344

/-! ## A390344.P7132976841953567800

`round((C(n+1, 3)+1)/3)`
-/

namespace A390344.P7132976841953567800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose (n + 1) 3 + 1 : ℚ) / 3)

end

end A390344.P7132976841953567800

namespace A390344

/-- `round((C(n+1, 3)+1)/3)` -/
def P7132976841953567800.Spec : Prop :=
  ∀ n, P7132976841953567800.a n = A390344 n

end A390344

/-! ## A390344.P12877751403083921101

`floor((∑[abs(A000217(n)-n)]-1)/3)+1`
-/

namespace A390344.P12877751403083921101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000217 n - (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / 3⌋ + 1

end

end A390344.P12877751403083921101

namespace A390344

/-- `floor((∑[abs(A000217(n)-n)]-1)/3)+1` -/
def P12877751403083921101.Spec : Prop :=
  ∀ n, P12877751403083921101.a n = A390344 n

end A390344

/-!
# A390345: Upper (2/3)-midsequence of binomial(n,3) and binomial(n,2); see Comments.

The programs for A390345, the canonical program `A390345.P7163732838848139157` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390345 has offset 0).

The definition of A390345 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390345.P7163732838848139157

`ceil((n^3-n)/9)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390345

/-- `ceil((n^3-n)/9)` -/
def P7163732838848139157.Spec : Prop :=
  ∀ n, P7163732838848139157.a n = A390345 n

theorem P7163732838848139157.correct : P7163732838848139157.Spec := by
  intro n
  simp only [A390345]

end A390345

/-! ## A390345.P2829618442190619886

`ogf((x^2-x^3+x^4+x^5-2x^6+2x^7)/(1-4x+6x^2-3x^3-3x^4+6x^5-3x^6-3x^7+6x^8-4x^9+x^10))`
-/

namespace A390345.P2829618442190619886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, -1, 1, 1, -2, 2] [1, -4, 6, -3, -3, 6, -3, -3, 6, -4, 1] n

end

end A390345.P2829618442190619886

namespace A390345

/-- `ogf((x^2-x^3+x^4+x^5-2x^6+2x^7)/(1-4x+6x^2-3x^3-3x^4+6x^5-3x^6-3x^7+6x^8-4x^9+x^10))` -/
def P2829618442190619886.Spec : Prop :=
  ∀ n, P2829618442190619886.a n = A390345 n

end A390345

/-! ## A390345.P17026410941556817861

`floor((2+∑[2*C(n, 2)])/3)`
-/

namespace A390345.P17026410941556817861
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 + ∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 3⌋

end

end A390345.P17026410941556817861

namespace A390345

/-- `floor((2+∑[2*C(n, 2)])/3)` -/
def P17026410941556817861.Spec : Prop :=
  ∀ n, P17026410941556817861.a n = A390345 n

end A390345

/-! ## A390345.P3241575977935349174

`floor(2*(C(n+1, 3)+1)/3)`
-/

namespace A390345.P3241575977935349174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * (Nat.choose (n + 1) 3 + 1) : ℚ) / 3⌋

end

end A390345.P3241575977935349174

namespace A390345

/-- `floor(2*(C(n+1, 3)+1)/3)` -/
def P3241575977935349174.Spec : Prop :=
  ∀ n, P3241575977935349174.a n = A390345 n

end A390345

/-! ## A390345.P9086454395270549956

`floor((xor(1, ∑[n²-n])+1)/3)`
-/

namespace A390345.P9086454395270549956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 1 : ℚ) / 3⌋

end

end A390345.P9086454395270549956

namespace A390345

/-- `floor((xor(1, ∑[n²-n])+1)/3)` -/
def P9086454395270549956.Spec : Prop :=
  ∀ n, P9086454395270549956.a n = A390345 n

end A390345

/-! ## A390345.P2605829416568792573

`C(n+1, 3)-floor(C(n+1, 3)/3)`
-/

namespace A390345.P2605829416568792573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 3 : ℤ) - ⌊(Nat.choose (n + 1) 3 : ℚ) / 3⌋

end

end A390345.P2605829416568792573

namespace A390345

/-- `C(n+1, 3)-floor(C(n+1, 3)/3)` -/
def P2605829416568792573.Spec : Prop :=
  ∀ n, P2605829416568792573.a n = A390345 n

end A390345

/-! ## A390345.P10898681978440249045

`floor(∑[(n+1-a(2%n))*n]/3)` with `a(0)=2`
-/

namespace A390345.P10898681978440249045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  ((n : ℤ) + (1 - f1 (2 % n))) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A390345.P10898681978440249045

namespace A390345

/-- `floor(∑[(n+1-a(2%n))*n]/3)` -/
def P10898681978440249045.Spec : Prop :=
  ∀ n, P10898681978440249045.a n = A390345 n

end A390345

/-! ## A390345.P10478113844547874977

`floor((A274077(n)-(n-2))/9)`
-/

namespace A390345.P10478113844547874977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A274077 n - ((n : ℤ) - 2) : ℚ) / 9⌋

end

end A390345.P10478113844547874977

namespace A390345

/-- `floor((A274077(n)-(n-2))/9)` -/
def P10478113844547874977.Spec : Prop :=
  ∀ n, P10478113844547874977.a n = A390345 n

end A390345

/-! ## A390345.P17238078504319699551

`floor((floor(A061600(n)/3)+2)/3)`
-/

namespace A390345.P17238078504319699551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(⌊(A061600 n : ℚ) / 3⌋ + 2 : ℚ) / 3⌋

end

end A390345.P17238078504319699551

namespace A390345

/-- `floor((floor(A061600(n)/3)+2)/3)` -/
def P17238078504319699551.Spec : Prop :=
  ∀ n, P17238078504319699551.a n = A390345 n

end A390345

/-! ## A390345.P1972406057779834333

`floor((∑[A000290(n)-n]+2)/3)`
-/

namespace A390345.P1972406057779834333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 2 : ℤ) : ℚ) / 3⌋

end

end A390345.P1972406057779834333

namespace A390345

/-- `floor((∑[A000290(n)-n]+2)/3)` -/
def P1972406057779834333.Spec : Prop :=
  ∀ n, P1972406057779834333.a n = A390345 n

end A390345

/-! ## A390345.P16981350321374129539

`round((A007290(n+1)+1)/3)`
-/

namespace A390345.P16981350321374129539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A007290 (n + 1) + 1 : ℚ) / 3)

end

end A390345.P16981350321374129539

namespace A390345

/-- `round((A007290(n+1)+1)/3)` -/
def P16981350321374129539.Spec : Prop :=
  ∀ n, P16981350321374129539.a n = A390345 n

end A390345

/-! ## A390345.P8713990524468661449

`A000292(n)-(A011849(n+1)+A000217(n))`
-/

namespace A390345.P8713990524468661449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 n - (A011849 (n + 1) + A000217 n)

end

end A390345.P8713990524468661449

namespace A390345

/-- `A000292(n)-(A011849(n+1)+A000217(n))` -/
def P8713990524468661449.Spec : Prop :=
  ∀ n, P8713990524468661449.a n = A390345 n

end A390345

/-! ## A390345.P4338270187816611607

`floor((2+∑[(n-1)*A004526(2*n+1)])/3)`
-/

namespace A390345.P4338270187816611607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A004526 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 + ∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3⌋

end

end A390345.P4338270187816611607

namespace A390345

/-- `floor((2+∑[(n-1)*A004526(2*n+1)])/3)` -/
def P4338270187816611607.Spec : Prop :=
  ∀ n, P4338270187816611607.a n = A390345 n

end A390345

/-!
# A390346: Lower (1/2)-midsequence of binomial(n,3) and (-1)*binomial(n,2); see Comments.

The programs for A390346, the canonical program `A390346.P6878981634822835949` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390346 has offset 0).

The definition of A390346 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390346.P6878981634822835949

`floor(n*(n-1)*(n-5)/12)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390346

/-- `floor(n*(n-1)*(n-5)/12)` -/
def P6878981634822835949.Spec : Prop :=
  ∀ n, P6878981634822835949.a n = A390346 n

theorem P6878981634822835949.correct : P6878981634822835949.Spec := by
  intro n
  simp only [A390346]

end A390346

/-! ## A390346.P1721835505645491611

`ogf((-x^2+2x^3-x^4+x^5+x^6)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`
-/

namespace A390346.P1721835505645491611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, -1, 2, -1, 1, 1] [1, -3, 3, -1, -1, 3, -3, 1] n

end

end A390346.P1721835505645491611

namespace A390346

/-- `ogf((-x^2+2x^3-x^4+x^5+x^6)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P1721835505645491611.Spec : Prop :=
  ∀ n, P1721835505645491611.a n = A390346 n

end A390346

/-! ## A390346.P2865247212521941490

`floor(∑[C(n, 2)]/2)-(∑[n]-n)`
-/

namespace A390346.P2865247212521941490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋ - (((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ))

end

end A390346.P2865247212521941490

namespace A390346

/-- `floor(∑[C(n, 2)]/2)-(∑[n]-n)` -/
def P2865247212521941490.Spec : Prop :=
  ∀ n, P2865247212521941490.a n = A390346 n

end A390346

/-! ## A390346.P9416389096259779061

`∑[∑[a(n-4)+2]]` with `a(0)=0, a(1)=0, a(2)=-1, a(3)=1, a(4)=0, a(5)=1`
-/

namespace A390346.P9416389096259779061
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, -1, 1, 0, 1] fun n f2 =>
  f2 (n - 4) + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390346.P9416389096259779061

namespace A390346

/-- `∑[∑[a(n-4)+2]]` -/
def P9416389096259779061.Spec : Prop :=
  ∀ n, P9416389096259779061.a n = A390346 n

end A390346

/-! ## A390346.P11413656568958657896

`A212772(n)-1`
-/

namespace A390346.P11413656568958657896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212772 n - 1

end

end A390346.P11413656568958657896

namespace A390346

/-- `A212772(n)-1` -/
def P11413656568958657896.Spec : Prop :=
  ∀ n, P11413656568958657896.a n = A390346 n

end A390346

/-! ## A390346.P5845984927438165262

`A175287(n)-A330133(n)`
-/

namespace A390346.P5845984927438165262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175287 n - A330133 n

end

end A390346.P5845984927438165262

namespace A390346

/-- `A175287(n)-A330133(n)` -/
def P5845984927438165262.Spec : Prop :=
  ∀ n, P5845984927438165262.a n = A390346 n

end A390346

/-! ## A390346.P10223906534364297586

`A011886(n)-(A390342(n)+A011894(n))`
-/

namespace A390346.P10223906534364297586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011886 n - (A390342 n + A011894 n)

end

end A390346.P10223906534364297586

namespace A390346

/-- `A011886(n)-(A390342(n)+A011894(n))` -/
def P10223906534364297586.Spec : Prop :=
  ∀ n, P10223906534364297586.a n = A390346 n

end A390346

/-! ## A390346.P17250296181248184810

`A011894(n+1)-C(n, 2)`
-/

namespace A390346.P17250296181248184810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011894 (n + 1) - (Nat.choose n 2 : ℤ)

end

end A390346.P17250296181248184810

namespace A390346

/-- `A011894(n+1)-C(n, 2)` -/
def P17250296181248184810.Spec : Prop :=
  ∀ n, P17250296181248184810.a n = A390346 n

end A390346

/-! ## A390346.P13528250879305805132

`A023443(A212772(n))`
-/

namespace A390346.P13528250879305805132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A212772 n).toNat

end

end A390346.P13528250879305805132

namespace A390346

/-- `A023443(A212772(n))` -/
def P13528250879305805132.Spec : Prop :=
  ∀ n, P13528250879305805132.a n = A390346 n

end A390346

/-!
# A390347: Upper (1/2)-midsequence of binomial(n,3) and (-1)*binomial(n,2); see Comments.

The programs for A390347, the canonical program `A390347.P9545958900628826075` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390347 has offset 0).

The definition of A390347 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390347.P9545958900628826075

`ceil(n*(n-1)*(n-5)/12)`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390347

/-- `ceil(n*(n-1)*(n-5)/12)` -/
def P9545958900628826075.Spec : Prop :=
  ∀ n, P9545958900628826075.a n = A390347 n

theorem P9545958900628826075.correct : P9545958900628826075.Spec := by
  intro n
  simp only [A390347]

end A390347

/-! ## A390347.P12760652133375432477

`ogf((-x^3+2x^4+x^6)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))`
-/

namespace A390347.P12760652133375432477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, -1, 2, 0, 1] [1, -3, 3, -1, -1, 3, -3, 1] n

end

end A390347.P12760652133375432477

namespace A390347

/-- `ogf((-x^3+2x^4+x^6)/(1-3x+3x^2-x^3-x^4+3x^5-3x^6+x^7))` -/
def P12760652133375432477.Spec : Prop :=
  ∀ n, P12760652133375432477.a n = A390347 n

end A390347

/-! ## A390347.P17880852358698546427

`round(∑[C(n, 2)/2])-C(n, 2)`
-/

namespace A390347.P17880852358698546427
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose n 2 : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j) - (Nat.choose n 2 : ℤ)

end

end A390347.P17880852358698546427

namespace A390347

/-- `round(∑[C(n, 2)/2])-C(n, 2)` -/
def P17880852358698546427.Spec : Prop :=
  ∀ n, P17880852358698546427.a n = A390347 n

end A390347

/-! ## A390347.P12965945513725054414

`ceil(∑[n-3+a(n-1)]/2)-1` with `a(0)=2`
-/

namespace A390347.P12965945513725054414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  (n : ℤ) - 3 + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2⌉ - 1

end

end A390347.P12965945513725054414

namespace A390347

/-- `ceil(∑[n-3+a(n-1)]/2)-1` -/
def P12965945513725054414.Spec : Prop :=
  ∀ n, P12965945513725054414.a n = A390347 n

end A390347

/-! ## A390347.P7053437116949984213

`floor((∑[a(n-1)+n-3]+1)/2)` with `a(0)=0, a(1)=0`
-/

namespace A390347.P7053437116949984213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  f1 (n - 1) + (n : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℤ) : ℚ) / 2⌋

end

end A390347.P7053437116949984213

namespace A390347

/-- `floor((∑[a(n-1)+n-3]+1)/2)` -/
def P7053437116949984213.Spec : Prop :=
  ∀ n, P7053437116949984213.a n = A390347 n

end A390347

/-! ## A390347.P14001141462207831308

`floor((A050407(n)-n+1)/2)`
-/

namespace A390347.P14001141462207831308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A050407 n - (n : ℤ) + 1 : ℚ) / 2⌋

end

end A390347.P14001141462207831308

namespace A390347

/-- `floor((A050407(n)-n+1)/2)` -/
def P14001141462207831308.Spec : Prop :=
  ∀ n, P14001141462207831308.a n = A390347 n

end A390347

/-! ## A390347.P2195857386311827092

`A011894(n)-floor(C(n, 2)/2)`
-/

namespace A390347.P2195857386311827092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011894 n - ⌊(Nat.choose n 2 : ℚ) / 2⌋

end

end A390347.P2195857386311827092

namespace A390347

/-- `A011894(n)-floor(C(n, 2)/2)` -/
def P2195857386311827092.Spec : Prop :=
  ∀ n, P2195857386311827092.a n = A390347 n

end A390347

/-! ## A390347.P15701555104162627638

`A390343(n)-(n²-n+C(n, 3))`
-/

namespace A390347.P15701555104162627638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390343 n - ((n ^ 2 : ℤ) - (n : ℤ) + (Nat.choose n 3 : ℤ))

end

end A390347.P15701555104162627638

namespace A390347

/-- `A390343(n)-(n²-n+C(n, 3))` -/
def P15701555104162627638.Spec : Prop :=
  ∀ n, P15701555104162627638.a n = A390347 n

end A390347

/-! ## A390347.P9266299338323917721

`floor((A004006(n)-n²)/2+1/2)`
-/

namespace A390347.P9266299338323917721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A004006 n - (n ^ 2 : ℤ) : ℚ) / 2 + (1 : ℚ) / 2⌋

end

end A390347.P9266299338323917721

namespace A390347

/-- `floor((A004006(n)-n²)/2+1/2)` -/
def P9266299338323917721.Spec : Prop :=
  ∀ n, P9266299338323917721.a n = A390347 n

end A390347

/-! ## A390347.P743604611659056887

`round(3/2*C(n+1, 3))-A005581(n)`
-/

namespace A390347.P743604611659056887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 : ℚ) / 2 * (Nat.choose (n + 1) 3 : ℚ)) - A005581 n

end

end A390347.P743604611659056887

namespace A390347

/-- `round(3/2*C(n+1, 3))-A005581(n)` -/
def P743604611659056887.Spec : Prop :=
  ∀ n, P743604611659056887.a n = A390347 n

end A390347

/-! ## A390347.P10844774536264225896

`A011894(n)-A011848(n)`
-/

namespace A390347.P10844774536264225896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011894 n - A011848 n

end

end A390347.P10844774536264225896

namespace A390347

/-- `A011894(n)-A011848(n)` -/
def P10844774536264225896.Spec : Prop :=
  ∀ n, P10844774536264225896.a n = A390347 n

end A390347

/-! ## A390347.P13463493915163540259

`A212772(n)-A152822(n)`
-/

namespace A390347.P13463493915163540259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212772 n - A152822 n

end

end A390347.P13463493915163540259

namespace A390347

/-- `A212772(n)-A152822(n)` -/
def P13463493915163540259.Spec : Prop :=
  ∀ n, P13463493915163540259.a n = A390347 n

end A390347

/-! ## A390347.P1327631392794948390

`A390343(n)-A005581(n)`
-/

namespace A390347.P1327631392794948390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390343 n - A005581 n

end

end A390347.P1327631392794948390

namespace A390347

/-- `A390343(n)-A005581(n)` -/
def P1327631392794948390.Spec : Prop :=
  ∀ n, P1327631392794948390.a n = A390347 n

end A390347

/-! ## A390347.P12171240385465234106

`A390342(n)-A161680(n)`
-/

namespace A390347.P12171240385465234106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390342 n - A161680 n

end

end A390347.P12171240385465234106

namespace A390347

/-- `A390342(n)-A161680(n)` -/
def P12171240385465234106.Spec : Prop :=
  ∀ n, P12171240385465234106.a n = A390347 n

end A390347

/-! ## A390347.P432568229700358001

`A011886(n)-(A011894(n+1)+A011894(n))`
-/

namespace A390347.P432568229700358001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011886 n - (A011894 (n + 1) + A011894 n)

end

end A390347.P432568229700358001

namespace A390347

/-- `A011886(n)-(A011894(n+1)+A011894(n))` -/
def P432568229700358001.Spec : Prop :=
  ∀ n, P432568229700358001.a n = A390347 n

end A390347

/-! ## A390347.P17807944180785500163

`A011842(2*n)-A011886(n+1)`
-/

namespace A390347.P17807944180785500163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011842 (2 * n) - A011886 (n + 1)

end

end A390347.P17807944180785500163

namespace A390347

/-- `A011842(2*n)-A011886(n+1)` -/
def P17807944180785500163.Spec : Prop :=
  ∀ n, P17807944180785500163.a n = A390347 n

end A390347

/-!
# A390348: Lower (1/2)-midsequence of Fibonacci numbers (A000045) and tribonacci numbers (A000213); see Comments.

The programs for A390348, the canonical program `A390348.P3251590021538036811` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390348 has offset 0).

The definition of A390348 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390348.P3251590021538036811

`ogf((x-x^2-x^3-x^4+x^5)/(1-2x-x^2+4x^4+2x^5-x^6-2x^7-x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390348

/-- `ogf((x-x^2-x^3-x^4+x^5)/(1-2x-x^2+4x^4+2x^5-x^6-2x^7-x^8))` -/
def P3251590021538036811.Spec : Prop :=
  ∀ n, P3251590021538036811.a n = A390348 n

theorem P3251590021538036811.correct : P3251590021538036811.Spec := by
  intro n
  simp only [A390348]

end A390348

/-! ## A390348.P12405491163351906346

`A390349(n)-A079978(n)`
-/

namespace A390348.P12405491163351906346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390349 n - A079978 n

end

end A390348.P12405491163351906346

namespace A390348

/-- `A390349(n)-A079978(n)` -/
def P12405491163351906346.Spec : Prop :=
  ∀ n, P12405491163351906346.a n = A390348 n

end A390348

/-! ## A390348.P9155039549247403822

`A390349(n)-∑[A102283(n+1)]`
-/

namespace A390348.P9155039549247403822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390349 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390348.P9155039549247403822

namespace A390348

/-- `A390349(n)-∑[A102283(n+1)]` -/
def P9155039549247403822.Spec : Prop :=
  ∀ n, P9155039549247403822.a n = A390348 n

end A390348

/-! ## A390348.P18124956377467784590

`A092220(2*n+3)+A390349(n)-1`
-/

namespace A390348.P18124956377467784590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 (2 * n + 3) + (A390349 n - 1)

end

end A390348.P18124956377467784590

namespace A390348

/-- `A092220(2*n+3)+A390349(n)-1` -/
def P18124956377467784590.Spec : Prop :=
  ∀ n, P18124956377467784590.a n = A390348 n

end A390348

/-! ## A390348.P7026180621514304897

`floor((A000045(n)+A000213(n))/2)`
-/

namespace A390348.P7026180621514304897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A000045 n + A000213 n : ℚ) / 2⌋

end

end A390348.P7026180621514304897

namespace A390348

/-- `floor((A000045(n)+A000213(n))/2)` -/
def P7026180621514304897.Spec : Prop :=
  ∀ n, P7026180621514304897.a n = A390348 n

end A390348

/-! ## A390348.P7065998584641112863

`A000045(n)+A000213(n)-A390349(n)`
-/

namespace A390348.P7065998584641112863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A000213 n - A390349 n)

end

end A390348.P7065998584641112863

namespace A390348

/-- `A000045(n)+A000213(n)-A390349(n)` -/
def P7065998584641112863.Spec : Prop :=
  ∀ n, P7065998584641112863.a n = A390348 n

end A390348

/-! ## A390348.P4961470597438105015

`A390349(n)-(1-A102283(n²))`
-/

namespace A390348.P4961470597438105015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390349 n - (1 - A102283 (n ^ 2))

end

end A390348.P4961470597438105015

namespace A390348

/-- `A390349(n)-(1-A102283(n²))` -/
def P4961470597438105015.Spec : Prop :=
  ∀ n, P4961470597438105015.a n = A390348 n

end A390348

/-!
# A390349: Upper (1/2)-midsequence of Fibonacci numbers (A000045) and tribonacci numbers (A000213); see Comments.

The programs for A390349, the canonical program `A390349.P3835764946227895549` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390349 has offset 0).

The definition of A390349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390349.P3835764946227895549

`ogf((1-x-2x^2+x^4+2x^5)/(1-2x-x^2+4x^4+2x^5-x^6-2x^7-x^8))`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390349

/-- `ogf((1-x-2x^2+x^4+2x^5)/(1-2x-x^2+4x^4+2x^5-x^6-2x^7-x^8))` -/
def P3835764946227895549.Spec : Prop :=
  ∀ n, P3835764946227895549.a n = A390349 n

theorem P3835764946227895549.correct : P3835764946227895549.Spec := by
  intro n
  simp only [A390349]

end A390349

/-! ## A390349.P13503297479383831927

`A192804(n)+A004695(n)`
-/

namespace A390349.P13503297479383831927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n + A004695 n

end

end A390349.P13503297479383831927

namespace A390349

/-- `A192804(n)+A004695(n)` -/
def P13503297479383831927.Spec : Prop :=
  ∀ n, P13503297479383831927.a n = A390349 n

end A390349

/-! ## A390349.P14884997601986318912

`A390348(n)+A079978(n)`
-/

namespace A390349.P14884997601986318912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390348 n + A079978 n

end

end A390349.P14884997601986318912

namespace A390349

/-- `A390348(n)+A079978(n)` -/
def P14884997601986318912.Spec : Prop :=
  ∀ n, P14884997601986318912.a n = A390349 n

end A390349

/-! ## A390349.P4298657403859228201

`A192804(n)+floor(A000045(n)/2)`
-/

namespace A390349.P4298657403859228201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192804 n + ⌊(A000045 n : ℚ) / 2⌋

end

end A390349.P4298657403859228201

namespace A390349

/-- `A192804(n)+floor(A000045(n)/2)` -/
def P4298657403859228201.Spec : Prop :=
  ∀ n, P4298657403859228201.a n = A390349 n

end A390349

/-! ## A390349.P2854458847163558284

`A390348(n)+∑[A102283(n+1)]`
-/

namespace A390349.P2854458847163558284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102283 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390348 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390349.P2854458847163558284

namespace A390349

/-- `A390348(n)+∑[A102283(n+1)]` -/
def P2854458847163558284.Spec : Prop :=
  ∀ n, P2854458847163558284.a n = A390349 n

end A390349

/-! ## A390349.P12699738912102638232

`A000045(n)+A000213(n)-A390348(n)`
-/

namespace A390349.P12699738912102638232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A000213 n - A390348 n)

end

end A390349.P12699738912102638232

namespace A390349

/-- `A000045(n)+A000213(n)-A390348(n)` -/
def P12699738912102638232.Spec : Prop :=
  ∀ n, P12699738912102638232.a n = A390349 n

end A390349

/-! ## A390349.P3741239526197808559

`A390348(n)+A057078(n²)`
-/

namespace A390349.P3741239526197808559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390348 n + A057078 (n ^ 2)

end

end A390349.P3741239526197808559

namespace A390349

/-- `A390348(n)+A057078(n²)` -/
def P3741239526197808559.Spec : Prop :=
  ∀ n, P3741239526197808559.a n = A390349 n

end A390349

/-! ## A390349.P15807337236704006413

`A390348(n)+1-A102283(n²)`
-/

namespace A390349.P15807337236704006413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390348 n + (1 - A102283 (n ^ 2))

end

end A390349.P15807337236704006413

namespace A390349

/-- `A390348(n)+1-A102283(n²)` -/
def P15807337236704006413.Spec : Prop :=
  ∀ n, P15807337236704006413.a n = A390349 n

end A390349

/-!
# A390350: Lower (1/2)-midsequence of F(n) and F(n+4), where F = A000045 (Fibonacci numbers); see Comments.

The programs for A390350, the canonical program `A390350.P9626135015938352345` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390350 has offset 0).

The definition of A390350 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390350.P10221930356648957973

`ogf((1+2x-x^3-x^4)/(1-x-x^2-x^3+x^4+x^5))`
-/

namespace A390350.P10221930356648957973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 0, -1, -1] [1, -1, -1, -1, 1, 1] n

end

end A390350.P10221930356648957973

namespace A390350

/-- `ogf((1+2x-x^3-x^4)/(1-x-x^2-x^3+x^4+x^5))` -/
def P10221930356648957973.Spec : Prop :=
  ∀ n, P10221930356648957973.a n = A390350 n

/-- Found by the tactic `generating_function`. -/
theorem P10221930356648957973.correct : P10221930356648957973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390350, Nat.add_sub_cancel, A390350.P10221930356648957973.a, A390350.P9626135015938352345.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A390350

/-! ## A390350.P9626135015938352345

`a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=7, a(4)=12`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390350

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` -/
def P9626135015938352345.Spec : Prop :=
  ∀ n, P9626135015938352345.a n = A390350 n

theorem P9626135015938352345.correct : P9626135015938352345.Spec := by
  intro n
  simp only [A390350]

end A390350

/-! ## A390350.P17785288984234431962

`a(n-1)+a(n-2)+(n%3)%2` with `a(0)=1, a(1)=3`
-/

namespace A390350.P17785288984234431962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (a (n - 2) + n % 3 % 2)

end

end A390350.P17785288984234431962

namespace A390350

/-- `a(n-1)+a(n-2)+(n%3)%2` -/
def P17785288984234431962.Spec : Prop :=
  ∀ n, (P17785288984234431962.a n : ℤ) = A390350 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17785288984234431962.correct : P17785288984234431962.Spec := by
  sequence_tactic Tactics.keepers_merged [A390350] [A390350.P17785288984234431962.a, A390350.P9626135015938352345.a] []

end A390350

/-! ## A390350.P11574193904000190743

`3*A000045(n)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A390350.P11574193904000190743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  3 * A000045 n + a (n - 3)

end

end A390350.P11574193904000190743

namespace A390350

/-- `3*A000045(n)+a(n-3)` -/
def P11574193904000190743.Spec : Prop :=
  ∀ n, P11574193904000190743.a n = A390350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11574193904000190743.correct : P11574193904000190743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390350] [A390350.P11574193904000190743.a, A390350.P9626135015938352345.a] [A000045, A000045.P11838749114346432762.a]

end A390350

/-! ## A390350.P2627603180648969013

`A390351(n)-A204418(n)`
-/

namespace A390350.P2627603180648969013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390351 n - A204418 n

end

end A390350.P2627603180648969013

namespace A390350

/-- `A390351(n)-A204418(n)` -/
def P2627603180648969013.Spec : Prop :=
  ∀ n, P2627603180648969013.a n = A390350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2627603180648969013.correct : P2627603180648969013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390350] [A390350.P2627603180648969013.a, A390350.P9626135015938352345.a] [A204418, A204418.P2456593360317761488.a, A390351, A390351.P12434344916922279500.a]

end A390350

/-! ## A390350.P9793842332753671591

`A173714(n+1)+A000045(n)`
-/

namespace A390350.P9793842332753671591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (n + 1) + A000045 n

end

end A390350.P9793842332753671591

namespace A390350

/-- `A173714(n+1)+A000045(n)` -/
def P9793842332753671591.Spec : Prop :=
  ∀ n, P9793842332753671591.a n = A390350 n

end A390350

/-! ## A390350.P11790728919645717160

`A355325(n)+A201864(n+1)`
-/

namespace A390350.P11790728919645717160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355325 n + A201864 (n + 1)

end

end A390350.P11790728919645717160

namespace A390350

/-- `A355325(n)+A201864(n+1)` -/
def P11790728919645717160.Spec : Prop :=
  ∀ n, P11790728919645717160.a n = A390350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11790728919645717160.correct : P11790728919645717160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390350] [A390350.P11790728919645717160.a, A390350.P9626135015938352345.a] [A201864, A201864.P1306433764721354140.a, A355325, A355325.P2759077780131125865.a]

end A390350

/-! ## A390350.P7245053959012646309

`A004695(n+2)+A000045(n+2)`
-/

namespace A390350.P7245053959012646309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004695 (n + 2) + A000045 (n + 2)

end

end A390350.P7245053959012646309

namespace A390350

/-- `A004695(n+2)+A000045(n+2)` -/
def P7245053959012646309.Spec : Prop :=
  ∀ n, P7245053959012646309.a n = A390350 n

end A390350

/-! ## A390350.P10955756223728389934

`A147997(n+2)+A000071(n+2)`
-/

namespace A390350.P10955756223728389934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147997 (n + 2) + A000071 (n + 2)

end

end A390350.P10955756223728389934

namespace A390350

/-- `A147997(n+2)+A000071(n+2)` -/
def P10955756223728389934.Spec : Prop :=
  ∀ n, P10955756223728389934.a n = A390350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10955756223728389934.correct : P10955756223728389934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390350] [A390350.P10955756223728389934.a, A390350.P9626135015938352345.a] [A000071, A000071.P17543778731970887199.a, A147997, A147997.P4020817507240813686.a, A000045, A000045.P11838749114346432762.a]

end A390350

/-! ## A390350.P17977141608752570155

`A293633(n+2)+A293631(n+2)`
-/

namespace A390350.P17977141608752570155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293633 (n + 2) + A293631 (n + 2)

end

end A390350.P17977141608752570155

namespace A390350

/-- `A293633(n+2)+A293631(n+2)` -/
def P17977141608752570155.Spec : Prop :=
  ∀ n, P17977141608752570155.a n = A390350 n

end A390350

/-! ## A390350.P547673168744418944

`A173714(n+1)+A173714(n)-A004695(n+1)`
-/

namespace A390350.P547673168744418944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173714 (n + 1) + (A173714 n - A004695 (n + 1))

end

end A390350.P547673168744418944

namespace A390350

/-- `A173714(n+1)+A173714(n)-A004695(n+1)` -/
def P547673168744418944.Spec : Prop :=
  ∀ n, P547673168744418944.a n = A390350 n

end A390350

/-! ## A390350.P3620764946279424167

`floor(∑[a(n-1)+a(n-2)]/2)` with `a(0)=3, a(1)=3, a(2)=3`
-/

namespace A390350.P3620764946279424167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 3, 3] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A390350.P3620764946279424167

namespace A390350

/-- `floor(∑[a(n-1)+a(n-2)]/2)` -/
def P3620764946279424167.Spec : Prop :=
  ∀ n, P3620764946279424167.a n = A390350 n

end A390350

/-! ## A390350.P12211717672746613316

`A164397(n+1)-(A178982(n)+A027976(n))`
-/

namespace A390350.P12211717672746613316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164397 (n + 1) - (A178982 n + A027976 n)

end

end A390350.P12211717672746613316

namespace A390350

/-- `A164397(n+1)-(A178982(n)+A027976(n))` -/
def P12211717672746613316.Spec : Prop :=
  ∀ n, P12211717672746613316.a n = A390350 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12211717672746613316.correct : P12211717672746613316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390350] [A390350.P12211717672746613316.a, A390350.P9626135015938352345.a] [A027976, A027976.P12652982171173166105.a, A164397, A164397.P637848244258735623.a, A178982, A178982.P12530028120440161423.a]

end A390350

/-!
# A390351: Upper (1/2)-midsequence of F(n) and F(n+4), where F = A000045 (Fibonacci numbers); see Comments.

The programs for A390351, the canonical program `A390351.P12434344916922279500` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390351 has offset 0).

The definition of A390351 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390351.P13829887221461761773

`ogf((2+x-2x^3-2x^4)/(1-x-x^2-x^3+x^4+x^5))`
-/

namespace A390351.P13829887221461761773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 0, -2, -2] [1, -1, -1, -1, 1, 1] n

end

end A390351.P13829887221461761773

namespace A390351

/-- `ogf((2+x-2x^3-2x^4)/(1-x-x^2-x^3+x^4+x^5))` -/
def P13829887221461761773.Spec : Prop :=
  ∀ n, P13829887221461761773.a n = A390351 n

/-- Found by the tactic `generating_function`. -/
theorem P13829887221461761773.correct : P13829887221461761773.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A390351, Nat.add_sub_cancel, A390351.P13829887221461761773.a, A390351.P12434344916922279500.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A390351

/-! ## A390351.P12434344916922279500

`a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` with `a(0)=2, a(1)=3, a(2)=5, a(3)=8, a(4)=12`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390351

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)-a(n-5)` -/
def P12434344916922279500.Spec : Prop :=
  ∀ n, P12434344916922279500.a n = A390351 n

theorem P12434344916922279500.correct : P12434344916922279500.Spec := by
  intro n
  simp only [A390351]

end A390351

/-! ## A390351.P4844841219238880194

`a(n-1)+a(n-2)-(n%3)%2` with `a(0)=2, a(1)=3`
-/

namespace A390351.P4844841219238880194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) + (a (n - 2) - ((n % 3 % 2 : ℕ) : ℤ))

end

end A390351.P4844841219238880194

namespace A390351

/-- `a(n-1)+a(n-2)-(n%3)%2` -/
def P4844841219238880194.Spec : Prop :=
  ∀ n, P4844841219238880194.a n = A390351 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4844841219238880194.correct : P4844841219238880194.Spec := by
  sequence_tactic Tactics.keepers_merged [A390351] [A390351.P4844841219238880194.a, A390351.P12434344916922279500.a] []

end A390351

/-! ## A390351.P7846482722168881074

`a(n-1)-((a(n-2)-n)%3-a(n-2))` with `a(0)=2, a(1)=3`
-/

namespace A390351.P7846482722168881074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  a (n - 1) - (Int.tmod (a (n - 2) - (n : ℤ)) 3 - a (n - 2))

end

end A390351.P7846482722168881074

namespace A390351

/-- `a(n-1)-((a(n-2)-n)%3-a(n-2))` -/
def P7846482722168881074.Spec : Prop :=
  ∀ n, P7846482722168881074.a n = A390351 n

end A390351

/-! ## A390351.P804349375344051109

`A257075(n)+A036605(n)`
-/

namespace A390351.P804349375344051109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257075 n + A036605 n

end

end A390351.P804349375344051109

namespace A390351

/-- `A257075(n)+A036605(n)` -/
def P804349375344051109.Spec : Prop :=
  ∀ n, P804349375344051109.a n = A390351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P804349375344051109.correct : P804349375344051109.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390351] [A390351.P804349375344051109.a, A390351.P12434344916922279500.a] [A036605, A036605.P3462420480559024181.a, A257075, A257075.P4184405803018994330.a]

end A390351

/-! ## A390351.P16876494021250840235

`A355325(n)+A094686(n)`
-/

namespace A390351.P16876494021250840235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355325 n + A094686 n

end

end A390351.P16876494021250840235

namespace A390351

/-- `A355325(n)+A094686(n)` -/
def P16876494021250840235.Spec : Prop :=
  ∀ n, P16876494021250840235.a n = A390351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16876494021250840235.correct : P16876494021250840235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390351] [A390351.P16876494021250840235.a, A390351.P12434344916922279500.a] [A094686, A094686.P17669754225829605447.a, A355325, A355325.P2759077780131125865.a]

end A390351

/-! ## A390351.P17064926199207425841

`A390350(n)+A204418(n)`
-/

namespace A390351.P17064926199207425841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390350 n + A204418 n

end

end A390351.P17064926199207425841

namespace A390351

/-- `A390350(n)+A204418(n)` -/
def P17064926199207425841.Spec : Prop :=
  ∀ n, P17064926199207425841.a n = A390351 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17064926199207425841.correct : P17064926199207425841.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A390351] [A390351.P17064926199207425841.a, A390351.P12434344916922279500.a] [A204418, A204418.P2456593360317761488.a, A390350, A390350.P9626135015938352345.a]

end A390351

/-! ## A390351.P14670512274999475895

`A173173(n+2)+A000045(n+2)`
-/

namespace A390351.P14670512274999475895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173173 (n + 2) + A000045 (n + 2)

end

end A390351.P14670512274999475895

namespace A390351

/-- `A173173(n+2)+A000045(n+2)` -/
def P14670512274999475895.Spec : Prop :=
  ∀ n, P14670512274999475895.a n = A390351 n

end A390351

/-! ## A390351.P5506269375431680813

`A000204(n+2)+A000045(n)-A173714(n+1)`
-/

namespace A390351.P5506269375431680813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 2) + (A000045 n - A173714 (n + 1))

end

end A390351.P5506269375431680813

namespace A390351

/-- `A000204(n+2)+A000045(n)-A173714(n+1)` -/
def P5506269375431680813.Spec : Prop :=
  ∀ n, P5506269375431680813.a n = A390351 n

end A390351

/-! ## A390351.P3659173615717015308

`floor(∑[a(n-1)+a(n-2)]/2)` with `a(0)=4, a(1)=3, a(2)=3`
-/

namespace A390351.P3659173615717015308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 3, 3] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / 2⌋

end

end A390351.P3659173615717015308

namespace A390351

/-- `floor(∑[a(n-1)+a(n-2)]/2)` -/
def P3659173615717015308.Spec : Prop :=
  ∀ n, P3659173615717015308.a n = A390351 n

end A390351

/-!
# A390356: a(n) = A000045(A111035(n)).

The programs for A390356, there is no canonical definition to state claims against.
-/

/-! ## A390356.P4875374269246618076

`A000045(A111035(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A390356.P4875374269246618076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A111035 (n + 1)).toNat

end

end A390356.P4875374269246618076

/-!
# A390358: a(n) = Sum_{k=0..n} binomial(3*n+2*k,n-k).

The programs for A390358, the canonical program `A390358.P14900199620071634057` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390358 has offset 0).

The definition of A390358 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+2*#, n-#)]` (program `A390358.P14900199620071634057`, by `A390358.P14900199620071634057.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390358.P14900199620071634057

`∑{#}[n, C(3*n+2*#, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390358

/-- `∑{#}[n, C(3*n+2*#, n-#)]` -/
def P14900199620071634057.Spec : Prop :=
  ∀ n, (P14900199620071634057.a n : ℤ) = A390358 n

theorem P14900199620071634057.correct : P14900199620071634057.Spec := by
  intro n
  simp only [A390358]

end A390358

/-!
# A390359: a(n) = Sum_{k=0..n} binomial(3*n+3*k,n-k).

The programs for A390359, the canonical program `A390359.P10704337477565561661` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390359 has offset 0).

The definition of A390359 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(3*n+3*#, n-#)]` (program `A390359.P10704337477565561661`, by `A390359.P10704337477565561661.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390359.P10704337477565561661

`∑{#}[n, C(3*n+3*#, n-#)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390359

/-- `∑{#}[n, C(3*n+3*#, n-#)]` -/
def P10704337477565561661.Spec : Prop :=
  ∀ n, (P10704337477565561661.a n : ℤ) = A390359 n

theorem P10704337477565561661.correct : P10704337477565561661.Spec := by
  intro n
  simp only [A390359]

end A390359

/-!
# A390361: Numbers k such that the first sums of 1-prepended prime indices of k are all distinct. Positions of strict rows in A390308.

The programs for A390361, the canonical program `A390361.P11253792903099633654` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390361 has offset 1).

The definition of A390361 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390361.P6722105513040438520

`eq[1, gcd(n, A369669(n))]`
-/

namespace A390361.P6722105513040438520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A369669 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A390361.P6722105513040438520

namespace A390361

/-- `eq[1, gcd(n, A369669(n))]` -/
def P6722105513040438520.Spec : Prop :=
  ∀ n, (P6722105513040438520.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P11253792903099633654

`eq[1, A050361(2*(n+1))]+1`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A390361

/-- `eq[1, A050361(2*(n+1))]+1` -/
def P11253792903099633654.Spec : Prop :=
  ∀ n, (P11253792903099633654.a n : ℤ) = A390361 (n + 1)

theorem P11253792903099633654.correct : P11253792903099633654.Spec := by
  intro n
  simp only [A390361, Nat.add_sub_cancel]

end A390361

/-! ## A390361.P16626700429133664533

`eq[1, A317941(2*(n+1))]+1`
-/

namespace A390361.P16626700429133664533
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317941 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390361.P16626700429133664533

namespace A390361

/-- `eq[1, A317941(2*(n+1))]+1` -/
def P16626700429133664533.Spec : Prop :=
  ∀ n, (P16626700429133664533.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P11440244642117865620

`eq[1, A318667(2*(n+1))]+1`
-/

namespace A390361.P11440244642117865620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318667 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390361.P11440244642117865620

namespace A390361

/-- `eq[1, A318667(2*(n+1))]+1` -/
def P11440244642117865620.Spec : Prop :=
  ∀ n, (P11440244642117865620.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P12969414910079481177

`lt[∑{e}[2*n, n^#], (2*n)²]`
-/

namespace A390361.P12969414910079481177
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), n ^ Nat.factorization (f2 n) p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A390361.P12969414910079481177

namespace A390361

/-- `lt[∑{e}[2*n, n^#], (2*n)²]` -/
def P12969414910079481177.Spec : Prop :=
  ∀ n, (P12969414910079481177.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P6527611208558307918

`lt[A376645(n+1), 3]+1`
-/

namespace A390361.P6527611208558307918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376645 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A390361.P6527611208558307918

namespace A390361

/-- `lt[A376645(n+1), 3]+1` -/
def P6527611208558307918.Spec : Prop :=
  ∀ n, (P6527611208558307918.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P5247812570649528984

`eq[A040200(n), A294333(n)]`
-/

namespace A390361.P5247812570649528984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040200 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294333 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A390361.P5247812570649528984

namespace A390361

/-- `eq[A040200(n), A294333(n)]` -/
def P5247812570649528984.Spec : Prop :=
  ∀ n, (P5247812570649528984.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P3545107371658641497

`A004709(A383009(n+1))/2`
-/

namespace A390361.P3545107371658641497
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004709 (A383009 (n + 1)).toNat : ℚ) / 2

end

end A390361.P3545107371658641497

namespace A390361

/-- `A004709(A383009(n+1))/2` -/
def P3545107371658641497.Spec : Prop :=
  ∀ n, P3545107371658641497.a n = (A390361 (n + 1) : ℚ)

end A390361

/-! ## A390361.P7227813916608438459

`record[A007948(2*(n+1))/2]`
-/

namespace A390361.P7227813916608438459
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007948 (2 * (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390361.P7227813916608438459

namespace A390361

/-- `record[A007948(2*(n+1))/2]` -/
def P7227813916608438459.Spec : Prop :=
  ∀ n, P7227813916608438459.a n = (A390361 (n + 1) : ℚ)

end A390361

/-! ## A390361.P3013130679212229573

`record[A050985(2*(n+1))]/2`
-/

namespace A390361.P3013130679212229573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050985 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2

end

end A390361.P3013130679212229573

namespace A390361

/-- `record[A050985(2*(n+1))]/2` -/
def P3013130679212229573.Spec : Prop :=
  ∀ n, P3013130679212229573.a n = (A390361 (n + 1) : ℚ)

end A390361

/-! ## A390361.P16582470226143980251

`record[A066990(2*(n+1))]/2`
-/

namespace A390361.P16582470226143980251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066990 (2 * (n + 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 2

end

end A390361.P16582470226143980251

namespace A390361

/-- `record[A066990(2*(n+1))]/2` -/
def P16582470226143980251.Spec : Prop :=
  ∀ n, P16582470226143980251.a n = (A390361 (n + 1) : ℚ)

end A390361

/-! ## A390361.P11993243689412802911

`record[A360539(2*(n+1))/2]`
-/

namespace A390361.P11993243689412802911
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A360539 (2 * (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390361.P11993243689412802911

namespace A390361

/-- `record[A360539(2*(n+1))/2]` -/
def P11993243689412802911.Spec : Prop :=
  ∀ n, P11993243689412802911.a n = (A390361 (n + 1) : ℚ)

end A390361

/-! ## A390361.P12055227825754122103

`record[A367699(2*(n+1))/2]`
-/

namespace A390361.P12055227825754122103
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A367699 (2 * (n + 1)) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A390361.P12055227825754122103

namespace A390361

/-- `record[A367699(2*(n+1))/2]` -/
def P12055227825754122103.Spec : Prop :=
  ∀ n, P12055227825754122103.a n = (A390361 (n + 1) : ℚ)

end A390361

/-! ## A390361.P15583135376461571534

`eq[0, A056626(2*(n+1))]+1`
-/

namespace A390361.P15583135376461571534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056626 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390361.P15583135376461571534

namespace A390361

/-- `eq[0, A056626(2*(n+1))]+1` -/
def P15583135376461571534.Spec : Prop :=
  ∀ n, (P15583135376461571534.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P1875815720323197480

`eq[1, A061704(2*(n+1))]+1`
-/

namespace A390361.P1875815720323197480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061704 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390361.P1875815720323197480

namespace A390361

/-- `eq[1, A061704(2*(n+1))]+1` -/
def P1875815720323197480.Spec : Prop :=
  ∀ n, (P1875815720323197480.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P4074900056598994729

`eq[1, A366906(2*(n+1))]+1`
-/

namespace A390361.P4074900056598994729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366906 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390361.P4074900056598994729

namespace A390361

/-- `eq[1, A366906(2*(n+1))]+1` -/
def P4074900056598994729.Spec : Prop :=
  ∀ n, (P4074900056598994729.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P6071857952073902518

`eq[1, A385418(2*(n+1))]+1`
-/

namespace A390361.P6071857952073902518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385418 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A390361.P6071857952073902518

namespace A390361

/-- `eq[1, A385418(2*(n+1))]+1` -/
def P6071857952073902518.Spec : Prop :=
  ∀ n, (P6071857952073902518.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P6825830485639615054

`lt[n, A371242(2*(n+1))]+1`
-/

namespace A390361.P6825830485639615054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371242 (2 * (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A390361.P6825830485639615054

namespace A390361

/-- `lt[n, A371242(2*(n+1))]+1` -/
def P6825830485639615054.Spec : Prop :=
  ∀ n, (P6825830485639615054.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P4768288906844653077

`eq[A066827(n+1), A294333(n)]`
-/

namespace A390361.P4768288906844653077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066827 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294333 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A390361.P4768288906844653077

namespace A390361

/-- `eq[A066827(n+1), A294333(n)]` -/
def P4768288906844653077.Spec : Prop :=
  ∀ n, (P4768288906844653077.a n : ℤ) = A390361 (n + 1)

end A390361

/-! ## A390361.P12312307298764496813

`comp[A387180(n+1)-1]+1`
-/

namespace A390361.P12312307298764496813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387180 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390361.P12312307298764496813

namespace A390361

/-- `comp[A387180(n+1)-1]+1` -/
def P12312307298764496813.Spec : Prop :=
  ∀ n, (P12312307298764496813.a n : ℤ) = A390361 (n + 1)

end A390361

/-!
# A390363: Sum of the two greatest prime indices of n, or 0 if n is 1 or a prime number.

The programs for A390363, there is no canonical definition to state claims against.
-/

/-! ## A390363.P6592057917218156539

`A061395(A390449(1+n))`
-/

namespace A390363.P6592057917218156539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A390449 (1 + n)).toNat

end

end A390363.P6592057917218156539

/-! ## A390363.P14362518266624223957

`2*A056239(n+1)-A390430(n+1)-A334201(A390449(n+1))`
-/

namespace A390363.P14362518266624223957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A056239 (n + 1) - A390430 (n + 1) - A334201 (A390449 (n + 1)).toNat

end

end A390363.P14362518266624223957

/-! ## A390363.P3690363286029131525

`A364192(A390449(n+1))`
-/

namespace A390363.P3690363286029131525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364192 (A390449 (n + 1)).toNat

end

end A390363.P3690363286029131525

/-! ## A390363.P299112558729141097

`A394093(A390449(n+1)*A390449(n+1))`
-/

namespace A390363.P299112558729141097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394093 (A390449 (n + 1) * A390449 (n + 1)).toNat

end

end A390363.P299112558729141097

/-! ## A390363.P8243514525256478084

`A390430(A051190(n+1))`
-/

namespace A390363.P8243514525256478084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390430 (A051190 (n + 1)).toNat

end

end A390363.P8243514525256478084

/-!
# A390364: Numbers whose prime indices are the first sums minus 1 of some multiset beginning with 1. Sorted list of all Heinz numbers of rows of A390308. Union of A390309.

The programs for A390364, there is no canonical definition to state claims against.
-/

/-! ## A390364.P3072712754963494426

`comp[A390365(1+n)-1]+1`
-/

namespace A390364.P3072712754963494426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390365 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390364.P3072712754963494426

/-! ## A390364.P15297400304644820489

`∪[∑[2+n+(n+1)²], A325389(n+1)]`
-/

namespace A390364.P15297400304644820489
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n + (n + 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325389 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A390364.P15297400304644820489

/-!
# A390365: Numbers whose prime indices are not the first sums minus 1 of any multiset beginning with 1. Sorted list of all Heinz numbers of non-rows of A390308. Sorted complement of A390309.

The programs for A390365, there is no canonical definition to state claims against.
-/

/-! ## A390365.P15132059356506026759

`comp[A390364(n+1)-1]+1`
-/

namespace A390365.P15132059356506026759
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390364 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390365.P15132059356506026759

/-! ## A390365.P14164300482984539296

`comp[A390309(n+1)-1]+1`
-/

namespace A390365.P14164300482984539296
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390309 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390365.P14164300482984539296

/-! ## A390365.P7532941016771041509

`comp[∪[A114167(n+1), A325389(n+1)]-1]+1`
-/

namespace A390365.P7532941016771041509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114167 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325389 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n : ℤ) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A390365.P7532941016771041509

/-!
# A390369: Triangle read by rows: T(n,0) = T(n,n) = 0 and T(n,k) = T(n, k-1) + T(n-1, k-1) + T(n-2, k-1) + 1 for 0 < k < n.

The programs for A390369, there is no canonical definition to state claims against.
-/

/-! ## A390369.P4281029708533405324

`A339187(A263791(n+1))`
-/

namespace A390369.P4281029708533405324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339187 (A263791 (n + 1)).toNat

end

end A390369.P4281029708533405324

/-! ## A390369.P2780671240302542325

`A093125(A209575(n+1))`
-/

namespace A390369.P2780671240302542325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093125 (A209575 (n + 1)).toNat

end

end A390369.P2780671240302542325

/-! ## A390369.P16786387951470899718

`A337178(A209571(n+1))`
-/

namespace A390369.P16786387951470899718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337178 (A209571 (n + 1)).toNat

end

end A390369.P16786387951470899718

/-! ## A390369.P4035705919404430481

`A317243(A247306(n+1))`
-/

namespace A390369.P4035705919404430481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317243 (A247306 (n + 1)).toNat

end

end A390369.P4035705919404430481

/-!
# A390371: a(n) is the largest bi-unitary divisor of n that is an exponentially odd number (A268335).

The programs for A390371, the canonical program `A390371.P12993135629336140696` is in `Seq.B003.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390371 has offset 1).

The definition of A390371 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390371.P5732604636491335001

`A350390(A368886(1+n))`
-/

namespace A390371.P5732604636491335001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350390 (A368886 (1 + n)).toNat

end

end A390371.P5732604636491335001

namespace A390371

/-- `A350390(A368886(1+n))` -/
def P5732604636491335001.Spec : Prop :=
  ∀ n, P5732604636491335001.a n = A390371 (n + 1)

end A390371

/-! ## A390371.P8159689610181849758

`A055231(1+n)*A368170(n+1)`
-/

namespace A390371.P8159689610181849758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (1 + n) * A368170 (n + 1)

end

end A390371.P8159689610181849758

namespace A390371

/-- `A055231(1+n)*A368170(n+1)` -/
def P8159689610181849758.Spec : Prop :=
  ∀ n, P8159689610181849758.a n = A390371 (n + 1)

end A390371

/-! ## A390371.P14525108199153300583

`A197863(n+1)/A368171(n+1)`
-/

namespace A390371.P14525108199153300583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A197863 (n + 1) : ℚ) / (A368171 (n + 1) : ℚ)

end

end A390371.P14525108199153300583

namespace A390371

/-- `A197863(n+1)/A368171(n+1)` -/
def P14525108199153300583.Spec : Prop :=
  ∀ n, P14525108199153300583.a n = (A390371 (n + 1) : ℚ)

end A390371

/-! ## A390371.P7721316870156814658

`A350390(n+1)/A329376(n+1)`
-/

namespace A390371.P7721316870156814658
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A350390 (n + 1) : ℚ) / (A329376 (n + 1) : ℚ)

end

end A390371.P7721316870156814658

namespace A390371

/-- `A350390(n+1)/A329376(n+1)` -/
def P7721316870156814658.Spec : Prop :=
  ∀ n, P7721316870156814658.a n = (A390371 (n + 1) : ℚ)

end A390371

/-! ## A390371.P13406942636383363533

`A366765(n+1)/A336643(n+1)`
-/

namespace A390371.P13406942636383363533
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A366765 (n + 1) : ℚ) / (A336643 (n + 1) : ℚ)

end

end A390371.P13406942636383363533

namespace A390371

/-- `A366765(n+1)/A336643(n+1)` -/
def P13406942636383363533.Spec : Prop :=
  ∀ n, P13406942636383363533.a n = (A390371 (n + 1) : ℚ)

end A390371

/-! ## A390371.P10572941625791350547

`gcd(A011262(n+1), A368886(n+1))`
-/

namespace A390371.P10572941625791350547
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A011262 (n + 1)) (A368886 (n + 1))

end

end A390371.P10572941625791350547

namespace A390371

/-- `gcd(A011262(n+1), A368886(n+1))` -/
def P10572941625791350547.Spec : Prop :=
  ∀ n, (P10572941625791350547.a n : ℤ) = A390371 (n + 1)

end A390371

/-! ## A390371.P16337353786542109592

`lcm(A055231(n+1), A368170(n+1))`
-/

namespace A390371.P16337353786542109592
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A055231 (n + 1)) (A368170 (n + 1))

end

end A390371.P16337353786542109592

namespace A390371

/-- `lcm(A055231(n+1), A368170(n+1))` -/
def P16337353786542109592.Spec : Prop :=
  ∀ n, (P16337353786542109592.a n : ℤ) = A390371 (n + 1)

end A390371

/-! ## A390371.P12993135629336140696

`A356191((n+1)/A336643(n+1)²)`

The canonical program, it is in `Seq.B003.C006`.
-/

namespace A390371

/-- `A356191((n+1)/A336643(n+1)²)` -/
def P12993135629336140696.Spec : Prop :=
  ∀ n, P12993135629336140696.a n = A390371 (n + 1)

theorem P12993135629336140696.correct : P12993135629336140696.Spec := by
  intro n
  simp only [A390371, Nat.add_sub_cancel]

end A390371

/-! ## A390371.P14639310285914846293

`A055231(n+1)*A057521(A350390(n+1))`
-/

namespace A390371.P14639310285914846293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055231 (n + 1) * A057521 (A350390 (n + 1)).toNat

end

end A390371.P14639310285914846293

namespace A390371

/-- `A055231(n+1)*A057521(A350390(n+1))` -/
def P14639310285914846293.Spec : Prop :=
  ∀ n, P14639310285914846293.a n = A390371 (n + 1)

end A390371

/-!
# A390373: Expansion of e.g.f. (1/2) * (exp(1/(1 - x)^2 - 1) + 1).

The programs for A390373, there is no canonical definition to state claims against.
-/

/-! ## A390373.P10879942143360392149

`ceil(A136658(n)/2)`
-/

namespace A390373.P10879942143360392149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A136658 n : ℚ) / 2⌉

end

end A390373.P10879942143360392149

/-! ## A390373.P12123111255406654314

`A136658(A028310(n))/2`
-/

namespace A390373.P12123111255406654314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 (A028310 n).toNat : ℚ) / 2

end

end A390373.P12123111255406654314

/-! ## A390373.P18131155090729564952

`A136658(n)/A040000(n)`
-/

namespace A390373.P18131155090729564952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 n : ℚ) / (A040000 n : ℚ)

end

end A390373.P18131155090729564952

/-! ## A390373.P6987788522235006967

`A136658(n)/A036453(n+1)`
-/

namespace A390373.P6987788522235006967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A390373.P6987788522235006967

/-! ## A390373.P15141244336909849193

`A136658(A000007(n)+n)/2`
-/

namespace A390373.P15141244336909849193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 (A000007 n + (n : ℤ)).toNat : ℚ) / 2

end

end A390373.P15141244336909849193

/-! ## A390373.P2523724359930837724

`A136658(n)/A001227(A070174(n+1))`
-/

namespace A390373.P2523724359930837724
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 n : ℚ) / (A001227 (A070174 (n + 1)).toNat : ℚ)

end

end A390373.P2523724359930837724

/-! ## A390373.P3734623011630283261

`A136658(n)/A036450(A000523(n+3))`
-/

namespace A390373.P3734623011630283261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 n : ℚ) / (A036450 (A000523 (n + 3)).toNat : ℚ)

end

end A390373.P3734623011630283261

/-! ## A390373.P8337159887726379547

`A136658(n)/A036450(A057526(3*(n+1)))`
-/

namespace A390373.P8337159887726379547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136658 n : ℚ) / (A036450 (A057526 (3 * (n + 1))).toNat : ℚ)

end

end A390373.P8337159887726379547

/-!
# A390374: Expansion of e.g.f. (1/3) * (exp(1/(1 - x)^3 - 1) + 2).

The programs for A390374, there is no canonical definition to state claims against.
-/

/-! ## A390374.P13338404541595305632

`ceil(A202826(n)/3)`
-/

namespace A390374.P13338404541595305632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A202826 n : ℚ) / 3⌉

end

end A390374.P13338404541595305632

/-! ## A390374.P6152717866733538260

`A202826(n)/A006530(A064476(n+1))`
-/

namespace A390374.P6152717866733538260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202826 n : ℚ) / (A006530 (A064476 (n + 1)).toNat : ℚ)

end

end A390374.P6152717866733538260

/-! ## A390374.P3981748249367540864

`A202826(n)/A020639(A192989(n))`
-/

namespace A390374.P3981748249367540864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A202826 n : ℚ) / (A020639 (A192989 n).toNat : ℚ)

end

end A390374.P3981748249367540864

/-!
# A390377: Triangle read by rows: number of heapable permutations of length n that contain the number 2 at position k (positions starting from 0).

The programs for A390377, there is no canonical definition to state claims against.
-/

/-! ## A390377.P16015683299484096774

`A059365(n)+row(A327928(A106305(n+2)))`
-/

namespace A390377.P16015683299484096774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059365 n + (SequenceMachineLib.triRow (A327928 (A106305 (n + 2)).toNat).toNat : ℤ)

end

end A390377.P16015683299484096774

/-! ## A390377.P6771215653081399952

`A396981(n)%A011791(n)`
-/

namespace A390377.P6771215653081399952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A396981 n) (A011791 n)

end

end A390377.P6771215653081399952

/-! ## A390377.P3669761463584990248

`A396981(n)-A000035(2^n)`
-/

namespace A390377.P3669761463584990248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396981 n - A000035 (2 ^ n)

end

end A390377.P3669761463584990248

/-! ## A390377.P158184981078120971

`char[A105970(n+1)]*A396981(n)`
-/

namespace A390377.P158184981078120971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105970 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A396981 n

end

end A390377.P158184981078120971

/-! ## A390377.P10977132880047326314

`A396981(n)-A088911(A000051(n))`
-/

namespace A390377.P10977132880047326314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396981 n - A088911 (A000051 n).toNat

end

end A390377.P10977132880047326314

/-!
# A390379: Powers k^m, 2 <= m <= 3, with k neither squarefree nor squareful.

The programs for A390379, the canonical program `A390379.P7564342032490603690` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390379 has offset 1).

The definition of A390379 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A390379.P7564342032490603690

`∪[A389947(n+1), A392564(n+1)]`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A390379

/-- `∪[A389947(n+1), A392564(n+1)]` -/
def P7564342032490603690.Spec : Prop :=
  ∀ n, (P7564342032490603690.a n : ℤ) = A390379 (n + 1)

theorem P7564342032490603690.correct : P7564342032490603690.Spec := by
  intro n
  simp only [A390379, Nat.add_sub_cancel]

end A390379

/-! ## A390379.P11846202713485237314

`∪[(lt[0, A389905(n+1)]+1)², A392564(n+1)]`
-/

namespace A390379.P11846202713485237314
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389905 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n + 1) ^ 2

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392564 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f4 j = (x : ℤ)) n

end

end A390379.P11846202713485237314

namespace A390379

/-- `∪[(lt[0, A389905(n+1)]+1)², A392564(n+1)]` -/
def P11846202713485237314.Spec : Prop :=
  ∀ n, (P11846202713485237314.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P1471244120308539927

`∩[A001597(n+1), A391115(n+1)]`
-/

namespace A390379.P1471244120308539927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P1471244120308539927

namespace A390379

/-- `∩[A001597(n+1), A391115(n+1)]` -/
def P1471244120308539927.Spec : Prop :=
  ∀ n, (P1471244120308539927.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P992812363993285222

`∩[A002760(n+1), A391115(n+1)]`
-/

namespace A390379.P992812363993285222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002760 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P992812363993285222

namespace A390379

/-- `∩[A002760(n+1), A391115(n+1)]` -/
def P992812363993285222.Spec : Prop :=
  ∀ n, (P992812363993285222.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P12052681998873000027

`∩[A093771(n+1), A391115(n+1)]`
-/

namespace A390379.P12052681998873000027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093771 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P12052681998873000027

namespace A390379

/-- `∩[A093771(n+1), A391115(n+1)]` -/
def P12052681998873000027.Spec : Prop :=
  ∀ n, (P12052681998873000027.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P7966108378606029178

`∩[A131605(n+1), A391115(n+1)]`
-/

namespace A390379.P7966108378606029178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131605 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P7966108378606029178

namespace A390379

/-- `∩[A131605(n+1), A391115(n+1)]` -/
def P7966108378606029178.Spec : Prop :=
  ∀ n, (P7966108378606029178.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P7586185804579496924

`∩[A259183(n+1), A391115(n+1)]`
-/

namespace A390379.P7586185804579496924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259183 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P7586185804579496924

namespace A390379

/-- `∩[A259183(n+1), A391115(n+1)]` -/
def P7586185804579496924.Spec : Prop :=
  ∀ n, (P7586185804579496924.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P646819067144420620

`∩[A366854(n+1), A391115(n+1)]`
-/

namespace A390379.P646819067144420620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366854 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P646819067144420620

namespace A390379

/-- `∩[A366854(n+1), A391115(n+1)]` -/
def P646819067144420620.Spec : Prop :=
  ∀ n, (P646819067144420620.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P7110625001682433170

`∩[A377702(n+1), A391115(n+1)]`
-/

namespace A390379.P7110625001682433170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P7110625001682433170

namespace A390379

/-- `∩[A377702(n+1), A391115(n+1)]` -/
def P7110625001682433170.Spec : Prop :=
  ∀ n, (P7110625001682433170.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P8634097439851570044

`∩[A390823(n+1), A391115(n+1)]`
-/

namespace A390379.P8634097439851570044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390823 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P8634097439851570044

namespace A390379

/-- `∩[A390823(n+1), A391115(n+1)]` -/
def P8634097439851570044.Spec : Prop :=
  ∀ n, (P8634097439851570044.a n : ℤ) = A390379 (n + 1)

end A390379

/-! ## A390379.P18085770759614905112

`∩[A391115(n+1), A391416(n+1)]`
-/

namespace A390379.P18085770759614905112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391416 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390379.P18085770759614905112

namespace A390379

/-- `∩[A391115(n+1), A391416(n+1)]` -/
def P18085770759614905112.Spec : Prop :=
  ∀ n, (P18085770759614905112.a n : ℤ) = A390379 (n + 1)

end A390379

/-!
# A390380: Integers k which cannot be written in the form x^2 + y^2 - z^2, where x, y, z are integers and x^2, y^2, z^2 <= k.

The programs for A390380, there is no canonical definition to state claims against.
-/

/-! ## A390380.P9187930693022348243

`comp[A393168(n+1)]`
-/

namespace A390380.P9187930693022348243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393168 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A390380.P9187930693022348243

/-! ## A390380.P9627571580213937342

`∑[∑{e}[2+n-A272717(3*n+2)*(n+2), #]]`
-/

namespace A390380.P9627571580213937342
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + ((n : ℤ) - A272717 (3 * n + 2) * (n + 2 : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390380.P9627571580213937342

/-!
# A390381: Powers k^m, m > 3, with k neither squarefree nor squareful.

The programs for A390381, there is no canonical definition to state claims against.
-/

/-! ## A390381.P7423733023917953322

`∩[A076468(n+1), A388549(n+1)]`
-/

namespace A390381.P7423733023917953322
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P7423733023917953322

/-! ## A390381.P13234679077879721334

`∩[A372841(n+1), A388549(n+1)]`
-/

namespace A390381.P13234679077879721334
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372841 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P13234679077879721334

/-! ## A390381.P15359312641581012283

`∩[A036967(n+1), A388549(n+1)]`
-/

namespace A390381.P15359312641581012283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388549 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P15359312641581012283

/-! ## A390381.P8607053328474117633

`∩[A036967(n+1), A392098(n+1)]`
-/

namespace A390381.P8607053328474117633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P8607053328474117633

/-! ## A390381.P60105900813266829

`∩[A076468(n+1), A392098(n+1)]`
-/

namespace A390381.P60105900813266829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P60105900813266829

/-! ## A390381.P602296668678163459

`∩[A372841(n+1), A392098(n+1)]`
-/

namespace A390381.P602296668678163459
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372841 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392098 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P602296668678163459

/-! ## A390381.P9425158653251218326

`∩[A036967(n+1), A386762(n+1)]`
-/

namespace A390381.P9425158653251218326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386762 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A390381.P9425158653251218326

/-!
# A390382: Feedback vertex set (decycling) number of the n-hypercube graph.

The programs for A390382, there is no canonical definition to state claims against.
-/

/-! ## A390382.P15062634376646094247

`ogf((x^2+x^3+2x^5)/(1-2x))`
-/

namespace A390382.P15062634376646094247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 1, 0, 2] [1, -2] n

end

end A390382.P15062634376646094247

/-! ## A390382.P8010749981080780568

`floor(A289458(n+1)/9)`
-/

namespace A390382.P8010749981080780568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A289458 (n + 1) : ℚ) / 9⌋

end

end A390382.P8010749981080780568

/-! ## A390382.P18163138778404097780

`floor(floor(sqrt(A054146(n)))/ϕ)`
-/

namespace A390382.P18163138778404097780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.sqrt (A054146 n) : ℝ) / Real.goldenRatio⌋

end

end A390382.P18163138778404097780

/-! ## A390382.P4883084047948649576

`floor(record[A112591(n+1)]/9)`
-/

namespace A390382.P4883084047948649576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112591 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / 9⌋

end

end A390382.P4883084047948649576

/-! ## A390382.P483822373375800232

`floor(A138857(2*(n+1))/5)`
-/

namespace A390382.P483822373375800232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A138857 (2 * (n + 1)) : ℚ) / 5⌋

end

end A390382.P483822373375800232

/-!
# A390383: a(n) = Sum_{k=0..n} binomial(n+3*k+3,k).

The programs for A390383, the canonical program `A390383.P1208515938915117574` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390383 has offset 0).

The definition of A390383 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+3*#+3, #)]` (program `A390383.P1208515938915117574`, by `A390383.P1208515938915117574.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390383.P1208515938915117574

`∑{#}[n, C(n+3*#+3, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390383

/-- `∑{#}[n, C(n+3*#+3, #)]` -/
def P1208515938915117574.Spec : Prop :=
  ∀ n, (P1208515938915117574.a n : ℤ) = A390383 n

theorem P1208515938915117574.correct : P1208515938915117574.Spec := by
  intro n
  simp only [A390383]

end A390383

/-!
# A390384: a(n) = Sum_{k=0..n} binomial(n+4*k,k).

The programs for A390384, the canonical program `A390384.P15374600498765620441` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390384 has offset 0).

The definition of A390384 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+4*#, #)]` (program `A390384.P15374600498765620441`, by `A390384.P15374600498765620441.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390384.P15374600498765620441

`∑{#}[n, C(n+4*#, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390384

/-- `∑{#}[n, C(n+4*#, #)]` -/
def P15374600498765620441.Spec : Prop :=
  ∀ n, (P15374600498765620441.a n : ℤ) = A390384 n

theorem P15374600498765620441.correct : P15374600498765620441.Spec := by
  intro n
  simp only [A390384]

end A390384

/-!
# A390385: a(n) = Sum_{k=0..n} binomial(n+5*k,k).

The programs for A390385, the canonical program `A390385.P9183188115102711345` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390385 has offset 0).

The definition of A390385 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+5*#, #)]` (program `A390385.P9183188115102711345`, by `A390385.P9183188115102711345.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390385.P9183188115102711345

`∑{#}[n, C(n+5*#, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390385

/-- `∑{#}[n, C(n+5*#, #)]` -/
def P9183188115102711345.Spec : Prop :=
  ∀ n, (P9183188115102711345.a n : ℤ) = A390385 n

theorem P9183188115102711345.correct : P9183188115102711345.Spec := by
  intro n
  simp only [A390385]

end A390385

/-!
# A390386: a(n) = Sum_{k=0..n} binomial(n+6*k,k).

The programs for A390386, the canonical program `A390386.P10120084640886208500` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390386 has offset 0).

The definition of A390386 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+6*#, #)]` (program `A390386.P10120084640886208500`, by `A390386.P10120084640886208500.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390386.P10120084640886208500

`∑{#}[n, C(n+6*#, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390386

/-- `∑{#}[n, C(n+6*#, #)]` -/
def P10120084640886208500.Spec : Prop :=
  ∀ n, (P10120084640886208500.a n : ℤ) = A390386 n

theorem P10120084640886208500.correct : P10120084640886208500.Spec := by
  intro n
  simp only [A390386]

end A390386

/-!
# A390387: a(n) = Sum_{k=0..n} binomial(n+7*k,k).

The programs for A390387, the canonical program `A390387.P17729943438389883885` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390387 has offset 0).

The definition of A390387 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+7*#, #)]` (program `A390387.P17729943438389883885`, by `A390387.P17729943438389883885.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390387.P17729943438389883885

`∑{#}[n, C(n+7*#, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390387

/-- `∑{#}[n, C(n+7*#, #)]` -/
def P17729943438389883885.Spec : Prop :=
  ∀ n, (P17729943438389883885.a n : ℤ) = A390387 n

theorem P17729943438389883885.correct : P17729943438389883885.Spec := by
  intro n
  simp only [A390387]

end A390387

/-!
# A390388: a(n) = Sum_{k=0..n} binomial(n+4*k+4,k).

The programs for A390388, the canonical program `A390388.P9115160359165313919` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390388 has offset 0).

The definition of A390388 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+4*#+4, #)]` (program `A390388.P9115160359165313919`, by `A390388.P9115160359165313919.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390388.P9115160359165313919

`∑{#}[n, C(n+4*#+4, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390388

/-- `∑{#}[n, C(n+4*#+4, #)]` -/
def P9115160359165313919.Spec : Prop :=
  ∀ n, (P9115160359165313919.a n : ℤ) = A390388 n

theorem P9115160359165313919.correct : P9115160359165313919.Spec := by
  intro n
  simp only [A390388]

end A390388

/-!
# A390389: a(n) = Sum_{k=0..n} binomial(n+5*k+5,k).

The programs for A390389, the canonical program `A390389.P3119692133266166746` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390389 has offset 0).

The definition of A390389 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+5*#+5, #)]` (program `A390389.P3119692133266166746`, by `A390389.P3119692133266166746.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390389.P3119692133266166746

`∑{#}[n, C(n+5*#+5, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390389

/-- `∑{#}[n, C(n+5*#+5, #)]` -/
def P3119692133266166746.Spec : Prop :=
  ∀ n, (P3119692133266166746.a n : ℤ) = A390389 n

theorem P3119692133266166746.correct : P3119692133266166746.Spec := by
  intro n
  simp only [A390389]

end A390389

/-!
# A390390: a(n) = Sum_{k=0..n} binomial(n+6*k+6,k).

The programs for A390390, the canonical program `A390390.P4634968028002549844` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390390 has offset 0).

The definition of A390390 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+6*#+6, #)]` (program `A390390.P4634968028002549844`, by `A390390.P4634968028002549844.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390390.P4634968028002549844

`∑{#}[n, C(n+6*#+6, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390390

/-- `∑{#}[n, C(n+6*#+6, #)]` -/
def P4634968028002549844.Spec : Prop :=
  ∀ n, (P4634968028002549844.a n : ℤ) = A390390 n

theorem P4634968028002549844.correct : P4634968028002549844.Spec := by
  intro n
  simp only [A390390]

end A390390

/-!
# A390391: a(n) = Sum_{k=0..n} binomial(n+7*k+7,k).

The programs for A390391, the canonical program `A390391.P1561689114494836527` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390391 has offset 0).

The definition of A390391 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, C(n+7*#+7, #)]` (program `A390391.P1561689114494836527`, by `A390391.P1561689114494836527.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A390391.P1561689114494836527

`∑{#}[n, C(n+7*#+7, #)]`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390391

/-- `∑{#}[n, C(n+7*#+7, #)]` -/
def P1561689114494836527.Spec : Prop :=
  ∀ n, (P1561689114494836527.a n : ℤ) = A390391 n

theorem P1561689114494836527.correct : P1561689114494836527.Spec := by
  intro n
  simp only [A390391]

end A390391

/-!
# A390392: Smallest k for which the number of divisors d of k such that d == -d^(k/d) (mod k) is equal to n, or -1 if no such k exists.

The programs for A390392, there is no canonical definition to state claims against.
-/

/-! ## A390392.P5539596462128753390

`A325986(∑[A003514(n)])`
-/

namespace A390392.P5539596462128753390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003514 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325986 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A390392.P5539596462128753390

/-!
# A390393: a(n) is the maximum size of a subset A of {1,...,n} such that Sum_{k in S} 1/k != 1 for all subsets S of A.

The programs for A390393, there is no canonical definition to state claims against.
-/

/-! ## A390393.P17039089579052374205

`A278163(A008619(n*A005704(n)))`
-/

namespace A390393.P17039089579052374205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278163 (A008619 ((n : ℤ) * A005704 n).toNat).toNat

end

end A390393.P17039089579052374205

/-!
# A390394: a(n) is the maximum size of a subset A of {1,...,n} such that there are no solutions to 1/a = 1/b_1 + ... + 1/b_k with distinct a, b_1, ..., b_k in A.

The programs for A390394, there is no canonical definition to state claims against.
-/

/-! ## A390394.P15389992536243572658

`∑[A109466(A213936(n+1)*A399440(n+1))]`
-/

namespace A390394.P15389992536243572658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109466 (A213936 (n + 1) * A399440 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390394.P15389992536243572658

/-!
# A390395: a(n) is the maximum size of a subset S of {1,...,n} such that there are no solutions to 1/a = 1/b + 1/c for distinct a,b,c in S.

The programs for A390395, there is no canonical definition to state claims against.
-/

/-! ## A390395.P18415239629446716241

`∑[A168185(∑[A001359(3*(n+1))])]`
-/

namespace A390395.P18415239629446716241
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (3 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168185 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390395.P18415239629446716241

/-! ## A390395.P1929426919714555634

`∑[A168185(∑[A111166(3*(n+1))])]`
-/

namespace A390395.P1929426919714555634
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111166 (3 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168185 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390395.P1929426919714555634

/-! ## A390395.P8516942769602286572

`∑[A008683(A028839(3*(n+1))^val(n+1, 6))]`
-/

namespace A390395.P8516942769602286572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (A028839 (3 * (n + 1)) ^ SequenceMachineLib.valuation (n + 1) 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390395.P8516942769602286572

/-! ## A390395.P7041625926393518897

`∑[A383298(A013929(3*n+5)^val(n+1, 6))]`
-/

namespace A390395.P7041625926393518897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383298 (A013929 (3 * n + 5) ^ SequenceMachineLib.valuation (n + 1) 6).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390395.P7041625926393518897

/-! ## A390395.P13936788184030902971

`∑[A010894(A051584(n+1)*A083920(n))]`
-/

namespace A390395.P13936788184030902971
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010894 ((A051584 (n + 1) * A083920 n).toNat + 21)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A390395.P13936788184030902971

/-!
# A390397: Numbers whose sum of prime divisors equals the sum of square divisors.

The programs for A390397, there is no canonical definition to state claims against.
-/

/-! ## A390397.P10065762577968501833

`A200523(A083705(n))*A276086(n)`
-/

namespace A390397.P10065762577968501833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200523 (A083705 n).toNat * A276086 n

end

end A390397.P10065762577968501833

/-!
# A390398: a(2) = 4; for n >= 3, a(n) = a(n-1)*(a(n-1) - 1)/2 + 2.

The programs for A390398, the canonical program `A390398.P6805147429816145836` is in `Seq.B000.C052`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A390398 has offset 2).

The definition of A390398 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A390398.P6805147429816145836

`a(n-1)*(a(n-1)-1)/2+2` with `a(0)=4`

The canonical program, it is in `Seq.B000.C052`.
-/

namespace A390398

/-- `a(n-1)*(a(n-1)-1)/2+2` -/
def P6805147429816145836.Spec : Prop :=
  ∀ n, P6805147429816145836.a n = (A390398 (n + 2) : ℚ)

end A390398

/-! ## A390398.P14333916084165960622

`C(a(n-1), 2)+2` with `a(0)=4`
-/

namespace A390398.P14333916084165960622
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Nat.choose (a (n - 1)) 2 + 2

end

end A390398.P14333916084165960622

namespace A390398

/-- `C(a(n-1), 2)+2` -/
def P14333916084165960622.Spec : Prop :=
  ∀ n, (P14333916084165960622.a n : ℤ) = A390398 (n + 2)

end A390398

/-!
# A390399: Number of increasing interval-labeled restricted ternary trees on the label set {0,1,...,n}.

The programs for A390399, there is no canonical definition to state claims against.
-/

/-! ## A390399.P12104038453094343556

`A229302(A213228(n)+A032766(n))`
-/

namespace A390399.P12104038453094343556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229302 (A213228 n + A032766 n).toNat

end

end A390399.P12104038453094343556

/-! ## A390399.P5113098708454591440

`A394961(n)+A110266(A000255(n))`
-/

namespace A390399.P5113098708454591440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394961 n + A110266 (A000255 n).toNat

end

end A390399.P5113098708454591440

