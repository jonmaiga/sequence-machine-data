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
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C048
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
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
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
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A110201: a(n) = sum of squares of numbers < 2^n having exactly [n/2]+1 ones in their binary expansion.

The programs for A110201, there is no canonical definition to state claims against.
-/

/-! ## A110201.P16953309534472439511

`A110200(A080827(n+1))`
-/

namespace A110201.P16953309534472439511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110200 (A080827 (n + 1)).toNat

end

end A110201.P16953309534472439511

/-!
# A110202: a(n) = sum of squares of numbers < 2^n having exactly 2 ones in their binary representation.

The programs for A110202, the canonical program `A110202.P7181357299948662888` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110202 has offset 1).

The definition of A110202 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110202.P7181357299948662888

`ogf((9x-38x^2+32x^3)/(1-12x+53x^2-106x^3+96x^4-32x^5))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110202

/-- `ogf((9x-38x^2+32x^3)/(1-12x+53x^2-106x^3+96x^4-32x^5))` -/
def P7181357299948662888.Spec : Prop :=
  ∀ n, P7181357299948662888.a n = A110202 (n + 1)

theorem P7181357299948662888.correct : P7181357299948662888.Spec := by
  intro n
  simp only [A110202, Nat.add_sub_cancel]

end A110202

/-! ## A110202.P4831344840448761947

`A110200(A133263(n))-A000007(n)`
-/

namespace A110202.P4831344840448761947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110200 (A133263 n).toNat - A000007 n

end

end A110202.P4831344840448761947

namespace A110202

/-- `A110200(A133263(n))-A000007(n)` -/
def P4831344840448761947.Spec : Prop :=
  ∀ n, P4831344840448761947.a n = A110202 (n + 1)

end A110202

/-! ## A110202.P10328778862016328552

`A057427(n)*A110200(A133263(n))`
-/

namespace A110202.P10328778862016328552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A110200 (A133263 n).toNat

end

end A110202.P10328778862016328552

namespace A110202

/-- `A057427(n)*A110200(A133263(n))` -/
def P10328778862016328552.Spec : Prop :=
  ∀ n, P10328778862016328552.a n = A110202 (n + 1)

end A110202

/-! ## A110202.P17913246192703984322

`A110200(A133263(n))+n-A028310(n)`
-/

namespace A110202.P17913246192703984322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110200 (A133263 n).toNat + ((n : ℤ) - A028310 n)

end

end A110202.P17913246192703984322

namespace A110202

/-- `A110200(A133263(n))+n-A028310(n)` -/
def P17913246192703984322.Spec : Prop :=
  ∀ n, P17913246192703984322.a n = A110202 (n + 1)

end A110202

/-! ## A110202.P15404732149706560208

`char[A003557(n+1)]*A110200(A133263(n))`
-/

namespace A110202.P15404732149706560208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A110200 (A133263 n).toNat

end

end A110202.P15404732149706560208

namespace A110202

/-- `char[A003557(n+1)]*A110200(A133263(n))` -/
def P15404732149706560208.Spec : Prop :=
  ∀ n, P15404732149706560208.a n = A110202 (n + 1)

end A110202

/-!
# A110204: a(n) = sum of squares of numbers < 2^n having exactly 4 ones in their binary representation.

The programs for A110204, there is no canonical definition to state claims against.
-/

/-! ## A110204.P17363182718180158112

`A263273(C(n, 3)*A091172(n+1))`
-/

namespace A110204.P17363182718180158112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263273 ((Nat.choose n 3 : ℤ) * A091172 (n + 1)).toNat

end

end A110204.P17363182718180158112

/-!
# A110205: Triangle, read by rows, where T(n,k) equals the sum of cubes of numbers < 2^n having exactly k ones in their binary expansion.

The programs for A110205, there is no canonical definition to state claims against.
-/

/-! ## A110205.P14282437949157412417

`A111871(A382159(n))+A062728(n)`
-/

namespace A110205.P14282437949157412417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111871 (A382159 n).toNat + A062728 n

end

end A110205.P14282437949157412417

/-!
# A110206: Row sums of triangle A110205, where A110205(n,k) equals the sum of cubes of numbers < 2^n having exactly k ones in their binary expansion.

The programs for A110206, the canonical program `A110206.P1468582166700696924` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110206 has offset 1).

The definition of A110206 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110206.P10383091547482444132

`C(2^(n+1), 2)²`
-/

namespace A110206.P10383091547482444132
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) 2 ^ 2

end

end A110206.P10383091547482444132

namespace A110206

/-- `C(2^(n+1), 2)²` -/
def P10383091547482444132.Spec : Prop :=
  ∀ n, (P10383091547482444132.a n : ℤ) = A110206 (n + 1)

end A110206

/-! ## A110206.P16737098831490963544

`ogf((1+8x)/(1-28x+224x^2-512x^3))`
-/

namespace A110206.P16737098831490963544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8] [1, -28, 224, -512] n

end

end A110206.P16737098831490963544

namespace A110206

/-- `ogf((1+8x)/(1-28x+224x^2-512x^3))` -/
def P16737098831490963544.Spec : Prop :=
  ∀ n, P16737098831490963544.a n = A110206 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P16737098831490963544.correct : P16737098831490963544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110206, Nat.add_sub_cancel, A110206.P16737098831490963544.a, A110206.P1468582166700696924.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A110206

/-! ## A110206.P1468582166700696924

`4^n*(2^(n+1)-1)²`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110206

/-- `4^n*(2^(n+1)-1)²` -/
def P1468582166700696924.Spec : Prop :=
  ∀ n, P1468582166700696924.a n = A110206 (n + 1)

theorem P1468582166700696924.correct : P1468582166700696924.Spec := by
  intro n
  simp only [A110206, Nat.add_sub_cancel]

end A110206

/-! ## A110206.P6416879177470343918

`∑{#}[n, 2^(n+#)]²`
-/

namespace A110206.P6416879177470343918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), 2 ^ (n + k)) ^ 2

end

end A110206.P6416879177470343918

namespace A110206

/-- `∑{#}[n, 2^(n+#)]²` -/
def P6416879177470343918.Spec : Prop :=
  ∀ n, (P6416879177470343918.a n : ℤ) = A110206 (n + 1)

end A110206

/-! ## A110206.P14382313105280065894

`C(2^(n+1), 2)^2`
-/

namespace A110206.P14382313105280065894
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ (n + 1)) 2 ^ 2

end

end A110206.P14382313105280065894

namespace A110206

/-- `C(2^(n+1), 2)^2` -/
def P14382313105280065894.Spec : Prop :=
  ∀ n, (P14382313105280065894.a n : ℤ) = A110206 (n + 1)

end A110206

/-! ## A110206.P6009854495089435074

`lcm(2^n, ∑[2^n])²`
-/

namespace A110206.P6009854495089435074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (2 ^ n) (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A110206.P6009854495089435074

namespace A110206

/-- `lcm(2^n, ∑[2^n])²` -/
def P6009854495089435074.Spec : Prop :=
  ∀ n, (P6009854495089435074.a n : ℤ) = A110206 (n + 1)

end A110206

/-! ## A110206.P5360759150850530922

`∑[abs(Δ[C(2^n, 2)²])]`
-/

namespace A110206.P5360759150850530922
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ n) 2 ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f2 (n + 1) : ℤ) - (f2 n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110206.P5360759150850530922

namespace A110206

/-- `∑[abs(Δ[C(2^n, 2)²])]` -/
def P5360759150850530922.Spec : Prop :=
  ∀ n, P5360759150850530922.a n = A110206 (n + 1)

end A110206

/-! ## A110206.P1586507412583197706

`row(2*4^n)²*4^n`
-/

namespace A110206.P1586507412583197706
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (2 * 4 ^ n) ^ 2 * 4 ^ n

end

end A110206.P1586507412583197706

namespace A110206

/-- `row(2*4^n)²*4^n` -/
def P1586507412583197706.Spec : Prop :=
  ∀ n, (P1586507412583197706.a n : ℤ) = A110206 (n + 1)

end A110206

/-! ## A110206.P12260056733695798335

`xor(2*4^n-1, 2^n-1)²`
-/

namespace A110206.P12260056733695798335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 * 4 ^ n : ℤ) - 1) ((2 ^ n : ℤ) - 1) ^ 2

end

end A110206.P12260056733695798335

namespace A110206

/-- `xor(2*4^n-1, 2^n-1)²` -/
def P12260056733695798335.Spec : Prop :=
  ∀ n, P12260056733695798335.a n = A110206 (n + 1)

end A110206

/-! ## A110206.P890031238029358020

`(∑{#}[2*n, 2^#]-(2^n-1))²`
-/

namespace A110206.P890031238029358020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ k ∈ Finset.range (f1 n + 1), 2 ^ k : ℕ) : ℤ) - ((2 ^ n : ℤ) - 1)) ^ 2

end

end A110206.P890031238029358020

namespace A110206

/-- `(∑{#}[2*n, 2^#]-(2^n-1))²` -/
def P890031238029358020.Spec : Prop :=
  ∀ n, P890031238029358020.a n = A110206 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P890031238029358020.correct : P890031238029358020.Spec := by
  sequence_tactic Tactics.keepers_merged [A110206] [A110206.P890031238029358020.f1, A110206.P890031238029358020.a, A110206.P1468582166700696924.a] []

end A110206

/-!
# A110207: a(n) = sum of cubes of numbers < 2^n having exactly floor(n/2) + 1 ones in their binary expansion.

The programs for A110207, there is no canonical definition to state claims against.
-/

/-! ## A110207.P9413774673201530610

`A110205(or(1, ∑[or(1, n)]))`
-/

namespace A110207.P9413774673201530610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110205 (Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A110207.P9413774673201530610

/-! ## A110207.P3093746571836210389

`record[A110205(A057028(n+1))]`
-/

namespace A110207.P3093746571836210389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110205 (A057028 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110207.P3093746571836210389

/-!
# A110208: 1 + sum of first n semiprimes.

The programs for A110208, the canonical program `A110208.P6301334840578802992` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110208 has offset 0).

The definition of A110208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110208.P4732088941667494713

`∑[A176540(1+n)]`
-/

namespace A110208.P4732088941667494713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110208.P4732088941667494713

namespace A110208

/-- `∑[A176540(1+n)]` -/
def P4732088941667494713.Spec : Prop :=
  ∀ n, P4732088941667494713.a n = A110208 n

end A110208

/-! ## A110208.P6301334840578802992

`A001358(n)+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A110208

/-- `A001358(n)+a(n-1)` -/
def P6301334840578802992.Spec : Prop :=
  ∀ n, P6301334840578802992.a n = A110208 n

theorem P6301334840578802992.correct : P6301334840578802992.Spec := by
  intro n
  simp only [A110208]

end A110208

/-! ## A110208.P5273895111286623941

`A062198(n+1)-A186621(n+1)`
-/

namespace A110208.P5273895111286623941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062198 (n + 1) - A186621 (n + 1)

end

end A110208.P5273895111286623941

namespace A110208

/-- `A062198(n+1)-A186621(n+1)` -/
def P5273895111286623941.Spec : Prop :=
  ∀ n, P5273895111286623941.a n = A110208 n

end A110208

/-! ## A110208.P8346620752484996623

`∑[A001358(n+1)]-A186621(n+1)`
-/

namespace A110208.P8346620752484996623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A186621 (n + 1)

end

end A110208.P8346620752484996623

namespace A110208

/-- `∑[A001358(n+1)]-A186621(n+1)` -/
def P8346620752484996623.Spec : Prop :=
  ∀ n, P8346620752484996623.a n = A110208 n

end A110208

/-! ## A110208.P190536888011803626

`A062198(n+1)+1-A001358(n+1)`
-/

namespace A110208.P190536888011803626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062198 (n + 1) + (1 - A001358 (n + 1))

end

end A110208.P190536888011803626

namespace A110208

/-- `A062198(n+1)+1-A001358(n+1)` -/
def P190536888011803626.Spec : Prop :=
  ∀ n, P190536888011803626.a n = A110208 n

end A110208

/-! ## A110208.P13496698948745814622

`A062198(n+1)-eq[2, A001222(n+1)]`
-/

namespace A110208.P13496698948745814622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062198 (n + 1) - (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ)

end

end A110208.P13496698948745814622

namespace A110208

/-- `A062198(n+1)-eq[2, A001222(n+1)]` -/
def P13496698948745814622.Spec : Prop :=
  ∀ n, P13496698948745814622.a n = A110208 n

end A110208

/-! ## A110208.P5316641433534484250

`∑[A165712(a(n-1))]` with `a(0)=1, a(1)=4`
-/

namespace A110208.P5316641433534484250
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n f1 =>
  A165712 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110208.P5316641433534484250

namespace A110208

/-- `∑[A165712(a(n-1))]` -/
def P5316641433534484250.Spec : Prop :=
  ∀ n, P5316641433534484250.a n = A110208 n

end A110208

/-! ## A110208.P5227049808258470229

`∑[eq[1, C(2, A284289(n))]]`
-/

namespace A110208.P5227049808258470229
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A284289 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110208.P5227049808258470229

namespace A110208

/-- `∑[eq[1, C(2, A284289(n))]]` -/
def P5227049808258470229.Spec : Prop :=
  ∀ n, (P5227049808258470229.a n : ℤ) = A110208 n

end A110208

/-! ## A110208.P5876700099480254782

`1+∑[record[A179312(n+1)]]`
-/

namespace A110208.P5876700099480254782
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179312 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110208.P5876700099480254782

namespace A110208

/-- `1+∑[record[A179312(n+1)]]` -/
def P5876700099480254782.Spec : Prop :=
  ∀ n, P5876700099480254782.a n = A110208 n

end A110208

/-! ## A110208.P16534822214469326115

`A369225(A001358(n+1))+1`
-/

namespace A110208.P16534822214469326115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369225 (A001358 (n + 1)).toNat + 1

end

end A110208.P16534822214469326115

namespace A110208

/-- `A369225(A001358(n+1))+1` -/
def P16534822214469326115.Spec : Prop :=
  ∀ n, P16534822214469326115.a n = A110208 n

end A110208

/-!
# A110209: 1 + sum of first n 3-almost primes.

The programs for A110209, the canonical program `A110209.P5239866057068206155` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110209 has offset 0).

The definition of A110209 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110209.P15484564010266933850

`a(n-1)+A014612(n)` with `a(0)=1`
-/

namespace A110209.P15484564010266933850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A014612 n

end

end A110209.P15484564010266933850

namespace A110209

/-- `a(n-1)+A014612(n)` -/
def P15484564010266933850.Spec : Prop :=
  ∀ n, P15484564010266933850.a n = A110209 n

end A110209

/-! ## A110209.P5239866057068206155

`∑[eq[4, a(A001222(n))²]]` with `a(0)=0, a(1)=4, a(2)=0, a(3)=2`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110209

/-- `∑[eq[4, a(A001222(n))²]]` -/
def P5239866057068206155.Spec : Prop :=
  ∀ n, (P5239866057068206155.a n : ℤ) = A110209 n

theorem P5239866057068206155.correct : P5239866057068206155.Spec := by
  intro n
  simp only [A110209]

end A110209

/-! ## A110209.P3861488766737811559

`∑[eq[1, C(3, A001222(n+1))]+1]`
-/

namespace A110209.P3861488766737811559
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (A001222 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110209.P3861488766737811559

namespace A110209

/-- `∑[eq[1, C(3, A001222(n+1))]+1]` -/
def P3861488766737811559.Spec : Prop :=
  ∀ n, (P3861488766737811559.a n : ℤ) = A110209 n

end A110209

/-! ## A110209.P10223453338315515329

`∑[lt[A008348(A001222(n+1)), 2]+1]`
-/

namespace A110209.P10223453338315515329
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008348 (A001222 (n + 1)).toNat

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110209.P10223453338315515329

namespace A110209

/-- `∑[lt[A008348(A001222(n+1)), 2]+1]` -/
def P10223453338315515329.Spec : Prop :=
  ∀ n, (P10223453338315515329.a n : ℤ) = A110209 n

end A110209

/-! ## A110209.P1857048319988183523

`A086062(n+1)+1-A014612(n+1)`
-/

namespace A110209.P1857048319988183523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086062 (n + 1) + (1 - A014612 (n + 1))

end

end A110209.P1857048319988183523

namespace A110209

/-- `A086062(n+1)+1-A014612(n+1)` -/
def P1857048319988183523.Spec : Prop :=
  ∀ n, P1857048319988183523.a n = A110209 n

end A110209

/-! ## A110209.P9834143419995113332

`∑[A165712(a(n-1))]` with `a(0)=1, a(1)=8`
-/

namespace A110209.P9834143419995113332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  A165712 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110209.P9834143419995113332

namespace A110209

/-- `∑[A165712(a(n-1))]` -/
def P9834143419995113332.Spec : Prop :=
  ∀ n, P9834143419995113332.a n = A110209 n

end A110209

/-!
# A110210: a(n+3) = 6*a(n) - 5*a(n+2), a(0) = -1, a(1) = 1, a(2) = -5.

The programs for A110210, the canonical program `A110210.P6014793201564532113` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110210 has offset 0).

The definition of A110210 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110210.P6014793201564532113

`ogf((-1-4x)/(1+5x-6x^3))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110210

/-- `ogf((-1-4x)/(1+5x-6x^3))` -/
def P6014793201564532113.Spec : Prop :=
  ∀ n, P6014793201564532113.a n = A110210 n

theorem P6014793201564532113.correct : P6014793201564532113.Spec := by
  intro n
  simp only [A110210]

end A110210

/-! ## A110210.P1965852252462965419

`∑[(n-xor(1, n))*A094433(n+1)]`
-/

namespace A110210.P1965852252462965419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - (Nat.xor 1 n : ℤ)) * A094433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110210.P1965852252462965419

namespace A110210

/-- `∑[(n-xor(1, n))*A094433(n+1)]` -/
def P1965852252462965419.Spec : Prop :=
  ∀ n, P1965852252462965419.a n = A110210 n

end A110210

/-! ## A110210.P3649676558639193553

`∑[A033999(n+1)*A094433(n+1)]`
-/

namespace A110210.P3649676558639193553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (n + 1) * A094433 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110210.P3649676558639193553

namespace A110210

/-- `∑[A033999(n+1)*A094433(n+1)]` -/
def P3649676558639193553.Spec : Prop :=
  ∀ n, P3649676558639193553.a n = A110210 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3649676558639193553.correct : P3649676558639193553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110210] [A110210.P3649676558639193553.f1, A110210.P3649676558639193553.a, A110210.P6014793201564532113.a] [A033999, A033999.P17703899380244199787.a, A094433, A094433.P2116513725100723882.a]

end A110210

/-! ## A110210.P16920659217739059758

`∑[(-1)^A020639(n+1)*A094433(n+1)]`
-/

namespace A110210.P16920659217739059758
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A020639 (n + 1) : ℤ) * (A094433 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110210.P16920659217739059758

namespace A110210

/-- `∑[(-1)^A020639(n+1)*A094433(n+1)]` -/
def P16920659217739059758.Spec : Prop :=
  ∀ n, P16920659217739059758.a n = (A110210 n : ℚ)

end A110210

/-! ## A110210.P13670322547882766591

`A110211(n)+A110211(n)-A110212(n)`
-/

namespace A110210.P13670322547882766591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110211 n + (A110211 n - A110212 n)

end

end A110210.P13670322547882766591

namespace A110210

/-- `A110211(n)+A110211(n)-A110212(n)` -/
def P13670322547882766591.Spec : Prop :=
  ∀ n, P13670322547882766591.a n = A110210 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13670322547882766591.correct : P13670322547882766591.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110210, Nat.add_sub_cancel, A110210.P13670322547882766591.a, A110210.P6014793201564532113.a, A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -4] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -2] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A110210

/-! ## A110210.P14188973723823381456

`2*A110211(n)-A110212(n)`
-/

namespace A110210.P14188973723823381456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110211 n - A110212 n

end

end A110210.P14188973723823381456

namespace A110210

/-- `2*A110211(n)-A110212(n)` -/
def P14188973723823381456.Spec : Prop :=
  ∀ n, P14188973723823381456.a n = A110210 n

/-- Found by the tactic `common_recurrence`. -/
theorem P14188973723823381456.correct : P14188973723823381456.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110210, Nat.add_sub_cancel, A110210.P14188973723823381456.a, A110210.P6014793201564532113.a, A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -4] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -2] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A110210

/-! ## A110210.P5634282795430548981

`A110211(n)+A110213(n)+A110212(n)`
-/

namespace A110210.P5634282795430548981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110211 n + (A110213 n + A110212 n)

end

end A110210.P5634282795430548981

namespace A110210

/-- `A110211(n)+A110213(n)+A110212(n)` -/
def P5634282795430548981.Spec : Prop :=
  ∀ n, P5634282795430548981.a n = A110210 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5634282795430548981.correct : P5634282795430548981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110210] [A110210.P5634282795430548981.a, A110210.P6014793201564532113.a] [A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, A110213, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a, A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110210

/-!
# A110211: a(n+3) = 6*a(n) - 5*a(n+2), a(0) = -1, a(1) = 3, a(2) = -15.

The programs for A110211, the canonical program `A110211.P7634115597686556875` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110211 has offset 0).

The definition of A110211 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110211.P7634115597686556875

`ogf((-1-2x)/(1+5x-6x^3))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110211

/-- `ogf((-1-2x)/(1+5x-6x^3))` -/
def P7634115597686556875.Spec : Prop :=
  ∀ n, P7634115597686556875.a n = A110211 n

theorem P7634115597686556875.correct : P7634115597686556875.Spec := by
  intro n
  simp only [A110211]

end A110211

/-! ## A110211.P2344330517744322074

`-∑[A033999(n)*A086405(n)]`
-/

namespace A110211.P2344330517744322074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n * A086405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A110211.P2344330517744322074

namespace A110211

/-- `-∑[A033999(n)*A086405(n)]` -/
def P2344330517744322074.Spec : Prop :=
  ∀ n, P2344330517744322074.a n = A110211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2344330517744322074.correct : P2344330517744322074.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110211] [A110211.P2344330517744322074.f1, A110211.P2344330517744322074.a, A110211.P7634115597686556875.a] [A033999, A033999.P17703899380244199787.a, A086405, A086405.P4485142873803144911.a]

end A110211

/-! ## A110211.P6972906392282252907

`∑[A033999(1+n)*A086405(n)]`
-/

namespace A110211.P6972906392282252907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 (1 + n) * A086405 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110211.P6972906392282252907

namespace A110211

/-- `∑[A033999(1+n)*A086405(n)]` -/
def P6972906392282252907.Spec : Prop :=
  ∀ n, P6972906392282252907.a n = A110211 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P6972906392282252907.correct : P6972906392282252907.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A110211] [A110211.P6972906392282252907.f1, A110211.P6972906392282252907.a, A110211.P7634115597686556875.a] [A033999, A033999.P17703899380244199787.a, A086405, A086405.P4485142873803144911.a]

end A110211

/-! ## A110211.P16141550668581054083

`-∑[A080879(n)*A166552(n+1)*A033999(n)]`
-/

namespace A110211.P16141550668581054083
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080879 n * A166552 (n + 1) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A110211.P16141550668581054083

namespace A110211

/-- `-∑[A080879(n)*A166552(n+1)*A033999(n)]` -/
def P16141550668581054083.Spec : Prop :=
  ∀ n, P16141550668581054083.a n = A110211 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16141550668581054083.correct : P16141550668581054083.Spec := by
  sequence_tactic Tactics.window7_closers_references [A110211] [A110211.P16141550668581054083.f1, A110211.P16141550668581054083.a, A110211.P7634115597686556875.a] [A033999, A033999.P17703899380244199787.a, A080879, A080879.P7427097367024312752.a, A166552, A166552.P11253070480868410150.a]

end A110211

/-! ## A110211.P15614626900748289160

`-∑[(A094434(n+1)+A094433(n+1))*A033999(n)]`
-/

namespace A110211.P15614626900748289160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094434 (n + 1) + A094433 (n + 1)) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A110211.P15614626900748289160

namespace A110211

/-- `-∑[(A094434(n+1)+A094433(n+1))*A033999(n)]` -/
def P15614626900748289160.Spec : Prop :=
  ∀ n, P15614626900748289160.a n = A110211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15614626900748289160.correct : P15614626900748289160.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110211] [A110211.P15614626900748289160.f1, A110211.P15614626900748289160.a, A110211.P7634115597686556875.a] [A033999, A033999.P17703899380244199787.a, A094433, A094433.P2116513725100723882.a, A094434, A094434.P16660625150671131354.a]

end A110211

/-! ## A110211.P5703603826411405348

`A110213(n)+2*A110212(n)`
-/

namespace A110211.P5703603826411405348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110213 n + 2 * A110212 n

end

end A110211.P5703603826411405348

namespace A110211

/-- `A110213(n)+2*A110212(n)` -/
def P5703603826411405348.Spec : Prop :=
  ∀ n, P5703603826411405348.a n = A110211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5703603826411405348.correct : P5703603826411405348.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110211] [A110211.P5703603826411405348.a, A110211.P7634115597686556875.a] [A110212, A110212.P17688451095582486569.a, A110213, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a, A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110211

/-! ## A110211.P14061210854567876596

`(A110212(n)+A110210(n))/2`
-/

namespace A110211.P14061210854567876596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110212 n + A110210 n : ℚ) / 2

end

end A110211.P14061210854567876596

namespace A110211

/-- `(A110212(n)+A110210(n))/2` -/
def P14061210854567876596.Spec : Prop :=
  ∀ n, P14061210854567876596.a n = (A110211 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14061210854567876596.correct : P14061210854567876596.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110211, Nat.add_sub_cancel, A110211.P14061210854567876596.a, A110211.P7634115597686556875.a, A110210, A110210.P6014793201564532113.a, A110212, A110212.P17688451095582486569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -2] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -4] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A110211

/-! ## A110211.P11068929492318782723

`A110210(n)-(A110213(n)+A110212(n))`
-/

namespace A110211.P11068929492318782723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110210 n - (A110213 n + A110212 n)

end

end A110211.P11068929492318782723

namespace A110211

/-- `A110210(n)-(A110213(n)+A110212(n))` -/
def P11068929492318782723.Spec : Prop :=
  ∀ n, P11068929492318782723.a n = A110211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11068929492318782723.correct : P11068929492318782723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110211] [A110211.P11068929492318782723.a, A110211.P7634115597686556875.a] [A110210, A110210.P6014793201564532113.a, A110212, A110212.P17688451095582486569.a, A110213, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a, A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110211

/-! ## A110211.P3081495554643784316

`A110212(n+1)+A110213(n+1)+A110213(n)`
-/

namespace A110211.P3081495554643784316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110212 (n + 1) + (A110213 (n + 1) + A110213 n)

end

end A110211.P3081495554643784316

namespace A110211

/-- `A110212(n+1)+A110213(n+1)+A110213(n)` -/
def P3081495554643784316.Spec : Prop :=
  ∀ n, P3081495554643784316.a n = A110211 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3081495554643784316.correct : P3081495554643784316.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110211] [A110211.P3081495554643784316.a, A110211.P7634115597686556875.a] [A110212, A110212.P17688451095582486569.a, A110213, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a, A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110211

/-!
# A110212: a(n+3) = 6*a(n) - 5*a(n+2), a(0) = -1, a(1) = 5, a(2) = -25.

The programs for A110212, the canonical program `A110212.P17688451095582486569` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110212 has offset 0).

The definition of A110212 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110212.P17688451095582486569

`ogf(-1/(1+5x-6x^3))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110212

/-- `ogf(-1/(1+5x-6x^3))` -/
def P17688451095582486569.Spec : Prop :=
  ∀ n, P17688451095582486569.a n = A110212 n

theorem P17688451095582486569.correct : P17688451095582486569.Spec := by
  intro n
  simp only [A110212]

end A110212

/-! ## A110212.P7093181171410648257

`A110211(n)+A110211(n)-A110210(n)`
-/

namespace A110212.P7093181171410648257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110211 n + (A110211 n - A110210 n)

end

end A110212.P7093181171410648257

namespace A110212

/-- `A110211(n)+A110211(n)-A110210(n)` -/
def P7093181171410648257.Spec : Prop :=
  ∀ n, P7093181171410648257.a n = A110212 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7093181171410648257.correct : P7093181171410648257.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110212, Nat.add_sub_cancel, A110212.P7093181171410648257.a, A110212.P17688451095582486569.a, A110210, A110210.P6014793201564532113.a, A110211, A110211.P7634115597686556875.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -2] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -4] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A110212

/-! ## A110212.P6202478392621577642

`∑[ogf(-1/(1+6x+6x^2))]`
-/

namespace A110212.P6202478392621577642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1] [1, 6, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110212.P6202478392621577642

namespace A110212

/-- `∑[ogf(-1/(1+6x+6x^2))]` -/
def P6202478392621577642.Spec : Prop :=
  ∀ n, P6202478392621577642.a n = A110212 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6202478392621577642.correct : P6202478392621577642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110212, Nat.add_sub_cancel, A110212.P6202478392621577642.f1, A110212.P6202478392621577642.a, A110212.P17688451095582486569.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 6, 6] [1] [1, 6, 6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A110212

/-! ## A110212.P12830166465375512326

`2*A110211(n)-A110210(n)`
-/

namespace A110212.P12830166465375512326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A110211 n - A110210 n

end

end A110212.P12830166465375512326

namespace A110212

/-- `2*A110211(n)-A110210(n)` -/
def P12830166465375512326.Spec : Prop :=
  ∀ n, P12830166465375512326.a n = A110212 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12830166465375512326.correct : P12830166465375512326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110212, Nat.add_sub_cancel, A110212.P12830166465375512326.a, A110212.P17688451095582486569.a, A110210, A110210.P6014793201564532113.a, A110211, A110211.P7634115597686556875.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -2] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [-1, -4] [1, 5, 0, -6] [1] [1, 5, 0, -6] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A110212

/-! ## A110212.P3103099754859897878

`(A110211(n)-A110213(n))/2`
-/

namespace A110212.P3103099754859897878
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110211 n - A110213 n : ℚ) / 2

end

end A110212.P3103099754859897878

namespace A110212

/-- `(A110211(n)-A110213(n))/2` -/
def P3103099754859897878.Spec : Prop :=
  ∀ n, P3103099754859897878.a n = (A110212 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3103099754859897878.correct : P3103099754859897878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110212] [A110212.P3103099754859897878.a, A110212.P17688451095582486569.a] [A110211, A110211.P7634115597686556875.a, A110213, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a, A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110212

/-! ## A110212.P7514244607696242983

`-∑[A030192(n)*A033999(n)]`
-/

namespace A110212.P7514244607696242983
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030192 n * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A110212.P7514244607696242983

namespace A110212

/-- `-∑[A030192(n)*A033999(n)]` -/
def P7514244607696242983.Spec : Prop :=
  ∀ n, P7514244607696242983.a n = A110212 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7514244607696242983.correct : P7514244607696242983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110212] [A110212.P7514244607696242983.f1, A110212.P7514244607696242983.a, A110212.P17688451095582486569.a] [A030192, A030192.P3795032560165659216.a, A033999, A033999.P17703899380244199787.a]

end A110212

/-! ## A110212.P10755946622931661559

`∑[ratio[A087960(n)]*A030192(n)]`
-/

namespace A110212.P10755946622931661559
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087960 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ) * (A030192 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110212.P10755946622931661559

namespace A110212

/-- `∑[ratio[A087960(n)]*A030192(n)]` -/
def P10755946622931661559.Spec : Prop :=
  ∀ n, P10755946622931661559.a n = (A110212 n : ℚ)

end A110212

/-! ## A110212.P6070653158177870692

`∑[A030192(n)*A033999(n+1)]`
-/

namespace A110212.P6070653158177870692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030192 n * A033999 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110212.P6070653158177870692

namespace A110212

/-- `∑[A030192(n)*A033999(n+1)]` -/
def P6070653158177870692.Spec : Prop :=
  ∀ n, P6070653158177870692.a n = A110212 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6070653158177870692.correct : P6070653158177870692.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110212] [A110212.P6070653158177870692.f1, A110212.P6070653158177870692.a, A110212.P17688451095582486569.a] [A030192, A030192.P3795032560165659216.a, A033999, A033999.P17703899380244199787.a]

end A110212

/-! ## A110212.P636583978218964184

`∑[A030192(n)*A087960(2*n+1)]`
-/

namespace A110212.P636583978218964184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030192 n * A087960 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110212.P636583978218964184

namespace A110212

/-- `∑[A030192(n)*A087960(2*n+1)]` -/
def P636583978218964184.Spec : Prop :=
  ∀ n, P636583978218964184.a n = A110212 n

end A110212

/-!
# A110213: a(n+3) = 6*a(n) - 5*a(n+2), a(0) = 1, a(1) = -7, a(2) = 35.

The programs for A110213, the canonical program `A110213.P12758922269275891489` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110213 has offset 0).

The definition of A110213 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 148 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110213.P13012374308863931443

`∑[ogf((1-2x)/(1+6x+6x^2))]`
-/

namespace A110213.P13012374308863931443
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, 6, 6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110213.P13012374308863931443

namespace A110213

/-- `∑[ogf((1-2x)/(1+6x+6x^2))]` -/
def P13012374308863931443.Spec : Prop :=
  ∀ n, P13012374308863931443.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13012374308863931443.correct : P13012374308863931443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P13012374308863931443.f1, A110213.P13012374308863931443.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-! ## A110213.P14232158346388699494

`ogf((1-2x)/(1+5x-6x^3))`
-/

namespace A110213.P14232158346388699494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2] [1, 5, 0, -6] n

end

end A110213.P14232158346388699494

namespace A110213

/-- `ogf((1-2x)/(1+5x-6x^3))` -/
def P14232158346388699494.Spec : Prop :=
  ∀ n, P14232158346388699494.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14232158346388699494.correct : P14232158346388699494.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P14232158346388699494.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-! ## A110213.P12758922269275891489

`∑[A033999(n)*A276265(n)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110213

/-- `∑[A033999(n)*A276265(n)]` -/
def P12758922269275891489.Spec : Prop :=
  ∀ n, P12758922269275891489.a n = A110213 n

theorem P12758922269275891489.correct : P12758922269275891489.Spec := by
  intro n
  simp only [A110213]

end A110213

/-! ## A110213.P1474395854766568239

`A110211(n)-2*A110212(n)`
-/

namespace A110213.P1474395854766568239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110211 n - 2 * A110212 n

end

end A110213.P1474395854766568239

namespace A110213

/-- `A110211(n)-2*A110212(n)` -/
def P1474395854766568239.Spec : Prop :=
  ∀ n, P1474395854766568239.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1474395854766568239.correct : P1474395854766568239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P1474395854766568239.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-! ## A110213.P2014822700057923981

`A110212(n+1)-Δ[A110211(n)]`
-/

namespace A110213.P2014822700057923981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110211 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110212 (n + 1) - (f1 (n + 1) - f1 n)

end

end A110213.P2014822700057923981

namespace A110213

/-- `A110212(n+1)-Δ[A110211(n)]` -/
def P2014822700057923981.Spec : Prop :=
  ∀ n, P2014822700057923981.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2014822700057923981.correct : P2014822700057923981.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P2014822700057923981.f1, A110213.P2014822700057923981.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-! ## A110213.P14117779937067045052

`∑[A010892(3*n)*A276265(n)]`
-/

namespace A110213.P14117779937067045052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010892 (3 * n) * A276265 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110213.P14117779937067045052

namespace A110213

/-- `∑[A010892(3*n)*A276265(n)]` -/
def P14117779937067045052.Spec : Prop :=
  ∀ n, P14117779937067045052.a n = A110213 n

end A110213

/-! ## A110213.P2056228889763910381

`A110210(n)-(A110212(n)+A110211(n))`
-/

namespace A110213.P2056228889763910381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110210 n - (A110212 n + A110211 n)

end

end A110213.P2056228889763910381

namespace A110213

/-- `A110210(n)-(A110212(n)+A110211(n))` -/
def P2056228889763910381.Spec : Prop :=
  ∀ n, P2056228889763910381.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2056228889763910381.correct : P2056228889763910381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P2056228889763910381.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A110210, A110210.P6014793201564532113.a, A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-! ## A110213.P3185384528988624138

`A110211(n+1)+A110211(n)-A110210(n+1)`
-/

namespace A110213.P3185384528988624138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110211 (n + 1) + (A110211 n - A110210 (n + 1))

end

end A110213.P3185384528988624138

namespace A110213

/-- `A110211(n+1)+A110211(n)-A110210(n+1)` -/
def P3185384528988624138.Spec : Prop :=
  ∀ n, P3185384528988624138.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3185384528988624138.correct : P3185384528988624138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P3185384528988624138.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A110210, A110210.P6014793201564532113.a, A110211, A110211.P7634115597686556875.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-! ## A110213.P7855526505171401087

`A110212(n+1)+A110211(n)-A110211(n+1)`
-/

namespace A110213.P7855526505171401087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110212 (n + 1) + (A110211 n - A110211 (n + 1))

end

end A110213.P7855526505171401087

namespace A110213

/-- `A110212(n+1)+A110211(n)-A110211(n+1)` -/
def P7855526505171401087.Spec : Prop :=
  ∀ n, P7855526505171401087.a n = A110213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7855526505171401087.correct : P7855526505171401087.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110213] [A110213.P7855526505171401087.a, A110213.P12758922269275891489.f1, A110213.P12758922269275891489.a] [A033999, A033999.P17703899380244199787.a, A110211, A110211.P7634115597686556875.a, A110212, A110212.P17688451095582486569.a, A276265, A276265.P8637998376053012262.a]

end A110213

/-!
# A110216: Total number of coverings of a cubic board with the minimal number of knights.

The programs for A110216, there is no canonical definition to state claims against.
-/

/-! ## A110216.P10819905600753760966

`A110219(C(n+3, 3))`
-/

namespace A110216.P10819905600753760966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110219 (Nat.choose (n + 3) 3)

end

end A110216.P10819905600753760966

/-!
# A110222: Palindromic numbers which are not the absolute difference of a cube and a square.

The programs for A110222, there is no canonical definition to state claims against.
-/

/-! ## A110222.P3479840672070319026

`filter[A110223(n+1), A136522(#)]`
-/

namespace A110222.P3479840672070319026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A110222.P3479840672070319026

/-! ## A110222.P370959870797666884

`∩[A002113(n+1), A110223(n+1)]`
-/

namespace A110222.P370959870797666884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110222.P370959870797666884

/-! ## A110222.P11968111731651614028

`∩[A083158(n+1), A110223(n+1)]`
-/

namespace A110222.P11968111731651614028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110222.P11968111731651614028

/-! ## A110222.P7753870413472697372

`∩[A110223(n+1), A335779(n+1)]`
-/

namespace A110222.P7753870413472697372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110223 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335779 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110222.P7753870413472697372

/-!
# A110223: Numbers not the absolute difference between a cube and a square.

The programs for A110223, there is no canonical definition to state claims against.
-/

/-! ## A110223.P3947457869318415844

`∩[A022550(n+1), A088017(n+1)]`
-/

namespace A110223.P3947457869318415844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022550 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088017 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110223.P3947457869318415844

/-! ## A110223.P14075996369917010202

`∩[A054504(n+1), A088017(n+1)]`
-/

namespace A110223.P14075996369917010202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054504 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088017 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110223.P14075996369917010202

/-! ## A110223.P18020009091508046833

`∩[A088017(1+n), A094784(n+1)]`
-/

namespace A110223.P18020009091508046833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088017 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094784 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110223.P18020009091508046833

/-! ## A110223.P3788868707717278117

`∩[eq[0, A081119(n+1)]+1, A088017(n+1)]`
-/

namespace A110223.P3788868707717278117
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081119 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088017 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A110223.P3788868707717278117

/-! ## A110223.P2249691382833342171

`∩[eq[0, A134108(n+1)]+1, A088017(n+1)]`
-/

namespace A110223.P2249691382833342171
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134108 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088017 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A110223.P2249691382833342171

/-!
# A110224: a(n) = Fibonacci(n)^3 + Fibonacci(n+1)^3.

The programs for A110224, the canonical program `A110224.P3827513139438470638` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110224 has offset 0).

The definition of A110224 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(n)^3+A000045(n+1)^3` (program `A110224.P3827513139438470638`, by `A110224.P3827513139438470638.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110224.P6417504194007898754

`ogf((1-x-3x^2-x^3)/(1-3x-6x^2+3x^3+x^4))`
-/

namespace A110224.P6417504194007898754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -3, -1] [1, -3, -6, 3, 1] n

end

end A110224.P6417504194007898754

namespace A110224

/-- `ogf((1-x-3x^2-x^3)/(1-3x-6x^2+3x^3+x^4))` -/
def P6417504194007898754.Spec : Prop :=
  ∀ n, P6417504194007898754.a n = A110224 n

end A110224

/-! ## A110224.P3827513139438470638

`A000045(n)^3+A000045(n+1)^3`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110224

/-- `A000045(n)^3+A000045(n+1)^3` -/
def P3827513139438470638.Spec : Prop :=
  ∀ n, P3827513139438470638.a n = A110224 n

theorem P3827513139438470638.correct : P3827513139438470638.Spec := by
  intro n
  simp only [A110224]

end A110224

/-! ## A110224.P484583850154548238

`3*a(n-1)+6*a(n-2)-3*a(n-3)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=9, a(3)=35`
-/

namespace A110224.P484583850154548238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 9, 35] fun n a =>
  3 * a (n - 1) + 6 * a (n - 2) - 3 * a (n - 3) - a (n - 4)

end

end A110224.P484583850154548238

namespace A110224

/-- `3*a(n-1)+6*a(n-2)-3*a(n-3)-a(n-4)` -/
def P484583850154548238.Spec : Prop :=
  ∀ n, P484583850154548238.a n = A110224 n

end A110224

/-! ## A110224.P17401156146525380545

`∑[A350473(n)]+1`
-/

namespace A110224.P17401156146525380545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350473 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A110224.P17401156146525380545

namespace A110224

/-- `∑[A350473(n)]+1` -/
def P17401156146525380545.Spec : Prop :=
  ∀ n, P17401156146525380545.a n = A110224 n

end A110224

/-! ## A110224.P12921069903991398457

`A056570(n)+∑[A346513(n)]`
-/

namespace A110224.P12921069903991398457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346513 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056570 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110224.P12921069903991398457

namespace A110224

/-- `A056570(n)+∑[A346513(n)]` -/
def P12921069903991398457.Spec : Prop :=
  ∀ n, P12921069903991398457.a n = A110224 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12921069903991398457.correct : P12921069903991398457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110224] [A110224.P12921069903991398457.f1, A110224.P12921069903991398457.a, A110224.P3827513139438470638.a] [A000045, A000045.P11838749114346432762.a, A056570, A056570.P8836543462792650410.a, A346513, A346513.P3129433938016438706.a]

end A110224

/-! ## A110224.P6463792889145675386

`A056570(n+1)+A056570(n)`
-/

namespace A110224.P6463792889145675386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056570 (n + 1) + A056570 n

end

end A110224.P6463792889145675386

namespace A110224

/-- `A056570(n+1)+A056570(n)` -/
def P6463792889145675386.Spec : Prop :=
  ∀ n, P6463792889145675386.a n = A110224 n

/-- Found by the tactic `unfold_references`. -/
theorem P6463792889145675386.correct : P6463792889145675386.Spec := by
  intro n
  simp only [A110224, Nat.add_sub_cancel, A110224.P6463792889145675386.a, A110224.P3827513139438470638.a, A000045, A000045.P11838749114346432762.a, A056570, A056570.P8836543462792650410.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A110224

/-! ## A110224.P7327177506434173327

`A000045(n+2)*A126116(2*n)`
-/

namespace A110224.P7327177506434173327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) * A126116 (2 * n)

end

end A110224.P7327177506434173327

namespace A110224

/-- `A000045(n+2)*A126116(2*n)` -/
def P7327177506434173327.Spec : Prop :=
  ∀ n, P7327177506434173327.a n = A110224 n

end A110224

/-! ## A110224.P1554592000335175447

`(A000071(n+2)+1)*A126116(2*n)`
-/

namespace A110224.P1554592000335175447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000071 (n + 2) + 1) * A126116 (2 * n)

end

end A110224.P1554592000335175447

namespace A110224

/-- `(A000071(n+2)+1)*A126116(2*n)` -/
def P1554592000335175447.Spec : Prop :=
  ∀ n, P1554592000335175447.a n = A110224 n

end A110224

/-! ## A110224.P13686914065336345359

`∑[A346513(n)]+A000045(n)²*A000045(n)`
-/

namespace A110224.P13686914065336345359
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346513 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + A000045 n ^ 2 * A000045 n

end

end A110224.P13686914065336345359

namespace A110224

/-- `∑[A346513(n)]+A000045(n)²*A000045(n)` -/
def P13686914065336345359.Spec : Prop :=
  ∀ n, P13686914065336345359.a n = A110224 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13686914065336345359.correct : P13686914065336345359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110224] [A110224.P13686914065336345359.f1, A110224.P13686914065336345359.a, A110224.P3827513139438470638.a] [A000045, A000045.P11838749114346432762.a, A346513, A346513.P3129433938016438706.a]

end A110224

/-! ## A110224.P2360730596253069388

`A001519(n+1)+A244309(n+1)+A244309(n)`
-/

namespace A110224.P2360730596253069388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 (n + 1) + (A244309 (n + 1) + A244309 n)

end

end A110224.P2360730596253069388

namespace A110224

/-- `A001519(n+1)+A244309(n+1)+A244309(n)` -/
def P2360730596253069388.Spec : Prop :=
  ∀ n, P2360730596253069388.a n = A110224 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2360730596253069388.correct : P2360730596253069388.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110224] [A110224.P2360730596253069388.a, A110224.P3827513139438470638.a] [A000045, A000045.P11838749114346432762.a, A001519, A001519.P3024448327137573148.a, A244309, A244309.P8886060340627937922.a]

end A110224

/-!
# A110225: Expansion of (-1+3*x+2*x^2-8*x^3+3*x^5-2*x^6-2*x^7+x^8) / ((x-1)*(x+1)*(x^2-2*x-1)*(x^2+2*x-1)).

The programs for A110225, the canonical program `A110225.P16210781142108200366` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110225 has offset 0).

The definition of A110225 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x-2x^2+8x^3-3x^5+2x^6+2x^7-x^8)/(1-7x^2+7x^4-x^6))` (program `A110225.P16210781142108200366`, by `A110225.P16210781142108200366.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110225.P16210781142108200366

`ogf((1-3x-2x^2+8x^3-3x^5+2x^6+2x^7-x^8)/(1-7x^2+7x^4-x^6))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110225

/-- `ogf((1-3x-2x^2+8x^3-3x^5+2x^6+2x^7-x^8)/(1-7x^2+7x^4-x^6))` -/
def P16210781142108200366.Spec : Prop :=
  ∀ n, P16210781142108200366.a n = A110225 n

theorem P16210781142108200366.correct : P16210781142108200366.Spec := by
  intro n
  simp only [A110225]

end A110225

/-! ## A110225.P9239017662204400449

`7*a(n-2)-7*a(n-4)+a(n-6)` with `a(0)=1, a(1)=-3, a(2)=5, a(3)=-13, a(4)=28, a(5)=-73, a(6)=164, a(7)=-421, a(8)=956`
-/

namespace A110225.P9239017662204400449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -3, 5, -13, 28, -73, 164, -421, 956] fun n a =>
  7 * a (n - 2) - 7 * a (n - 4) + a (n - 6)

end

end A110225.P9239017662204400449

namespace A110225

/-- `7*a(n-2)-7*a(n-4)+a(n-6)` -/
def P9239017662204400449.Spec : Prop :=
  ∀ n, P9239017662204400449.a n = A110225 n

/-- Found by the tactic `generating_function`. -/
theorem P9239017662204400449.correct : P9239017662204400449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110225, Nat.add_sub_cancel, A110225.P9239017662204400449.a, A110225.P16210781142108200366.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 6 = m + 3 by omega, show m + 3 < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A110225

/-!
# A110226: 1 + sum of first n 4-almost primes.

The programs for A110226, the canonical program `A110226.P12561086171439548655` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110226 has offset 0).

The definition of A110226 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110226.P139407875637805373

`a(n-1)+A014613(n)` with `a(0)=1`
-/

namespace A110226.P139407875637805373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A014613 n

end

end A110226.P139407875637805373

namespace A110226

/-- `a(n-1)+A014613(n)` -/
def P139407875637805373.Spec : Prop :=
  ∀ n, P139407875637805373.a n = A110226 n

end A110226

/-! ## A110226.P12561086171439548655

`∑[record[A101637(n+1)*n+1]]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A110226

/-- `∑[record[A101637(n+1)*n+1]]` -/
def P12561086171439548655.Spec : Prop :=
  ∀ n, P12561086171439548655.a n = A110226 n

theorem P12561086171439548655.correct : P12561086171439548655.Spec := by
  intro n
  simp only [A110226]

end A110226

/-! ## A110226.P15004603519588377817

`∑[∪[A014613(n+1), A056936(n)]]`
-/

namespace A110226.P15004603519588377817
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056936 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110226.P15004603519588377817

namespace A110226

/-- `∑[∪[A014613(n+1), A056936(n)]]` -/
def P15004603519588377817.Spec : Prop :=
  ∀ n, (P15004603519588377817.a n : ℤ) = A110226 n

end A110226

/-! ## A110226.P6874527061260201055

`∑[∪[A014613(n+1), A226529(n+1)]]`
-/

namespace A110226.P6874527061260201055
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226529 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110226.P6874527061260201055

namespace A110226

/-- `∑[∪[A014613(n+1), A226529(n+1)]]` -/
def P6874527061260201055.Spec : Prop :=
  ∀ n, (P6874527061260201055.a n : ℤ) = A110226 n

end A110226

/-! ## A110226.P10834426261103225619

`∑[∪[A005810(3*n), A014613(n+1)]]`
-/

namespace A110226.P10834426261103225619
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005810 (3 * n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110226.P10834426261103225619

namespace A110226

/-- `∑[∪[A005810(3*n), A014613(n+1)]]` -/
def P10834426261103225619.Spec : Prop :=
  ∀ n, (P10834426261103225619.a n : ℤ) = A110226 n

end A110226

/-! ## A110226.P17578737190250966508

`A086046(n+1)+1-A014613(n+1)`
-/

namespace A110226.P17578737190250966508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086046 (n + 1) + 1 - A014613 (n + 1)

end

end A110226.P17578737190250966508

namespace A110226

/-- `A086046(n+1)+1-A014613(n+1)` -/
def P17578737190250966508.Spec : Prop :=
  ∀ n, P17578737190250966508.a n = A110226 n

end A110226

/-! ## A110226.P8168589304849386505

`∑[eq[n, n-a(A001222(n))]]` with `a(0)=3, a(1)=1, a(2)=-9, a(3)=2, a(4)=0, a(5)=1`
-/

namespace A110226.P8168589304849386505
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.rec [3, 1, -9, 2, 0, 1] fun n f3 =>
  (n : ℤ) - f3 (A001222 n).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110226.P8168589304849386505

namespace A110226

/-- `∑[eq[n, n-a(A001222(n))]]` -/
def P8168589304849386505.Spec : Prop :=
  ∀ n, (P8168589304849386505.a n : ℤ) = A110226 n

end A110226

/-! ## A110226.P16096518275526326329

`∑[A165712(a(n-1))]` with `a(0)=1, a(1)=16`
-/

namespace A110226.P16096518275526326329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 16] fun n f1 =>
  A165712 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110226.P16096518275526326329

namespace A110226

/-- `∑[A165712(a(n-1))]` -/
def P16096518275526326329.Spec : Prop :=
  ∀ n, P16096518275526326329.a n = A110226 n

end A110226

/-!
# A110227: 4-almost primes p * q * r * s relatively prime to p + q + r + s.

The programs for A110227, the canonical program `A110227.P17854938781314769759` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110227 has offset 1).

The definition of A110227 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5177 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110227.P17854938781314769759

`record[A082344(A014613(n+4))]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A110227

/-- `record[A082344(A014613(n+4))]` -/
def P17854938781314769759.Spec : Prop :=
  ∀ n, P17854938781314769759.a n = A110227 (n + 1)

theorem P17854938781314769759.correct : P17854938781314769759.Spec := by
  intro n
  simp only [A110227, Nat.add_sub_cancel]

end A110227

/-! ## A110227.P18434041843796907482

`eq[A082299(n+1), A101637(n+1)]+1`
-/

namespace A110227.P18434041843796907482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A110227.P18434041843796907482

namespace A110227

/-- `eq[A082299(n+1), A101637(n+1)]+1` -/
def P18434041843796907482.Spec : Prop :=
  ∀ n, (P18434041843796907482.a n : ℤ) = A110227 (n + 1)

end A110227

/-! ## A110227.P3224009705948553510

`filter[A082300(n+1), A101637(#)]`
-/

namespace A110227.P3224009705948553510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082300 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n)

end

end A110227.P3224009705948553510

namespace A110227

/-- `filter[A082300(n+1), A101637(#)]` -/
def P3224009705948553510.Spec : Prop :=
  ∀ n, P3224009705948553510.a n = A110227 (n + 1)

end A110227

/-! ## A110227.P5030004579146822857

`∩[A014613(n+1), A082300(n+1)]`
-/

namespace A110227.P5030004579146822857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110227.P5030004579146822857

namespace A110227

/-- `∩[A014613(n+1), A082300(n+1)]` -/
def P5030004579146822857.Spec : Prop :=
  ∀ n, (P5030004579146822857.a n : ℤ) = A110227 (n + 1)

end A110227

/-! ## A110227.P18133695935130984706

`∩[A082300(n+1), A307342(n+1)]`
-/

namespace A110227.P18133695935130984706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082300 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307342 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110227.P18133695935130984706

namespace A110227

/-- `∩[A082300(n+1), A307342(n+1)]` -/
def P18133695935130984706.Spec : Prop :=
  ∀ n, (P18133695935130984706.a n : ℤ) = A110227 (n + 1)

end A110227

/-! ## A110227.P16198212547462949555

`A020725(eq[A082299(n+1), A101637(n+1)])`
-/

namespace A110227.P16198212547462949555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A110227.P16198212547462949555

namespace A110227

/-- `A020725(eq[A082299(n+1), A101637(n+1)])` -/
def P16198212547462949555.Spec : Prop :=
  ∀ n, P16198212547462949555.a n = A110227 (n + 1)

end A110227

/-! ## A110227.P13440176858974062770

`A065475(eq[A082299(n+1), A101637(n+1)])`
-/

namespace A110227.P13440176858974062770
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082299 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101637 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A110227.P13440176858974062770

namespace A110227

/-- `A065475(eq[A082299(n+1), A101637(n+1)])` -/
def P13440176858974062770.Spec : Prop :=
  ∀ n, P13440176858974062770.a n = A110227 (n + 1)

end A110227

/-!
# A110228: 4-almost primes p * q * r * s not relatively prime to p + q + r + s.

The programs for A110228, the canonical program `A110228.P56886554202489931` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110228 has offset 1).

The definition of A110228 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1783 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110228.P9492960274580109436

`filter[A370354(1+n), A101637(#)]`
-/

namespace A110228.P9492960274580109436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370354 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101637 (f1 j).toNat = 1) n)

end

end A110228.P9492960274580109436

namespace A110228

/-- `filter[A370354(1+n), A101637(#)]` -/
def P9492960274580109436.Spec : Prop :=
  ∀ n, P9492960274580109436.a n = A110228 (n + 1)

end A110228

/-! ## A110228.P8911090716339420151

`∩[A014613(1+n), A370354(n+1)]`
-/

namespace A110228.P8911090716339420151
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014613 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110228.P8911090716339420151

namespace A110228

/-- `∩[A014613(1+n), A370354(n+1)]` -/
def P8911090716339420151.Spec : Prop :=
  ∀ n, (P8911090716339420151.a n : ℤ) = A110228 (n + 1)

end A110228

/-! ## A110228.P56886554202489931

`lt[1, A082299(n+1)*A101637(n+1)]+1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A110228

/-- `lt[1, A082299(n+1)*A101637(n+1)]+1` -/
def P56886554202489931.Spec : Prop :=
  ∀ n, (P56886554202489931.a n : ℤ) = A110228 (n + 1)

theorem P56886554202489931.correct : P56886554202489931.Spec := by
  intro n
  simp only [A110228, Nat.add_sub_cancel]

end A110228

/-! ## A110228.P1043886727538624602

`A110290(A032555(n+1))/8`
-/

namespace A110228.P1043886727538624602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110290 (A032555 (n + 1)).toNat : ℚ) / 8

end

end A110228.P1043886727538624602

namespace A110228

/-- `A110290(A032555(n+1))/8` -/
def P1043886727538624602.Spec : Prop :=
  ∀ n, P1043886727538624602.a n = (A110228 (n + 1) : ℚ)

end A110228

/-! ## A110228.P6561172085124242320

`A110290(A110370(n+1))/8`
-/

namespace A110228.P6561172085124242320
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110290 (A110370 (n + 1)).toNat : ℚ) / 8

end

end A110228.P6561172085124242320

namespace A110228

/-- `A110290(A110370(n+1))/8` -/
def P6561172085124242320.Spec : Prop :=
  ∀ n, P6561172085124242320.a n = (A110228 (n + 1) : ℚ)

end A110228

/-!
# A110229: 5-almost primes p * q * r * s * t relatively prime to p + q + r + s + t.

The programs for A110229, the canonical program `A110229.P17987204273400737593` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110229 has offset 1).

The definition of A110229 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2729 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110229.P17987204273400737593

`record[A082344(A014614(n+2))]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A110229

/-- `record[A082344(A014614(n+2))]` -/
def P17987204273400737593.Spec : Prop :=
  ∀ n, P17987204273400737593.a n = A110229 (n + 1)

theorem P17987204273400737593.correct : P17987204273400737593.Spec := by
  intro n
  simp only [A110229, Nat.add_sub_cancel]

end A110229

/-! ## A110229.P6879059237342131379

`∩[A014614(n+1), A082300(n+1)]`
-/

namespace A110229.P6879059237342131379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014614 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110229.P6879059237342131379

namespace A110229

/-- `∩[A014614(n+1), A082300(n+1)]` -/
def P6879059237342131379.Spec : Prop :=
  ∀ n, (P6879059237342131379.a n : ℤ) = A110229 (n + 1)

end A110229

/-!
# A110230: 5-almost primes p * q * r * s * t not relatively prime to p + q + r + s + t.

The programs for A110230, the canonical program `A110230.P5744842396136358029` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110230 has offset 1).

The definition of A110230 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1812 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110230.P5744842396136358029

`∩[A014614(n+1), A370354(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A110230

/-- `∩[A014614(n+1), A370354(n+1)]` -/
def P5744842396136358029.Spec : Prop :=
  ∀ n, (P5744842396136358029.a n : ℤ) = A110230 (n + 1)

theorem P5744842396136358029.correct : P5744842396136358029.Spec := by
  intro n
  simp only [A110230, Nat.add_sub_cancel]

end A110230

/-! ## A110230.P7870417577221269181

`A014614(eq[A001687(n), A109671(n+1)])`
-/

namespace A110230.P7870417577221269181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001687 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109671 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014614 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A110230.P7870417577221269181

namespace A110230

/-- `A014614(eq[A001687(n), A109671(n+1)])` -/
def P7870417577221269181.Spec : Prop :=
  ∀ n, P7870417577221269181.a n = A110230 (n + 1)

end A110230

/-!
# A110231: 6-almost primes p * q * r * s * t * u relatively prime to p+q+r+s+t+u.

The programs for A110231, there is no canonical definition to state claims against.
-/

/-! ## A110231.P9373081332466747741

`record[A082344(A046306(n+2))]`
-/

namespace A110231.P9373081332466747741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082344 (A046306 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110231.P9373081332466747741

/-! ## A110231.P10894554656950964589

`∩[A046306(n+1), A082300(n+1)]`
-/

namespace A110231.P10894554656950964589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110231.P10894554656950964589

/-!
# A110232: 6-almost primes p * q * r * s * t * u not relatively prime to p+q+r+s+t+u.

The programs for A110232, there is no canonical definition to state claims against.
-/

/-! ## A110232.P7683918086620726033

`∩[A046306(n+1), A370354(n+1)]`
-/

namespace A110232.P7683918086620726033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046306 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110232.P7683918086620726033

/-! ## A110232.P4360112830509115874

`A046306(eq[A030167(n+3), A136522(n)]+1)`
-/

namespace A110232.P4360112830509115874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030167 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046306 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A110232.P4360112830509115874

/-!
# A110233: a(n) is the minimal b >= n such that the sum of consecutive integers from n to b is a perfect power.

The programs for A110233, there is no canonical definition to state claims against.
-/

/-! ## A110233.P10935306736237875292

`A110234(1+n)+n`
-/

namespace A110233.P10935306736237875292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110234 (1 + n) + (n : ℤ)

end

end A110233.P10935306736237875292

/-!
# A110234: Number of consecutive integers starting with n needed to sum to a perfect power.

The programs for A110234, there is no canonical definition to state claims against.
-/

/-! ## A110234.P186211701916202578

`A110233(n+1)-n`
-/

namespace A110234.P186211701916202578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110233 (n + 1) - (n : ℤ)

end

end A110234.P186211701916202578

/-! ## A110234.P12733365376964532314

`A001478(n+1)+A110233(n+1)+1`
-/

namespace A110234.P12733365376964532314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001478 (n + 1) + (A110233 (n + 1) + 1)

end

end A110234.P12733365376964532314

/-! ## A110234.P10605510259054083507

`A110233(n+1)+A024000(n+2)+1`
-/

namespace A110234.P10605510259054083507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110233 (n + 1) + A024000 (n + 2) + 1

end

end A110234.P10605510259054083507

/-! ## A110234.P5036338129599447658

`A114327(∑[n+2])+A110233(n+1)+1`
-/

namespace A110234.P5036338129599447658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 (∑ j ∈ Finset.range (n + 1), f1 j) + (A110233 (n + 1) + 1)

end

end A110234.P5036338129599447658

/-! ## A110234.P16580614431801755487

`A114327(A000096(n))+A110233(n+1)`
-/

namespace A110234.P16580614431801755487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 (A000096 n).toNat + A110233 (n + 1)

end

end A110234.P16580614431801755487

/-! ## A110234.P9943769549233064759

`A233583(A110233(n+1))+A024000(n)`
-/

namespace A110234.P9943769549233064759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233583 (A110233 (n + 1)).toNat + A024000 n

end

end A110234.P9943769549233064759

/-! ## A110234.P12648984835896706388

`A114327(A052905(n+6))+A110233(n+1)`
-/

namespace A110234.P12648984835896706388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 (A052905 (n + 6)).toNat + A110233 (n + 1)

end

end A110234.P12648984835896706388

/-!
# A110235: Triangle read by rows: T(n,k)(1<=k<=n) is the number of peakless Motzkin paths of length n having k (1,0) steps (can be easily translated into RNA secondary structure terminology).

The programs for A110235, there is no canonical definition to state claims against.
-/

/-! ## A110235.P13250590325154511964

`A110319(A209293(n+1))`
-/

namespace A110235.P13250590325154511964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110319 (A209293 (n + 1)).toNat

end

end A110235.P13250590325154511964

/-! ## A110235.P3667225045341845546

`A030111(n+1)/A061554(n)*A097610(n)`
-/

namespace A110235.P3667225045341845546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030111 (n + 1) : ℚ) / (A061554 n : ℚ) * (A097610 n : ℚ)

end

end A110235.P3667225045341845546

/-! ## A110235.P6058421287611245823

`A030111(n+1)/A135840(n+1)*A168561(n)`
-/

namespace A110235.P6058421287611245823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030111 (n + 1) : ℚ) / (A135840 (n + 1) : ℚ) * (A168561 n : ℚ)

end

end A110235.P6058421287611245823

/-! ## A110235.P17719301934804768562

`A030111(n+1)/A209278(n+1)*A168561(n)`
-/

namespace A110235.P17719301934804768562
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030111 (n + 1) : ℚ) / (A209278 (n + 1) : ℚ) * (A168561 n : ℚ)

end

end A110235.P17719301934804768562

/-! ## A110235.P14356409872409323623

`A046854(n)*A097610(n)/A189231(n)`
-/

namespace A110235.P14356409872409323623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046854 n * A097610 n : ℚ) / (A189231 n : ℚ)

end

end A110235.P14356409872409323623

/-!
# A110236: Number of (1,0) steps in all peakless Motzkin paths of length n (can be easily translated into RNA secondary structure terminology).

The programs for A110236, the canonical program `A110236.P8881772877409238106` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110236 has offset 1).

The definition of A110236 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110236.P8881772877409238106

`∑{#}[n, C(#+1, n-#+1)*C(#, n-#)]`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110236

/-- `∑{#}[n, C(#+1, n-#+1)*C(#, n-#)]` -/
def P8881772877409238106.Spec : Prop :=
  ∀ n, (P8881772877409238106.a n : ℤ) = A110236 (n + 1)

theorem P8881772877409238106.correct : P8881772877409238106.Spec := by
  intro n
  simp only [A110236, Nat.add_sub_cancel]

end A110236

/-! ## A110236.P3578863756959825831

`∑{#}[n, (#+1)*A110235(C(n+1, 2)+#+1)]`
-/

namespace A110236.P3578863756959825831
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A110235 (Nat.choose (n + 1) 2 + (k + 1))

end

end A110236.P3578863756959825831

namespace A110236

/-- `∑{#}[n, (#+1)*A110235(C(n+1, 2)+#+1)]` -/
def P3578863756959825831.Spec : Prop :=
  ∀ n, P3578863756959825831.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P14479138573987729901

`Δ[A187258(2+n)]`
-/

namespace A110236.P14479138573987729901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187258 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110236.P14479138573987729901

namespace A110236

/-- `Δ[A187258(2+n)]` -/
def P14479138573987729901.Spec : Prop :=
  ∀ n, P14479138573987729901.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P14476510244914092672

`Δ[A091964(n)-A166287(n)]`
-/

namespace A110236.P14476510244914092672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091964 n - A166287 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110236.P14476510244914092672

namespace A110236

/-- `Δ[A091964(n)-A166287(n)]` -/
def P14476510244914092672.Spec : Prop :=
  ∀ n, P14476510244914092672.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P17719640146142165337

`A089742(n)-A187258(n+2)`
-/

namespace A110236.P17719640146142165337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089742 n - A187258 (n + 2)

end

end A110236.P17719640146142165337

namespace A110236

/-- `A089742(n)-A187258(n+2)` -/
def P17719640146142165337.Spec : Prop :=
  ∀ n, P17719640146142165337.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P9515163856906719010

`A051286(n)+Δ[A166287(n+1)]`
-/

namespace A110236.P9515163856906719010
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166287 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051286 n + (f1 (n + 1) - f1 n)

end

end A110236.P9515163856906719010

namespace A110236

/-- `A051286(n)+Δ[A166287(n+1)]` -/
def P9515163856906719010.Spec : Prop :=
  ∀ n, P9515163856906719010.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P8469571158144719565

`A203611(n)+Δ[A088518(2*n)]`
-/

namespace A110236.P8469571158144719565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088518 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203611 n + (f1 (n + 1) - f1 n)

end

end A110236.P8469571158144719565

namespace A110236

/-- `A203611(n)+Δ[A088518(2*n)]` -/
def P8469571158144719565.Spec : Prop :=
  ∀ n, P8469571158144719565.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P17789487639440178684

`A190169(n+1)+A190166(n+1)`
-/

namespace A110236.P17789487639440178684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190169 (n + 1) + A190166 (n + 1)

end

end A110236.P17789487639440178684

namespace A110236

/-- `A190169(n+1)+A190166(n+1)` -/
def P17789487639440178684.Spec : Prop :=
  ∀ n, P17789487639440178684.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P1500937468192357573

`A091964(n+1)-A051286(n+1)`
-/

namespace A110236.P1500937468192357573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091964 (n + 1) - A051286 (n + 1)

end

end A110236.P1500937468192357573

namespace A110236

/-- `A091964(n+1)-A051286(n+1)` -/
def P1500937468192357573.Spec : Prop :=
  ∀ n, P1500937468192357573.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P16324187152590672173

`A051286(n+1)-A166300(n+1)`
-/

namespace A110236.P16324187152590672173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051286 (n + 1) - A166300 (n + 1)

end

end A110236.P16324187152590672173

namespace A110236

/-- `A051286(n+1)-A166300(n+1)` -/
def P16324187152590672173.Spec : Prop :=
  ∀ n, P16324187152590672173.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P15783475136634901310

`A051291(n+1)-A203611(n+1)`
-/

namespace A110236.P15783475136634901310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051291 (n + 1) - A203611 (n + 1)

end

end A110236.P15783475136634901310

namespace A110236

/-- `A051291(n+1)-A203611(n+1)` -/
def P15783475136634901310.Spec : Prop :=
  ∀ n, P15783475136634901310.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P11580447274967096993

`∑[A051291(n+1)-A051286(n+1)]`
-/

namespace A110236.P11580447274967096993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051291 (n + 1) - A051286 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110236.P11580447274967096993

namespace A110236

/-- `∑[A051291(n+1)-A051286(n+1)]` -/
def P11580447274967096993.Spec : Prop :=
  ∀ n, P11580447274967096993.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P1201186460516812748

`Δ[A088518(2*n+1)-A166287(n)]`
-/

namespace A110236.P1201186460516812748
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088518 (2 * n + 1) - A166287 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110236.P1201186460516812748

namespace A110236

/-- `Δ[A088518(2*n+1)-A166287(n)]` -/
def P1201186460516812748.Spec : Prop :=
  ∀ n, P1201186460516812748.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P9280191637349171915

`A051286(n)+A051291(n)-A004148(n)`
-/

namespace A110236.P9280191637349171915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051286 n + (A051291 n - A004148 n)

end

end A110236.P9280191637349171915

namespace A110236

/-- `A051286(n)+A051291(n)-A004148(n)` -/
def P9280191637349171915.Spec : Prop :=
  ∀ n, P9280191637349171915.a n = A110236 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9280191637349171915.correct : P9280191637349171915.Spec := by
  intro n
  simp only [A110236, Nat.add_sub_cancel, A110236.P9280191637349171915.a, A110236.P8881772877409238106.f1, A110236.P8881772877409238106.a, A004148, A004148.P7741593686067908301.f1, A004148.P7741593686067908301.a, A051286, A051286.P11633578616648757307.f1, A051286.P11633578616648757307.a, A051291, A051291.P4585347717719125515.a, A001006, A001006.P11199602840237397285.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A110236

/-! ## A110236.P3185784033628809493

`A051291(n+1)+A201631(n+1)-A110198(n+1)`
-/

namespace A110236.P3185784033628809493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051291 (n + 1) + (A201631 (n + 1) - A110198 (n + 1))

end

end A110236.P3185784033628809493

namespace A110236

/-- `A051291(n+1)+A201631(n+1)-A110198(n+1)` -/
def P3185784033628809493.Spec : Prop :=
  ∀ n, P3185784033628809493.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P14581521099608674298

`A201631(n+2)-A110198(n+1)`
-/

namespace A110236.P14581521099608674298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201631 (n + 2) - A110198 (n + 1)

end

end A110236.P14581521099608674298

namespace A110236

/-- `A201631(n+2)-A110198(n+1)` -/
def P14581521099608674298.Spec : Prop :=
  ∀ n, P14581521099608674298.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P12725567311617802384

`A051286(n+2)-A203611(n+2)`
-/

namespace A110236.P12725567311617802384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051286 (n + 2) - A203611 (n + 2)

end

end A110236.P12725567311617802384

namespace A110236

/-- `A051286(n+2)-A203611(n+2)` -/
def P12725567311617802384.Spec : Prop :=
  ∀ n, P12725567311617802384.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P1060710456474510182

`A201631(n+2)-(A203611(n+1)+A201631(n+1))`
-/

namespace A110236.P1060710456474510182
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201631 (n + 2) - (A203611 (n + 1) + A201631 (n + 1))

end

end A110236.P1060710456474510182

namespace A110236

/-- `A201631(n+2)-(A203611(n+1)+A201631(n+1))` -/
def P1060710456474510182.Spec : Prop :=
  ∀ n, P1060710456474510182.a n = A110236 (n + 1)

end A110236

/-! ## A110236.P4210845627518805775

`A097860(A087811(n+2)+1)`
-/

namespace A110236.P4210845627518805775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097860 (A087811 (n + 2) + 1).toNat

end

end A110236.P4210845627518805775

namespace A110236

/-- `A097860(A087811(n+2)+1)` -/
def P4210845627518805775.Spec : Prop :=
  ∀ n, P4210845627518805775.a n = A110236 (n + 1)

end A110236

/-!
# A110237: Triangle read by rows: T(n,k) (0 <= k <= ceiling(n/2)-1) is the number of (1,0) steps at level k in all peakless Motzkin paths of length n (can be easily translated into RNA secondary structure terminology).

The programs for A110237, the canonical program `A110237.P17964653870592893438` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110237 has offset 1).

The definition of A110237 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4970 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110237.P17964653870592893438

`A097724(comp[n²]+n)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110237

/-- `A097724(comp[n²]+n)` -/
def P17964653870592893438.Spec : Prop :=
  ∀ n, P17964653870592893438.a n = A110237 (n + 1)

theorem P17964653870592893438.correct : P17964653870592893438.Spec := by
  intro n
  simp only [A110237, Nat.add_sub_cancel]

end A110237

/-! ## A110237.P8982923347468644605

`A191579(A000037(n+1)+1+n)`
-/

namespace A110237.P8982923347468644605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191579 (A000037 (n + 1) + 1 + (n : ℤ)).toNat

end

end A110237.P8982923347468644605

namespace A110237

/-- `A191579(A000037(n+1)+1+n)` -/
def P8982923347468644605.Spec : Prop :=
  ∀ n, P8982923347468644605.a n = A110237 (n + 1)

end A110237

/-!
# A110239: Number of (1,1) steps in all peakless Motzkin paths of length n.

The programs for A110239, the canonical program `A110239.P8020278256433571042` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110239 has offset 3).

The definition of A110239 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 240 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110239.P850899086147455588

`A203611(n+3)-A004148(n+3)`
-/

namespace A110239.P850899086147455588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203611 (n + 3) - A004148 (n + 3)

end

end A110239.P850899086147455588

namespace A110239

/-- `A203611(n+3)-A004148(n+3)` -/
def P850899086147455588.Spec : Prop :=
  ∀ n, P850899086147455588.a n = A110239 (n + 3)

end A110239

/-! ## A110239.P8020278256433571042

`A114713(n+1)-A110236(n+2)`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A110239

/-- `A114713(n+1)-A110236(n+2)` -/
def P8020278256433571042.Spec : Prop :=
  ∀ n, P8020278256433571042.a n = A110239 (n + 3)

theorem P8020278256433571042.correct : P8020278256433571042.Spec := by
  intro n
  simp only [A110239, Nat.add_sub_cancel]

end A110239

/-! ## A110239.P12440542118018463924

`A110320(n+3)-A110236(n+3)`
-/

namespace A110239.P12440542118018463924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110320 (n + 3) - A110236 (n + 3)

end

end A110239.P12440542118018463924

namespace A110239

/-- `A110320(n+3)-A110236(n+3)` -/
def P12440542118018463924.Spec : Prop :=
  ∀ n, P12440542118018463924.a n = A110239 (n + 3)

end A110239

/-! ## A110239.P6309479643387562987

`A079487(A005893(n+3))`
-/

namespace A110239.P6309479643387562987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079487 (A005893 (n + 3)).toNat

end

end A110239.P6309479643387562987

namespace A110239

/-- `A079487(A005893(n+3))` -/
def P6309479643387562987.Spec : Prop :=
  ∀ n, P6309479643387562987.a n = A110239 (n + 3)

end A110239

/-! ## A110239.P16737696575679507457

`record[A079487(A005893(A020986(n)))]`
-/

namespace A110239.P16737696575679507457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079487 (A005893 (A020986 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110239.P16737696575679507457

namespace A110239

/-- `record[A079487(A005893(A020986(n)))]` -/
def P16737696575679507457.Spec : Prop :=
  ∀ n, P16737696575679507457.a n = A110239 (n + 3)

end A110239

/-! ## A110239.P5715908640323906448

`record[A079487(A005893(A025480(n)))]`
-/

namespace A110239.P5715908640323906448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079487 (A005893 (A025480 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110239.P5715908640323906448

namespace A110239

/-- `record[A079487(A005893(A025480(n)))]` -/
def P5715908640323906448.Spec : Prop :=
  ∀ n, P5715908640323906448.a n = A110239 (n + 3)

end A110239

/-!
# A110240: Decimal form of binary integer produced by the ON cells at n-th generation following Wolfram's Rule 30 cellular automaton starting from a single ON-cell represented as 1.

The programs for A110240, the canonical program `A110240.P11302623122308525512` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110240 has offset 0).

The definition of A110240 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A269160, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A110240.P11302623122308525512

`A269160(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A110240

/-- `A269160(a(n-1))` -/
def P11302623122308525512.Spec : Prop :=
  ∀ n, P11302623122308525512.a n = A110240 n

theorem P11302623122308525512.correct : P11302623122308525512.Spec := by
  intro n
  simp only [A110240]

end A110240

/-! ## A110240.P7085240563134923672

`A030101(A265281(n))`
-/

namespace A110240.P7085240563134923672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030101 (A265281 n).toNat

end

end A110240.P7085240563134923672

namespace A110240

/-- `A030101(A265281(n))` -/
def P7085240563134923672.Spec : Prop :=
  ∀ n, P7085240563134923672.a n = A110240 n

end A110240

/-! ## A110240.P7017584569408878589

`xor(2*or(2*a(n-1), a(n-1)), a(n-1))` with `a(0)=1`
-/

namespace A110240.P7017584569408878589
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (2 * Nat.lor (2 * a (n - 1)) (a (n - 1))) (a (n - 1))

end

end A110240.P7017584569408878589

namespace A110240

/-- `xor(2*or(2*a(n-1), a(n-1)), a(n-1))` -/
def P7017584569408878589.Spec : Prop :=
  ∀ n, (P7017584569408878589.a n : ℤ) = A110240 n

end A110240

/-! ## A110240.P17883374151482817742

`xor(xor(2*a(n-1), a(n-1))+3*a(n-1), a(n-1))` with `a(0)=1`
-/

namespace A110240.P17883374151482817742
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.xor (Nat.xor (2 * a (n - 1)) (a (n - 1)) + 3 * a (n - 1)) (a (n - 1))

end

end A110240.P17883374151482817742

namespace A110240

/-- `xor(xor(2*a(n-1), a(n-1))+3*a(n-1), a(n-1))` -/
def P17883374151482817742.Spec : Prop :=
  ∀ n, (P17883374151482817742.a n : ℤ) = A110240 n

end A110240

/-! ## A110240.P9772131361967264884

`xor(A038184(n), A327972(n))`
-/

namespace A110240.P9772131361967264884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A038184 n) (A327972 n)

end

end A110240.P9772131361967264884

namespace A110240

/-- `xor(A038184(n), A327972(n))` -/
def P9772131361967264884.Spec : Prop :=
  ∀ n, P9772131361967264884.a n = A110240 n

end A110240

/-! ## A110240.P13910818658099839240

`xor(A265281(n), A327971(n))`
-/

namespace A110240.P13910818658099839240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A265281 n) (A327971 n)

end

end A110240.P13910818658099839240

namespace A110240

/-- `xor(A265281(n), A327971(n))` -/
def P13910818658099839240.Spec : Prop :=
  ∀ n, P13910818658099839240.a n = A110240 n

end A110240

/-! ## A110240.P3889445573233084510

`xor(A267357(n), A328103(n))`
-/

namespace A110240.P3889445573233084510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A267357 n) (A328103 n)

end

end A110240.P3889445573233084510

namespace A110240

/-- `xor(A267357(n), A328103(n))` -/
def P3889445573233084510.Spec : Prop :=
  ∀ n, P3889445573233084510.a n = A110240 n

end A110240

/-!
# A110241: J(n)^3+J(n+1)^3, where J(n) = the Jacobsthal number A001045(n).

The programs for A110241, the canonical program `A110241.P6079462318007196430` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110241 has offset 0).

The definition of A110241 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110241.P2226443468695412008

`ogf((1-4x-8x^2)/(1-6x-24x^2+64x^3))`
-/

namespace A110241.P2226443468695412008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4, -8] [1, -6, -24, 64] n

end

end A110241.P2226443468695412008

namespace A110241

/-- `ogf((1-4x-8x^2)/(1-6x-24x^2+64x^3))` -/
def P2226443468695412008.Spec : Prop :=
  ∀ n, P2226443468695412008.a n = A110241 n

/-- Found by the tactic `generating_function`. -/
theorem P2226443468695412008.correct : P2226443468695412008.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110241, Nat.add_sub_cancel, A110241.P2226443468695412008.a, A110241.P6079462318007196430.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A110241

/-! ## A110241.P6079462318007196430

`6*a(n-1)+24*a(n-2)-64*a(n-3)` with `a(0)=1, a(1)=2, a(2)=28`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110241

/-- `6*a(n-1)+24*a(n-2)-64*a(n-3)` -/
def P6079462318007196430.Spec : Prop :=
  ∀ n, P6079462318007196430.a n = A110241 n

theorem P6079462318007196430.correct : P6079462318007196430.Spec := by
  intro n
  simp only [A110241]

end A110241

/-! ## A110241.P5720445892954560675

`2^n/3+8^n/3+(-4)^n/3`
-/

namespace A110241.P5720445892954560675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) / 3 + (8 ^ n : ℚ) / 3 + ((-4) ^ n : ℚ) / 3

end

end A110241.P5720445892954560675

namespace A110241

/-- `2^n/3+8^n/3+(-4)^n/3` -/
def P5720445892954560675.Spec : Prop :=
  ∀ n, P5720445892954560675.a n = (A110241 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5720445892954560675.correct : P5720445892954560675.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A110241, Nat.add_sub_cancel, A110241.P5720445892954560675.a, A110241.P6079462318007196430.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A110241, Nat.add_sub_cancel, A110241.P5720445892954560675.a, A110241.P6079462318007196430.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A110241

/-! ## A110241.P1259734413268663980

`2^n*A245489(n)`
-/

namespace A110241.P1259734413268663980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A245489 n

end

end A110241.P1259734413268663980

namespace A110241

/-- `2^n*A245489(n)` -/
def P1259734413268663980.Spec : Prop :=
  ∀ n, P1259734413268663980.a n = A110241 n

end A110241

/-! ## A110241.P6541508577648487377

`lcm(A000079(n), A245489(n))`
-/

namespace A110241.P6541508577648487377
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000079 n) (A245489 n)

end

end A110241.P6541508577648487377

namespace A110241

/-- `lcm(A000079(n), A245489(n))` -/
def P6541508577648487377.Spec : Prop :=
  ∀ n, (P6541508577648487377.a n : ℤ) = A110241 n

end A110241

/-! ## A110241.P3238369174022110728

`(A108924(n)-A084175(n))*A000079(n)`
-/

namespace A110241.P3238369174022110728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A108924 n - A084175 n) * A000079 n

end

end A110241.P3238369174022110728

namespace A110241

/-- `(A108924(n)-A084175(n))*A000079(n)` -/
def P3238369174022110728.Spec : Prop :=
  ∀ n, P3238369174022110728.a n = A110241 n

end A110241

/-! ## A110241.P4402423935493016976

`xor(A002450(n)*A014551(n), A283642(n))`
-/

namespace A110241.P4402423935493016976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002450 n * A014551 n) (A283642 n)

end

end A110241.P4402423935493016976

namespace A110241

/-- `xor(A002450(n)*A014551(n), A283642(n))` -/
def P4402423935493016976.Spec : Prop :=
  ∀ n, P4402423935493016976.a n = A110241 n

end A110241

/-! ## A110241.P6332072717054961233

`xor(A002450(n)*A166977(n), A283642(n))`
-/

namespace A110241.P6332072717054961233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A002450 n * A166977 n) (A283642 n)

end

end A110241.P6332072717054961233

namespace A110241

/-- `xor(A002450(n)*A166977(n), A283642(n))` -/
def P6332072717054961233.Spec : Prop :=
  ∀ n, P6332072717054961233.a n = A110241 n

end A110241

/-!
# A110243: Row sums of a Jacobi triangle.

The programs for A110243, there is no canonical definition to state claims against.
-/

/-! ## A110243.P17073394831427463737

`∑{digits}[A110252(n), A092220(#)]`
-/

namespace A110243.P17073394831427463737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092220 x).sum

end

end A110243.P17073394831427463737

/-! ## A110243.P13612331812630245968

`∑{digits}[A110252(n), A102283(#)]`
-/

namespace A110243.P13612331812630245968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A102283 x).sum

end

end A110243.P13612331812630245968

/-! ## A110243.P10211640237461545439

`∑{digits}[A110252(n), A030201(#²)]`
-/

namespace A110243.P10211640237461545439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A030201 (x ^ 2)).sum

end

end A110243.P10211640237461545439

/-! ## A110243.P4744454695289935923

`∑{digits}[A110252(n), 1-A097805(#)]`
-/

namespace A110243.P4744454695289935923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - A097805 x).sum

end

end A110243.P4744454695289935923

/-! ## A110243.P13034909746546824207

`∑{digits}[A110252(n), 1-A274581(#)]`
-/

namespace A110243.P13034909746546824207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - A274581 x).sum

end

end A110243.P13034909746546824207

/-!
# A110245: Inverse of a Jacobi number triangle.

The programs for A110245, there is no canonical definition to state claims against.
-/

/-! ## A110245.P18198086157360765963

`A123230(A167921(n+1))`
-/

namespace A110245.P18198086157360765963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123230 (A167921 (n + 1)).toNat

end

end A110245.P18198086157360765963

/-! ## A110245.P12791851033495123175

`A029201(n)-A106165(A106164(n))`
-/

namespace A110245.P12791851033495123175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029201 n - A106165 (A106164 n).toNat

end

end A110245.P12791851033495123175

/-! ## A110245.P18394619302210725061

`A221960(A176129(n)+A143316(n+1))`
-/

namespace A110245.P18394619302210725061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221960 (A176129 n + A143316 (n + 1)).toNat

end

end A110245.P18394619302210725061

/-! ## A110245.P2937532718550330833

`A036968(A284455(n+1)+A138222(n+1))`
-/

namespace A110245.P2937532718550330833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036968 (A284455 (n + 1) + A138222 (n + 1)).toNat

end

end A110245.P2937532718550330833

/-! ## A110245.P7339072877044514769

`A366766(n+1)-A127094(A094530(n+1))`
-/

namespace A110245.P7339072877044514769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366766 (n + 1) - A127094 (A094530 (n + 1)).toNat

end

end A110245.P7339072877044514769

/-!
# A110246: Second column of number triangle A110245.

The programs for A110246, there is no canonical definition to state claims against.
-/

/-! ## A110246.P1368126366262057218

`A110245(A000124(n))%(3^n)`
-/

namespace A110246.P1368126366262057218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A110245 (A000124 n).toNat) (3 ^ n : ℤ)

end

end A110246.P1368126366262057218

/-! ## A110246.P5950171461385942825

`A057427(n)*A110245(∑[n]+1)`
-/

namespace A110246.P5950171461385942825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n * A110245 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A110246.P5950171461385942825

/-! ## A110246.P6799730081763124125

`A110245(∑[n]+1)%A000041(n+1)`
-/

namespace A110246.P6799730081763124125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A110245 (∑ j ∈ Finset.range (n + 1), f1 j + 1)) (A000041 (n + 1))

end

end A110246.P6799730081763124125

/-! ## A110246.P17309877998579677690

`A110245(∑[n]+1)+C(n, A004789(n))`
-/

namespace A110246.P17309877998579677690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110245 (∑ j ∈ Finset.range (n + 1), f1 j + 1) + (Nat.choose n (A004789 n).toNat : ℤ)

end

end A110246.P17309877998579677690

/-! ## A110246.P15049978749378213860

`char[A026741(n+1)]*A110245(∑[n]+1)`
-/

namespace A110246.P15049978749378213860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A110245 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

end

end A110246.P15049978749378213860

/-! ## A110246.P15481716745999849613

`A110245(A000124(n))+A000007(n)`
-/

namespace A110246.P15481716745999849613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110245 (A000124 n).toNat + A000007 n

end

end A110246.P15481716745999849613

/-! ## A110246.P5685670191472759926

`A110245(A000124(n)+A000038(n))`
-/

namespace A110246.P5685670191472759926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110245 (A000124 n + A000038 n).toNat

end

end A110246.P5685670191472759926

/-!
# A110247: A Jacobi number triangle.

The programs for A110247, there is no canonical definition to state claims against.
-/

/-! ## A110247.P11822438968825507679

`A016242(A265170(n+1)+6)`
-/

namespace A110247.P11822438968825507679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016242 (A265170 (n + 1) + 6).toNat

end

end A110247.P11822438968825507679

/-! ## A110247.P3368290602919737609

`A056594(A161564(A048993(n)))`
-/

namespace A110247.P3368290602919737609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056594 (A161564 (A048993 n).toNat).toNat

end

end A110247.P3368290602919737609

/-! ## A110247.P9411151615704806434

`A297742(A294219(n))`
-/

namespace A110247.P9411151615704806434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297742 (A294219 n).toNat

end

end A110247.P9411151615704806434

/-! ## A110247.P11826978785808126049

`A011586(A399142(n+1))`
-/

namespace A110247.P11826978785808126049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011586 (A399142 (n + 1)).toNat

end

end A110247.P11826978785808126049

/-! ## A110247.P2990761562771303841

`A388073(A308704(n+2))`
-/

namespace A110247.P2990761562771303841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388073 (A308704 (n + 2)).toNat

end

end A110247.P2990761562771303841

/-!
# A110248: Row sums of a Jacobi number triangle.

The programs for A110248, there is no canonical definition to state claims against.
-/

/-! ## A110248.P14614503674954574057

`∑{digits}[A110251(n), A092202(#)]`
-/

namespace A110248.P14614503674954574057
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092202 x).sum

end

end A110248.P14614503674954574057

/-! ## A110248.P4928006545645948968

`∑{digits}[A110251(n), A092220(#)]`
-/

namespace A110248.P4928006545645948968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A092220 x).sum

end

end A110248.P4928006545645948968

/-! ## A110248.P6785208813409833875

`∑{digits}[A110251(n), A102283(#)]`
-/

namespace A110248.P6785208813409833875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110251 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A102283 x).sum

end

end A110248.P6785208813409833875

/-!
# A110249: Diagonal sums of a Jacobi number triangle.

The programs for A110249, there is no canonical definition to state claims against.
-/

/-! ## A110249.P14284137140217050766

`A166486(3*n+1)*A339399(A005940(2*n+1))`
-/

namespace A110249.P14284137140217050766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 (3 * n + 1) * A339399 (A005940 (2 * n + 1)).toNat

end

end A110249.P14284137140217050766

/-! ## A110249.P11095561619193257049

`A160381(4*A282422(n))`
-/

namespace A110249.P11095561619193257049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160381 (4 * A282422 n).toNat

end

end A110249.P11095561619193257049

/-! ## A110249.P8555954668236217996

`and(A086289(3*2^n-1), A086289(n+5))`
-/

namespace A110249.P8555954668236217996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A086289 (3 * 2 ^ n - 1)) (A086289 (n + 5))

end

end A110249.P8555954668236217996

/-!
# A110250: Inverse of a Jacobi number triangle.

The programs for A110250, there is no canonical definition to state claims against.
-/

/-! ## A110250.P10018837315343887000

`Δ[A008683(lcm(6, A216653(n+1)))]`
-/

namespace A110250.P10018837315343887000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (Int.lcm 6 (A216653 (n + 1)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110250.P10018837315343887000

/-! ## A110250.P6877415981027925117

`A004718(A090238(n)^A233543(n))`
-/

namespace A110250.P6877415981027925117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004718 (SequenceMachineLib.roundAway ((A090238 n : ℚ) ^ (A233543 n : ℤ))).toNat

end

end A110250.P6877415981027925117

/-! ## A110250.P627982061287384201

`A101688(n)-A074941(A178070(2*n+1))`
-/

namespace A110250.P627982061287384201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101688 n - A074941 (A178070 (2 * n + 1)).toNat

end

end A110250.P627982061287384201

/-! ## A110250.P15934694663775664467

`A134541(A338765(n+1))`
-/

namespace A110250.P15934694663775664467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134541 (A338765 (n + 1)).toNat

end

end A110250.P15934694663775664467

/-!
# A110251: A Jacobi transform of 10^n.

The programs for A110251, there is no canonical definition to state claims against.
-/

/-! ## A110251.P12470453185779510469

`A110253(n)-A110252(n)`
-/

namespace A110251.P12470453185779510469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110253 n - A110252 n

end

end A110251.P12470453185779510469

/-!
# A110252: A Jacobi transform of 10^n.

The programs for A110252, there is no canonical definition to state claims against.
-/

/-! ## A110252.P17129970983539408769

`A110253(n)-A110251(n)`
-/

namespace A110252.P17129970983539408769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110253 n - A110251 n

end

end A110252.P17129970983539408769

/-!
# A110253: A sum of Jacobi transforms of 10^n.

The programs for A110253, there is no canonical definition to state claims against.
-/

/-! ## A110253.P12582311084351174857

`A110251(n)+A110252(n)`
-/

namespace A110253.P12582311084351174857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110251 n + A110252 n

end

end A110253.P12582311084351174857

/-!
# A110254: Square-indexed values of A110243.

The programs for A110254, the canonical program `A110254.P9092773517580308089` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110254 has offset 0).

The definition of A110254 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 935 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110254.P11968795611474555509

`A110243(n²)`
-/

namespace A110254.P11968795611474555509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110243 (n ^ 2)

end

end A110254.P11968795611474555509

namespace A110254

/-- `A110243(n²)` -/
def P11968795611474555509.Spec : Prop :=
  ∀ n, P11968795611474555509.a n = A110254 n

end A110254

/-! ## A110254.P6392956372645164448

`n*A384710(2*n)+1`
-/

namespace A110254.P6392956372645164448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A384710 (2 * n) + 1

end

end A110254.P6392956372645164448

namespace A110254

/-- `n*A384710(2*n)+1` -/
def P6392956372645164448.Spec : Prop :=
  ∀ n, P6392956372645164448.a n = A110254 n

end A110254

/-! ## A110254.P7884147705412749863

`∑{d}[2*n, A007431(#)]*n+1`
-/

namespace A110254.P7884147705412749863
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A007431 d) * (n : ℤ) + 1

end

end A110254.P7884147705412749863

namespace A110254

/-- `∑{d}[2*n, A007431(#)]*n+1` -/
def P7884147705412749863.Spec : Prop :=
  ∀ n, P7884147705412749863.a n = A110254 n

end A110254

/-! ## A110254.P14254616524301749992

`A132953(round(1/acot(n))+n)+1`
-/

namespace A110254.P14254616524301749992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132953 (SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot (n : ℝ)) + (n : ℤ)).toNat + 1

end

end A110254.P14254616524301749992

namespace A110254

/-- `A132953(round(1/acot(n))+n)+1` -/
def P14254616524301749992.Spec : Prop :=
  ∀ n, P14254616524301749992.a n = A110254 n

end A110254

/-! ## A110254.P17952011558592977017

`n*A062570(abs(1-n)+1)+1`
-/

namespace A110254.P17952011558592977017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A062570 (|1 - (n : ℤ)| + 1).toNat + 1

end

end A110254.P17952011558592977017

namespace A110254

/-- `n*A062570(abs(1-n)+1)+1` -/
def P17952011558592977017.Spec : Prop :=
  ∀ n, P17952011558592977017.a n = A110254 n

end A110254

/-! ## A110254.P15491570495513891035

`n*A000010(gcd(n, C(2, n))+n)+1`
-/

namespace A110254.P15491570495513891035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000010 (Nat.gcd n (Nat.choose 2 n) + n) + 1

end

end A110254.P15491570495513891035

namespace A110254

/-- `n*A000010(gcd(n, C(2, n))+n)+1` -/
def P15491570495513891035.Spec : Prop :=
  ∀ n, P15491570495513891035.a n = A110254 n

end A110254

/-! ## A110254.P7016364098495370841

`n*A000010(floor(acot(n))+2*n)+1`
-/

namespace A110254.P7016364098495370841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A000010 (⌊SequenceMachineLib.acot (n : ℝ)⌋ + (2 * n : ℤ)).toNat + 1

end

end A110254.P7016364098495370841

namespace A110254

/-- `n*A000010(floor(acot(n))+2*n)+1` -/
def P7016364098495370841.Spec : Prop :=
  ∀ n, P7016364098495370841.a n = A110254 n

end A110254

/-! ## A110254.P9092773517580308089

`lcm(n, A023896(record[A124625(n)]))+1`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110254

/-- `lcm(n, A023896(record[A124625(n)]))+1` -/
def P9092773517580308089.Spec : Prop :=
  ∀ n, (P9092773517580308089.a n : ℤ) = A110254 n

theorem P9092773517580308089.correct : P9092773517580308089.Spec := by
  intro n
  simp only [A110254]

end A110254

/-! ## A110254.P14322414982926703054

`n*A225530(2*n)+1`
-/

namespace A110254.P14322414982926703054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A225530 (2 * n) + 1

end

end A110254.P14322414982926703054

namespace A110254

/-- `n*A225530(2*n)+1` -/
def P14322414982926703054.Spec : Prop :=
  ∀ n, P14322414982926703054.a n = A110254 n

end A110254

/-! ## A110254.P12633090517312212709

`A141310(n*A225530(2*n))`
-/

namespace A110254.P12633090517312212709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141310 ((n : ℤ) * A225530 (2 * n)).toNat

end

end A110254.P12633090517312212709

namespace A110254

/-- `A141310(n*A225530(2*n))` -/
def P12633090517312212709.Spec : Prop :=
  ∀ n, P12633090517312212709.a n = A110254 n

end A110254

/-!
# A110255: Numerators in the fractional coefficients that form the partial quotients of the continued fraction representation of the inverse tangent of 1/x.

The programs for A110255, there is no canonical definition to state claims against.
-/

/-! ## A110255.P5110259686842496782

`char[1]+abs(A095159(n+1))`
-/

namespace A110255.P5110259686842496782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + |A095159 (n + 1)|

end

end A110255.P5110259686842496782

/-! ## A110255.P5927937678127758123

`abs(or(A095159(1+n), A209229(n)))`
-/

namespace A110255.P5927937678127758123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (A095159 (1 + n)) (A209229 n)|

end

end A110255.P5927937678127758123

/-! ## A110255.P1689395057271035322

`abs(or(A095159(n+1), A296066(n+1)))`
-/

namespace A110255.P1689395057271035322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor (A095159 (n + 1)) (A296066 (n + 1))|

end

end A110255.P1689395057271035322

/-!
# A110257: Numerators in the coefficients that form the odd-indexed partial quotients of the continued fraction representation of the inverse tangent of 1/x.

The programs for A110257, the canonical program `A110257.P16520114715403784889` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110257 has offset 1).

The definition of A110257 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110257.P8951749140555236967

`A110255(2*n+1)`
-/

namespace A110257.P8951749140555236967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110255 (2 * n + 1)

end

end A110257.P8951749140555236967

namespace A110257

/-- `A110255(2*n+1)` -/
def P8951749140555236967.Spec : Prop :=
  ∀ n, P8951749140555236967.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P16520114715403784889

`(4*n+1)*A002894(n)/4^A000120(n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A110257

/-- `(4*n+1)*A002894(n)/4^A000120(n)` -/
def P16520114715403784889.Spec : Prop :=
  ∀ n, P16520114715403784889.a n = (A110257 (n + 1) : ℚ)

end A110257

/-! ## A110257.P12451711163348480393

`abs(A095159(2*n+1))`
-/

namespace A110257.P12451711163348480393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A095159 (2 * n + 1)|

end

end A110257.P12451711163348480393

namespace A110257

/-- `abs(A095159(2*n+1))` -/
def P12451711163348480393.Spec : Prop :=
  ∀ n, P12451711163348480393.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P3555712437269959075

`(4*n+1)*A038534(n)`
-/

namespace A110257.P3555712437269959075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * A038534 n

end

end A110257.P3555712437269959075

namespace A110257

/-- `(4*n+1)*A038534(n)` -/
def P3555712437269959075.Spec : Prop :=
  ∀ n, P3555712437269959075.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P17544109294464287075

`(4*n+1)*A001790(n)²`
-/

namespace A110257.P17544109294464287075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n + 1 : ℤ) * A001790 n ^ 2

end

end A110257.P17544109294464287075

namespace A110257

/-- `(4*n+1)*A001790(n)²` -/
def P17544109294464287075.Spec : Prop :=
  ∀ n, P17544109294464287075.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P95500583647881353

`A163590(2*n)²*(4*n+1)`
-/

namespace A110257.P95500583647881353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163590 (2 * n) ^ 2 * (4 * n + 1 : ℤ)

end

end A110257.P95500583647881353

namespace A110257

/-- `A163590(2*n)²*(4*n+1)` -/
def P95500583647881353.Spec : Prop :=
  ∀ n, P95500583647881353.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P15623857124632796295

`A001790(n)²*A016813(n)`
-/

namespace A110257.P15623857124632796295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n ^ 2 * A016813 n

end

end A110257.P15623857124632796295

namespace A110257

/-- `A001790(n)²*A016813(n)` -/
def P15623857124632796295.Spec : Prop :=
  ∀ n, P15623857124632796295.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P9420209196853917880

`2*A069955(n)-A038534(n)`
-/

namespace A110257.P9420209196853917880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A069955 n - A038534 n

end

end A110257.P9420209196853917880

namespace A110257

/-- `2*A069955(n)-A038534(n)` -/
def P9420209196853917880.Spec : Prop :=
  ∀ n, P9420209196853917880.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P5784764127894315851

`2*A069955(n)-A001790(n)²`
-/

namespace A110257.P5784764127894315851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A069955 n - A001790 n ^ 2

end

end A110257.P5784764127894315851

namespace A110257

/-- `2*A069955(n)-A001790(n)²` -/
def P5784764127894315851.Spec : Prop :=
  ∀ n, P5784764127894315851.a n = A110257 (n + 1)

end A110257

/-! ## A110257.P5313024933866153972

`A001790(n)²*A005408(2*n)`
-/

namespace A110257.P5313024933866153972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001790 n ^ 2 * A005408 (2 * n)

end

end A110257.P5313024933866153972

namespace A110257

/-- `A001790(n)²*A005408(2*n)` -/
def P5313024933866153972.Spec : Prop :=
  ∀ n, P5313024933866153972.a n = A110257 (n + 1)

end A110257

/-!
# A110259: Numerators in the coefficients that form the even-indexed partial quotients of the continued fraction representation of the inverse tangent of 1/x.

The programs for A110259, there is no canonical definition to state claims against.
-/

/-! ## A110259.P16464188443159296506

`A110255(2*(n+1))`
-/

namespace A110259.P16464188443159296506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110255 (2 * (n + 1))

end

end A110259.P16464188443159296506

/-! ## A110259.P15888222365228150384

`A110255(A103517(n))+A000038(n)`
-/

namespace A110259.P15888222365228150384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110255 (A103517 n).toNat + A000038 n

end

end A110259.P15888222365228150384

/-!
# A110260: Denominators in the coefficients that form the even-indexed partial quotients of the continued fraction representation of the inverse tangent of 1/x.

The programs for A110260, there is no canonical definition to state claims against.
-/

/-! ## A110260.P2672196722095063995

`A095175(2*(1+n))`
-/

namespace A110260.P2672196722095063995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095175 (2 * (1 + n))

end

end A110260.P2672196722095063995

/-!
# A110262: Where records occur in A110261.

The programs for A110262, there is no canonical definition to state claims against.
-/

/-! ## A110262.P12794377073633368641

`∑[gcd(2, Δ[A202651(n+1)])]`
-/

namespace A110262.P12794377073633368641
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202651 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (f2 (n + 1) - f2 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110262.P12794377073633368641

/-! ## A110262.P2848443358261286962

`filter[A106744(n+2), A354034(#)]`
-/

namespace A110262.P2848443358261286962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106744 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354034 (f1 j).toNat = 1) n)

end

end A110262.P2848443358261286962

/-! ## A110262.P15882545069339757919

`∪[record[A360005(n+2)], A016754(n)]`
-/

namespace A110262.P15882545069339757919
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360005 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A110262.P15882545069339757919

/-! ## A110262.P5788717505953174731

`∪[record[A360457(n+1)], A339842(n+1)]`
-/

namespace A110262.P5788717505953174731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360457 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339842 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A110262.P5788717505953174731

/-! ## A110262.P2207869972073260487

`∪[record[A360005(n+2)], A357636(n+1)]`
-/

namespace A110262.P2207869972073260487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360005 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357636 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A110262.P2207869972073260487

/-!
# A110263: Record values in A110261.

The programs for A110263, there is no canonical definition to state claims against.
-/

/-! ## A110263.P11274543532575244240

`record[A110261(n+1)]`
-/

namespace A110263.P11274543532575244240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110261 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110263.P11274543532575244240

/-! ## A110263.P17476409997264263106

`A110261(A110262(n+1))`
-/

namespace A110263.P17476409997264263106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110261 (A110262 (n + 1)).toNat

end

end A110263.P17476409997264263106

/-!
# A110266: Number of blocks of ON cells in n-th row of triangle generated by Wolfram's "Rule 30".

The programs for A110266, there is no canonical definition to state claims against.
-/

/-! ## A110266.P11393008263933388696

`ceil(A226482(n)/2)`
-/

namespace A110266.P11393008263933388696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A226482 n : ℚ) / 2⌉

end

end A110266.P11393008263933388696

/-! ## A110266.P10354425708638853409

`A000463(A226482(n))`
-/

namespace A110266.P10354425708638853409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A226482 n).toNat

end

end A110266.P10354425708638853409

/-! ## A110266.P13939175382765714931

`A001281(A226482(n)+1)`
-/

namespace A110266.P13939175382765714931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A226482 n + 1).toNat

end

end A110266.P13939175382765714931

/-! ## A110266.P9705025224706497810

`A004525(A226482(n)+1)`
-/

namespace A110266.P9705025224706497810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A226482 n + 1).toNat

end

end A110266.P9705025224706497810

/-! ## A110266.P2863185617396855019

`A004526(A226482(n)+1)`
-/

namespace A110266.P2863185617396855019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A226482 n + 1).toNat

end

end A110266.P2863185617396855019

/-! ## A110266.P10062764392740144066

`A026741(A226482(n)+1)`
-/

namespace A110266.P10062764392740144066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A226482 n + 1).toNat

end

end A110266.P10062764392740144066

/-! ## A110266.P14242424514218187703

`A032742(A226482(n)+1)`
-/

namespace A110266.P14242424514218187703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A226482 n + 1).toNat

end

end A110266.P14242424514218187703

/-! ## A110266.P14933271248751481678

`A004524(A226482(n)+2)`
-/

namespace A110266.P14933271248751481678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A226482 n + 2).toNat

end

end A110266.P14933271248751481678

/-! ## A110266.P2792616220907615376

`A328105(n)-A070952(n)`
-/

namespace A110266.P2792616220907615376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328105 n - A070952 n

end

end A110266.P2792616220907615376

/-! ## A110266.P7471283181235665624

`A002265(2*(A226482(n)+1))`
-/

namespace A110266.P7471283181235665624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (2 * (A226482 n + 1)).toNat

end

end A110266.P7471283181235665624

/-! ## A110266.P6590810162274614432

`A002265(lcm(2, A226482(n)))+1`
-/

namespace A110266.P6590810162274614432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 (Int.lcm 2 (A226482 n)) + 1

end

end A110266.P6590810162274614432

/-! ## A110266.P6399242570886145824

`A008619(A226482(n)%∑[A008619(n)])`
-/

namespace A110266.P6399242570886145824
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (Int.tmod (A226482 n) (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A110266.P6399242570886145824

/-! ## A110266.P11430870758651824595

`A226482(n)-A001281(A226482(n)-1)`
-/

namespace A110266.P11430870758651824595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226482 n - A001281 (A226482 n - 1).toNat

end

end A110266.P11430870758651824595

/-! ## A110266.P6374181229434283773

`A226482(n)-A004525(A226482(n)-1)`
-/

namespace A110266.P6374181229434283773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226482 n - A004525 (A226482 n - 1).toNat

end

end A110266.P6374181229434283773

/-! ## A110266.P6027578592754794987

`A226482(n)-A004526(A226482(n)-1)`
-/

namespace A110266.P6027578592754794987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226482 n - A004526 (A226482 n - 1).toNat

end

end A110266.P6027578592754794987

/-! ## A110266.P15022205632806163661

`A226482(n)-A026741(A226482(n)-1)`
-/

namespace A110266.P15022205632806163661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226482 n - A026741 (A226482 n - 1).toNat

end

end A110266.P15022205632806163661

/-! ## A110266.P1065193290836629158

`A226482(n)-A002265(2*A226482(n))`
-/

namespace A110266.P1065193290836629158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226482 n - A002265 (2 * A226482 n).toNat

end

end A110266.P1065193290836629158

/-!
# A110267: Total number of black cells at the first n generations of a single black cell following Wolfram's Rule 30 cellular automaton.

The programs for A110267, there is no canonical definition to state claims against.
-/

/-! ## A110267.P6524622615638437811

`∑[A070952(n)]`
-/

namespace A110267.P6524622615638437811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070952 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110267.P6524622615638437811

/-! ## A110267.P11385125441964314304

`∑[∑[A151929(n)]]`
-/

namespace A110267.P11385125441964314304
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151929 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110267.P11385125441964314304

/-! ## A110267.P18151314236821494399

`∑[n+A246024(n)]`
-/

namespace A110267.P18151314236821494399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + A246024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110267.P18151314236821494399

/-! ## A110267.P8232249376009419859

`(n+1)²-A265224(n)`
-/

namespace A110267.P8232249376009419859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A265224 n

end

end A110267.P8232249376009419859

/-! ## A110267.P1650207403271649933

`∑[Δ[n²]-A070951(n)]`
-/

namespace A110267.P1650207403271649933
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) - A070951 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110267.P1650207403271649933

/-! ## A110267.P17407689421995595611

`A265704(n)+A070952(n)`
-/

namespace A110267.P17407689421995595611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265704 n + A070952 n

end

end A110267.P17407689421995595611

/-! ## A110267.P12172746291165039009

`A265704(1+n)`
-/

namespace A110267.P12172746291165039009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265704 (1 + n)

end

end A110267.P12172746291165039009

/-! ## A110267.P5195873521224723986

`∑[A265703(n+1)]`
-/

namespace A110267.P5195873521224723986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265703 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110267.P5195873521224723986

/-! ## A110267.P8656070667545806861

`record[A265704(abs(1-n))]`
-/

namespace A110267.P8656070667545806861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265704 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110267.P8656070667545806861

/-! ## A110267.P11723209904901228031

`(n+2)²-A265702(n+1)`
-/

namespace A110267.P11723209904901228031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 2 : ℤ) - A265702 (n + 1)

end

end A110267.P11723209904901228031

/-! ## A110267.P11129135293874771821

`∑[∑[A265701(n)+2-A265701(n+1)]]`
-/

namespace A110267.P11129135293874771821
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265701 n + (2 - A265701 (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110267.P11129135293874771821

/-! ## A110267.P12773564944023812787

`∩[A265704(n), A337843(n)]`
-/

namespace A110267.P12773564944023812787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265704 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337843 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110267.P12773564944023812787

/-!
# A110268: Consider the sequence A110566: lcm{1,2,...,n}/denominator of harmonic number H(n). a(n) is the factor that is changed going from A110566(n) to A110566(n+1).

The programs for A110268, there is no canonical definition to state claims against.
-/

/-! ## A110268.P10471619126629597439

`gcd(n+2, A000265(A144405(n)))`
-/

namespace A110268.P10471619126629597439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 2 : ℤ) (A000265 (A144405 n).toNat)

end

end A110268.P10471619126629597439

/-! ## A110268.P9032855451345530424

`gcd(A017077(n), A050985(A013620(n)))`
-/

namespace A110268.P9032855451345530424
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A017077 n) (A050985 (A013620 n).toNat)

end

end A110268.P9032855451345530424

/-! ## A110268.P11559647110981124580

`gcd(A000265(A144405(n)), A033562(n))`
-/

namespace A110268.P11559647110981124580
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000265 (A144405 n).toNat) (A033562 n)

end

end A110268.P11559647110981124580

/-! ## A110268.P4580910029824889512

`gcd(A087999(A033562(n)), A098825(n))`
-/

namespace A110268.P4580910029824889512
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A087999 (A033562 n).toNat) (A098825 n)

end

end A110268.P4580910029824889512

/-! ## A110268.P4485497451723539432

`gcd(A000265(n+2), A090640(A216500(2*n+1)))`
-/

namespace A110268.P4485497451723539432
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000265 (n + 2)) (A090640 (A216500 (2 * n + 1)).toNat)

end

end A110268.P4485497451723539432

/-!
# A110269: n mod 2 + n mod 3.

The programs for A110269, the canonical program `A110269.P615393015379082833` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110269 has offset 0).

The definition of A110269 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n%2+n%3` (program `A110269.P615393015379082833`, by `A110269.P615393015379082833.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110269.P615393015379082833

`n%2+n%3`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110269

/-- `n%2+n%3` -/
def P615393015379082833.Spec : Prop :=
  ∀ n, (P615393015379082833.a n : ℤ) = A110269 n

theorem P615393015379082833.correct : P615393015379082833.Spec := by
  intro n
  simp only [A110269]

end A110269

/-!
# A110270: a(n) = (n mod 2)*(n mod 3).

The programs for A110270, the canonical program `A110270.P11763535897915015272` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110270 has offset 0).

The definition of A110270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n%2*n%3` (program `A110270.P11763535897915015272`, by `A110270.P11763535897915015272.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110270.P16720469174528326533

`n%(2+n%2)`
-/

namespace A110270.P16720469174528326533
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % (2 + n % 2)

end

end A110270.P16720469174528326533

namespace A110270

/-- `n%(2+n%2)` -/
def P16720469174528326533.Spec : Prop :=
  ∀ n, (P16720469174528326533.a n : ℤ) = A110270 n

end A110270

/-! ## A110270.P11763535897915015272

`n%2*n%3`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110270

/-- `n%2*n%3` -/
def P11763535897915015272.Spec : Prop :=
  ∀ n, (P11763535897915015272.a n : ℤ) = A110270 n

theorem P11763535897915015272.correct : P11763535897915015272.Spec := by
  intro n
  simp only [A110270]

end A110270

/-!
# A110272: a(n) = Pell(n)^3.

The programs for A110272, the canonical program `A110272.P7122855858781354811` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110272 has offset 0).

The definition of A110272 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000129(n)^3` (program `A110272.P7122855858781354811`, by `A110272.P7122855858781354811.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110272.P11213270650939707387

`ogf((x-4x^2-x^3)/(1-12x-30x^2+12x^3+x^4))`
-/

namespace A110272.P11213270650939707387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -4, -1] [1, -12, -30, 12, 1] n

end

end A110272.P11213270650939707387

namespace A110272

/-- `ogf((x-4x^2-x^3)/(1-12x-30x^2+12x^3+x^4))` -/
def P11213270650939707387.Spec : Prop :=
  ∀ n, P11213270650939707387.a n = A110272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11213270650939707387.correct : P11213270650939707387.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110272] [A110272.P11213270650939707387.a, A110272.P7122855858781354811.a] [A000129, A000129.P3563729298025900801.a]

end A110272

/-! ## A110272.P3838697558234459766

`12*a(n-1)+30*a(n-2)-12*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=8, a(3)=125`
-/

namespace A110272.P3838697558234459766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 8, 125] fun n a =>
  12 * a (n - 1) + 30 * a (n - 2) - 12 * a (n - 3) - a (n - 4)

end

end A110272.P3838697558234459766

namespace A110272

/-- `12*a(n-1)+30*a(n-2)-12*a(n-3)-a(n-4)` -/
def P3838697558234459766.Spec : Prop :=
  ∀ n, P3838697558234459766.a n = A110272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3838697558234459766.correct : P3838697558234459766.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110272] [A110272.P3838697558234459766.a, A110272.P7122855858781354811.a] [A000129, A000129.P3563729298025900801.a]

end A110272

/-! ## A110272.P7122855858781354811

`A000129(n)^3`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110272

/-- `A000129(n)^3` -/
def P7122855858781354811.Spec : Prop :=
  ∀ n, P7122855858781354811.a n = A110272 n

theorem P7122855858781354811.correct : P7122855858781354811.Spec := by
  intro n
  simp only [A110272]

end A110272

/-! ## A110272.P10602374514396402139

`sqrt(A079291(n))^3`
-/

namespace A110272.P10602374514396402139
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A079291 n : ℝ) ^ 3

end

end A110272.P10602374514396402139

namespace A110272

/-- `sqrt(A079291(n))^3` -/
def P10602374514396402139.Spec : Prop :=
  ∀ n, P10602374514396402139.a n = (A110272 n : ℝ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10602374514396402139.correct : P10602374514396402139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110272] [A110272.P10602374514396402139.a, A110272.P7122855858781354811.a] [A000129, A000129.P3563729298025900801.a, A079291, A079291.P10024746228279506186.a]

end A110272

/-! ## A110272.P10026417734108033245

`Δ[A171842(n)]^3`
-/

namespace A110272.P10026417734108033245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3

end

end A110272.P10026417734108033245

namespace A110272

/-- `Δ[A171842(n)]^3` -/
def P10026417734108033245.Spec : Prop :=
  ∀ n, P10026417734108033245.a n = A110272 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10026417734108033245.correct : P10026417734108033245.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110272] [A110272.P10026417734108033245.f1, A110272.P10026417734108033245.a, A110272.P7122855858781354811.a] [A000129, A000129.P3563729298025900801.a, A171842, A171842.P6024485262244088132.a]

end A110272

/-! ## A110272.P9022060675666232547

`(A174191(n)-1)^3`
-/

namespace A110272.P9022060675666232547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A174191 n - 1) ^ 3

end

end A110272.P9022060675666232547

namespace A110272

/-- `(A174191(n)-1)^3` -/
def P9022060675666232547.Spec : Prop :=
  ∀ n, P9022060675666232547.a n = A110272 n

end A110272

/-!
# A110273: a(n) = Pell(n)^3 + Pell(n+1)^3.

The programs for A110273, the canonical program `A110273.P7757839742255130553` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110273 has offset 0).

The definition of A110273 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000129(n)^3+A000129(n+1)^3` (program `A110273.P7757839742255130553`, by `A110273.P7757839742255130553.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110273.P17641883033974422502

`ogf((1-3x-5x^2-x^3)/(1-12x-30x^2+12x^3+x^4))`
-/

namespace A110273.P17641883033974422502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, -5, -1] [1, -12, -30, 12, 1] n

end

end A110273.P17641883033974422502

namespace A110273

/-- `ogf((1-3x-5x^2-x^3)/(1-12x-30x^2+12x^3+x^4))` -/
def P17641883033974422502.Spec : Prop :=
  ∀ n, P17641883033974422502.a n = A110273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17641883033974422502.correct : P17641883033974422502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110273] [A110273.P17641883033974422502.a, A110273.P7757839742255130553.a] [A000129, A000129.P3563729298025900801.a]

end A110273

/-! ## A110273.P7757839742255130553

`A000129(n)^3+A000129(n+1)^3`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110273

/-- `A000129(n)^3+A000129(n+1)^3` -/
def P7757839742255130553.Spec : Prop :=
  ∀ n, P7757839742255130553.a n = A110273 n

theorem P7757839742255130553.correct : P7757839742255130553.Spec := by
  intro n
  simp only [A110273]

end A110273

/-! ## A110273.P1094856206194807705

`A110272(n)+Δ[A213688(n)]`
-/

namespace A110273.P1094856206194807705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213688 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110272 n + (f1 (n + 1) - f1 n)

end

end A110273.P1094856206194807705

namespace A110273

/-- `A110272(n)+Δ[A213688(n)]` -/
def P1094856206194807705.Spec : Prop :=
  ∀ n, P1094856206194807705.a n = A110273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1094856206194807705.correct : P1094856206194807705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110273] [A110273.P1094856206194807705.f1, A110273.P1094856206194807705.a, A110273.P7757839742255130553.a] [A000129, A000129.P3563729298025900801.a, A110272, A110272.P7122855858781354811.a, A213688, A213688.P9044865545698668478.a]

end A110273

/-! ## A110273.P11456877510493933020

`A110272(n+1)+A110272(n)`
-/

namespace A110273.P11456877510493933020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110272 (n + 1) + A110272 n

end

end A110273.P11456877510493933020

namespace A110273

/-- `A110272(n+1)+A110272(n)` -/
def P11456877510493933020.Spec : Prop :=
  ∀ n, P11456877510493933020.a n = A110273 n

/-- Found by the tactic `unfold_references`. -/
theorem P11456877510493933020.correct : P11456877510493933020.Spec := by
  intro n
  simp only [A110273, Nat.add_sub_cancel, A110273.P11456877510493933020.a, A110273.P7757839742255130553.a, A000129, A000129.P3563729298025900801.a, A110272, A110272.P7122855858781354811.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A110273

/-! ## A110273.P5569597754344121705

`Δ[A171842(n+1)]^3+Δ[A171842(n)]^3`
-/

namespace A110273.P5569597754344121705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171842 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 3 + (f2 (n + 1) - f2 n) ^ 3

end

end A110273.P5569597754344121705

namespace A110273

/-- `Δ[A171842(n+1)]^3+Δ[A171842(n)]^3` -/
def P5569597754344121705.Spec : Prop :=
  ∀ n, P5569597754344121705.a n = A110273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5569597754344121705.correct : P5569597754344121705.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110273] [A110273.P5569597754344121705.f1, A110273.P5569597754344121705.f2, A110273.P5569597754344121705.a, A110273.P7757839742255130553.a] [A000129, A000129.P3563729298025900801.a, A171842, A171842.P6024485262244088132.a]

end A110273

/-! ## A110273.P4360945393588057179

`(A114620(n)+A090390(n))*A078057(n)`
-/

namespace A110273.P4360945393588057179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A114620 n + A090390 n) * A078057 n

end

end A110273.P4360945393588057179

namespace A110273

/-- `(A114620(n)+A090390(n))*A078057(n)` -/
def P4360945393588057179.Spec : Prop :=
  ∀ n, P4360945393588057179.a n = A110273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4360945393588057179.correct : P4360945393588057179.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110273] [A110273.P4360945393588057179.a, A110273.P7757839742255130553.a] [A000129, A000129.P3563729298025900801.a, A078057, A078057.P11711622473166393026.a, A090390, A090390.P4279728042905661139.a, A114620, A114620.P13997147457107866865.a]

end A110273

/-! ## A110273.P13092804991241405391

`(A114620(n)+A090390(n))*Δ[A000129(n+1)]`
-/

namespace A110273.P13092804991241405391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A114620 n + A090390 n) * (f1 (n + 1) - f1 n)

end

end A110273.P13092804991241405391

namespace A110273

/-- `(A114620(n)+A090390(n))*Δ[A000129(n+1)]` -/
def P13092804991241405391.Spec : Prop :=
  ∀ n, P13092804991241405391.a n = A110273 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13092804991241405391.correct : P13092804991241405391.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110273] [A110273.P13092804991241405391.f1, A110273.P13092804991241405391.a, A110273.P7757839742255130553.a] [A000129, A000129.P3563729298025900801.a, A090390, A090390.P4279728042905661139.a, A114620, A114620.P13997147457107866865.a]

end A110273

/-!
# A110274: Expansion of (-16-7*x+6*x^2+28*x^3+8*x^4) / ((x-1)*(x^2+x+1)*(4*x^2-8*x+1)).

The programs for A110274, the canonical program `A110274.P17452519455199299794` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110274 has offset 0).

The definition of A110274 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((16+7x-6x^2-28x^3-8x^4)/(1-8x+4x^2-x^3+8x^4-4x^5))` (program `A110274.P17452519455199299794`, by `A110274.P17452519455199299794.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110274.P17452519455199299794

`ogf((16+7x-6x^2-28x^3-8x^4)/(1-8x+4x^2-x^3+8x^4-4x^5))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110274

/-- `ogf((16+7x-6x^2-28x^3-8x^4)/(1-8x+4x^2-x^3+8x^4-4x^5))` -/
def P17452519455199299794.Spec : Prop :=
  ∀ n, P17452519455199299794.a n = A110274 n

theorem P17452519455199299794.correct : P17452519455199299794.Spec := by
  intro n
  simp only [A110274]

end A110274

/-!
# A110275: Expansion of (48-39*x-10*x^2-36*x^3+40*x^4)/((1-x)*(4*x^2-8*x+1)*(x^2+x+1)).

The programs for A110275, the canonical program `A110275.P8877337128864434801` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110275 has offset 0).

The definition of A110275 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((48-39x-10x^2-36x^3+40x^4)/(1-8x+4x^2-x^3+8x^4-4x^5))` (program `A110275.P8877337128864434801`, by `A110275.P8877337128864434801.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110275.P8877337128864434801

`ogf((48-39x-10x^2-36x^3+40x^4)/(1-8x+4x^2-x^3+8x^4-4x^5))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110275

/-- `ogf((48-39x-10x^2-36x^3+40x^4)/(1-8x+4x^2-x^3+8x^4-4x^5))` -/
def P8877337128864434801.Spec : Prop :=
  ∀ n, P8877337128864434801.a n = A110275 n

theorem P8877337128864434801.correct : P8877337128864434801.Spec := by
  intro n
  simp only [A110275]

end A110275

/-!
# A110276: Convolution of large Schroeder numbers and central binomial coefficients.

The programs for A110276, the canonical program `A110276.P10016067446142762585` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110276 has offset 0).

The definition of A110276 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110276.P10016067446142762585

`∑{#}[n, A000984(#)*A006318(n-#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A110276

/-- `∑{#}[n, A000984(#)*A006318(n-#)]` -/
def P10016067446142762585.Spec : Prop :=
  ∀ n, P10016067446142762585.a n = A110276 n

theorem P10016067446142762585.correct : P10016067446142762585.Spec := by
  intro n
  simp only [A110276]

end A110276

/-! ## A110276.P7847907198882053528

`A026891(2*n+1)+A001791(n)`
-/

namespace A110276.P7847907198882053528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026891 (2 * n + 1) + A001791 n

end

end A110276.P7847907198882053528

namespace A110276

/-- `A026891(2*n+1)+A001791(n)` -/
def P7847907198882053528.Spec : Prop :=
  ∀ n, P7847907198882053528.a n = A110276 n

end A110276

/-!
# A110277: Values of n such that the perfect deficiency (A109883) of n is a square.

The programs for A110277, there is no canonical definition to state claims against.
-/

/-! ## A110277.P16096617012202618027

`eq[A186028(n), A333381(A005599(n))]`
-/

namespace A110277.P16096617012202618027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186028 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 (A005599 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A110277.P16096617012202618027

/-! ## A110277.P12394598218241396777

`record[A071514(A071514(n+1)+A032741(n))]`
-/

namespace A110277.P12394598218241396777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071514 (A071514 (n + 1) + A032741 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110277.P12394598218241396777

/-!
# A110278: Values of n such that the perfect deficiency (A109883) of n and n+1 are both squares.

The programs for A110278, there is no canonical definition to state claims against.
-/

/-! ## A110278.P2070945291238377203

`A215818(A197462(n+1))+n`
-/

namespace A110278.P2070945291238377203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215818 (A197462 (n + 1)).toNat + (n : ℤ)

end

end A110278.P2070945291238377203

/-! ## A110278.P4231539352872726472

`A287793(A025547(n+1))+n²`
-/

namespace A110278.P4231539352872726472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287793 (A025547 (n + 1)).toNat + (n ^ 2 : ℤ)

end

end A110278.P4231539352872726472

/-!
# A110281: A floretion-generated sequence calculated using the same rules given for A108618 with initial seed x = + .5'i + .5'ii' + .5'ij' + .5'ik'; version: "basei".

The programs for A110281, there is no canonical definition to state claims against.
-/

/-! ## A110281.P10697900119889364815

`∑[A110280(n)-∑[A110283(n)]]`
-/

namespace A110281.P10697900119889364815
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110283 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110280 n - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110281.P10697900119889364815

/-! ## A110281.P2879731199421103050

`(A110283(n+1)-A110280(n+1))/2`
-/

namespace A110281.P2879731199421103050
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110283 (n + 1) - A110280 (n + 1) : ℚ) / 2

end

end A110281.P2879731199421103050

/-!
# A110283: A floretion-generated sequence calculated using the same rules given for A108618 with initial seed x = + .5'i + .5'ii' + .5'ij' + .5'ik'; version: "ibasei".

The programs for A110283, there is no canonical definition to state claims against.
-/

/-! ## A110283.P7507767620671250069

`Δ[A110280(n)+Δ[A110281(n)]]`
-/

namespace A110283.P7507767620671250069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110281 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110280 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110283.P7507767620671250069

/-!
# A110284: Squares of the form 4p - 3, where p is a prime.

The programs for A110284, there is no canonical definition to state claims against.
-/

/-! ## A110284.P1609777704584931071

`4*A002383(n+1)-3`
-/

namespace A110284.P1609777704584931071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A002383 (n + 1) - 3

end

end A110284.P1609777704584931071

/-! ## A110284.P6944914670742928126

`A088503(1+n)²`
-/

namespace A110284.P6944914670742928126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088503 (1 + n) ^ 2

end

end A110284.P6944914670742928126

/-! ## A110284.P5201538015677837703

`A088503(n+1)^2`
-/

namespace A110284.P5201538015677837703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088503 (n + 1) ^ 2

end

end A110284.P5201538015677837703

/-! ## A110284.P13850235382788096023

`2*A107317(1+n)-3`
-/

namespace A110284.P13850235382788096023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A107317 (1 + n) - 3

end

end A110284.P13850235382788096023

/-! ## A110284.P17747456535483485680

`(2*A002384(n+1)+1)²`
-/

namespace A110284.P17747456535483485680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A002384 (n + 1) + 1) ^ 2

end

end A110284.P17747456535483485680

/-! ## A110284.P12833566567424878552

`(1-2*A055494(n+1))²`
-/

namespace A110284.P12833566567424878552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - 2 * A055494 (n + 1)) ^ 2

end

end A110284.P12833566567424878552

/-! ## A110284.P18370519755925375896

`(A055494(n+1)+A002384(n+1))²`
-/

namespace A110284.P18370519755925375896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A055494 (n + 1) + A002384 (n + 1)) ^ 2

end

end A110284.P18370519755925375896

/-! ## A110284.P39741165352192116

`(1-(A089358(n+1)+A002384(n+1)))²`
-/

namespace A110284.P39741165352192116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (A089358 (n + 1) + A002384 (n + 1))) ^ 2

end

end A110284.P39741165352192116

/-! ## A110284.P14277614778683388398

`(2-(A089358(n+1)+A055494(n+1)))²`
-/

namespace A110284.P14277614778683388398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (A089358 (n + 1) + A055494 (n + 1))) ^ 2

end

end A110284.P14277614778683388398

/-! ## A110284.P15107651984221155452

`A088503(A008619(2*n+1))*A088503(n+1)`
-/

namespace A110284.P15107651984221155452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088503 (A008619 (2 * n + 1)).toNat * A088503 (n + 1)

end

end A110284.P15107651984221155452

/-! ## A110284.P11186676642032120609

`A016754(A002384(n+1))`
-/

namespace A110284.P11186676642032120609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016754 (A002384 (n + 1)).toNat

end

end A110284.P11186676642032120609

/-! ## A110284.P8403608838189007469

`A004273(A055494(n+1))²`
-/

namespace A110284.P8403608838189007469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A055494 (n + 1)).toNat ^ 2

end

end A110284.P8403608838189007469

/-! ## A110284.P13355696568487442257

`A005408(floor(sqrt(A002383(n+1))))²`
-/

namespace A110284.P13355696568487442257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (Int.sqrt (A002383 (n + 1))).toNat ^ 2

end

end A110284.P13355696568487442257

/-! ## A110284.P14917491233567460434

`A004274(A089358(n+1))²`
-/

namespace A110284.P14917491233567460434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (A089358 (n + 1)).toNat ^ 2

end

end A110284.P14917491233567460434

/-! ## A110284.P5425377938075638790

`A000290(A088503(n+1))`
-/

namespace A110284.P5425377938075638790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A088503 (n + 1)).toNat

end

end A110284.P5425377938075638790

/-! ## A110284.P6445336835217400554

`A020725(2*A002384(n+1))²`
-/

namespace A110284.P6445336835217400554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (2 * A002384 (n + 1)).toNat ^ 2

end

end A110284.P6445336835217400554

/-! ## A110284.P3898481166441855676

`A023443(2*A055494(n+1))²`
-/

namespace A110284.P3898481166441855676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (2 * A055494 (n + 1)).toNat ^ 2

end

end A110284.P3898481166441855676

/-! ## A110284.P680839061282508460

`A023445(2*A089358(n+1))²`
-/

namespace A110284.P680839061282508460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (2 * A089358 (n + 1)).toNat ^ 2

end

end A110284.P680839061282508460

/-!
# A110286: a(n) = 15*2^n.

The programs for A110286, the canonical program `A110286.P7755220645129352326` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110286 has offset 0).

The definition of A110286 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `15*2^n` (program `A110286.P7755220645129352326`, by `A110286.P7755220645129352326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110286.P7755220645129352326

`15*2^n`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110286

/-- `15*2^n` -/
def P7755220645129352326.Spec : Prop :=
  ∀ n, (P7755220645129352326.a n : ℤ) = A110286 n

theorem P7755220645129352326.correct : P7755220645129352326.Spec := by
  intro n
  simp only [A110286]

end A110286

/-!
# A110287: a(n) = 17*2^n.

The programs for A110287, the canonical program `A110287.P14797459151793831721` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110287 has offset 0).

The definition of A110287 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `17*2^n` (program `A110287.P14797459151793831721`, by `A110287.P14797459151793831721.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110287.P14797459151793831721

`17*2^n`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110287

/-- `17*2^n` -/
def P14797459151793831721.Spec : Prop :=
  ∀ n, (P14797459151793831721.a n : ℤ) = A110287 n

theorem P14797459151793831721.correct : P14797459151793831721.Spec := by
  intro n
  simp only [A110287]

end A110287

/-!
# A110288: a(n) = 19*2^n.

The programs for A110288, the canonical program `A110288.P884682549947402713` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110288 has offset 0).

The definition of A110288 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `19*2^n` (program `A110288.P884682549947402713`, by `A110288.P884682549947402713.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110288.P884682549947402713

`19*2^n`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110288

/-- `19*2^n` -/
def P884682549947402713.Spec : Prop :=
  ∀ n, (P884682549947402713.a n : ℤ) = A110288 n

theorem P884682549947402713.correct : P884682549947402713.Spec := by
  intro n
  simp only [A110288]

end A110288

/-!
# A110289: 7-almost primes p*q*r*s*t*u*v relatively prime to p+q+r+s+t+u+v.

The programs for A110289, there is no canonical definition to state claims against.
-/

/-! ## A110289.P12277573413477187907

`record[A082344(A046308(4+n))]`
-/

namespace A110289.P12277573413477187907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082344 (A046308 (4 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110289.P12277573413477187907

/-!
# A110290: 7-almost primes p*q*r*s*t*u*v not relatively prime to p+q+r+s+t+u+v.

The programs for A110290, there is no canonical definition to state claims against.
-/

/-! ## A110290.P16026779274590613094

`∩[A046308(n+1), A370354(n+1)]`
-/

namespace A110290.P16026779274590613094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046308 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370354 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A110290.P16026779274590613094

/-! ## A110290.P8043635313693565962

`8*A110228(A032555(n+1))`
-/

namespace A110290.P8043635313693565962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A110228 (A032555 (n + 1)).toNat

end

end A110290.P8043635313693565962

/-! ## A110290.P15408489693981339231

`8*A110228(A110370(n+1))`
-/

namespace A110290.P15408489693981339231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A110228 (A110370 (n + 1)).toNat

end

end A110290.P15408489693981339231

/-! ## A110290.P16318654311934170201

`A040071(A061134(n+1))*A110228(n+1)`
-/

namespace A110290.P16318654311934170201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040071 (A061134 (n + 1)).toNat * A110228 (n + 1)

end

end A110290.P16318654311934170201

/-! ## A110290.P404838134891175870

`A094326(A272183(3*n+4))*A110228(n+1)`
-/

namespace A110290.P404838134891175870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094326 (A272183 (3 * n + 4)).toNat * A110228 (n + 1)

end

end A110290.P404838134891175870

/-!
# A110291: Riordan array (1/(1-x), x*(1+2*x)).

The programs for A110291, the canonical program `A110291.P2668899627120796018` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110291 has offset 0).

The definition of A110291 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110291.P6145171813002170299

`or(1, 2*T(n-2,k-1)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A110291.P6145171813002170299
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (2 * SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n)

end

end A110291.P6145171813002170299

namespace A110291

/-- `or(1, 2*T(n-2,k-1)+T(n-1,k-1))` -/
def P6145171813002170299.Spec : Prop :=
  ∀ n, (P6145171813002170299.a n : ℤ) = A110291 n

end A110291

/-! ## A110291.P4821529142456286927

`char[∑[n]]+T(n-1,k-1)+2*T(n-2,k-1)` with `a(0)=1`
-/

namespace A110291.P4821529142456286927
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (if ∃ j, f1 j = n then 1 else 0) + (SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp2Left a n)

end

end A110291.P4821529142456286927

namespace A110291

/-- `char[∑[n]]+T(n-1,k-1)+2*T(n-2,k-1)` -/
def P4821529142456286927.Spec : Prop :=
  ∀ n, (P4821529142456286927.a n : ℤ) = A110291 n

end A110291

/-! ## A110291.P4604728247191556408

`floor(1/(1+T(n-1,k-1)+2*T(n-2,k-1)))+T(n-1,k-1)+2*T(n-2,k-1)` with `a(0)=1`
-/

namespace A110291.P4604728247191556408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊1 / (1 + SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp2Left a n : ℚ)⌋ + SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp2Left a n

end

end A110291.P4604728247191556408

namespace A110291

/-- `floor(1/(1+T(n-1,k-1)+2*T(n-2,k-1)))+T(n-1,k-1)+2*T(n-2,k-1)` -/
def P4604728247191556408.Spec : Prop :=
  ∀ n, P4604728247191556408.a n = A110291 n

end A110291

/-! ## A110291.P2668899627120796018

`T(n-2,k-1)+T(n-1,k-1)+T(n-1,k)-2*T(row(n)-3, col(n)-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110291

/-- `T(n-2,k-1)+T(n-1,k-1)+T(n-1,k)-2*T(row(n)-3, col(n)-1)` -/
def P2668899627120796018.Spec : Prop :=
  ∀ n, P2668899627120796018.a n = A110291 n

theorem P2668899627120796018.correct : P2668899627120796018.Spec := by
  intro n
  simp only [A110291]

end A110291

/-! ## A110291.P19705956548058803

`A113953(n)+T(n-1,k)` with `a(0)=1`
-/

namespace A110291.P19705956548058803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A113953 n + SequenceMachineLib.triUp a n

end

end A110291.P19705956548058803

namespace A110291

/-- `A113953(n)+T(n-1,k)` -/
def P19705956548058803.Spec : Prop :=
  ∀ n, P19705956548058803.a n = A110291 n

end A110291

/-! ## A110291.P3204652600949415998

`A010054(n)+T(n-1,k-1)+2*T(n-2,k-1)` with `a(0)=1`
-/

namespace A110291.P3204652600949415998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A010054 n + SequenceMachineLib.triUpLeft a n + 2 * SequenceMachineLib.triUp2Left a n

end

end A110291.P3204652600949415998

namespace A110291

/-- `A010054(n)+T(n-1,k-1)+2*T(n-2,k-1)` -/
def P3204652600949415998.Spec : Prop :=
  ∀ n, P3204652600949415998.a n = A110291 n

end A110291

/-!
# A110292: Riordan array (1-u, u) where u=(-1 + sqrt(1+8*x))/4.

The programs for A110292, the canonical program `A110292.P9374144780505500195` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110292 has offset 0).

The definition of A110292 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6671 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A110292.P9374144780505500195

`Δ[-(A099039(n)*A130321(n))]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A110292

/-- `Δ[-(A099039(n)*A130321(n))]` -/
def P9374144780505500195.Spec : Prop :=
  ∀ n, P9374144780505500195.a n = A110292 n

theorem P9374144780505500195.correct : P9374144780505500195.Spec := by
  intro n
  simp only [A110292]

end A110292

/-! ## A110292.P6662026815340053101

`Δ[-(A057728(n+1)*A099039(n))]`
-/

namespace A110292.P6662026815340053101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A057728 (n + 1) * A099039 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110292.P6662026815340053101

namespace A110292

/-- `Δ[-(A057728(n+1)*A099039(n))]` -/
def P6662026815340053101.Spec : Prop :=
  ∀ n, P6662026815340053101.a n = A110292 n

end A110292

/-! ## A110292.P17451837754131347212

`(A110510(1+n)+A110510(n))*A097807(n)`
-/

namespace A110292.P17451837754131347212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A110510 (1 + n) + A110510 n) * A097807 n

end

end A110292.P17451837754131347212

namespace A110292

/-- `(A110510(1+n)+A110510(n))*A097807(n)` -/
def P17451837754131347212.Spec : Prop :=
  ∀ n, P17451837754131347212.a n = A110292 n

end A110292

/-!
# A110293: a(2*n) = A001570(n), a(2*n+1) = A011943(n+1).

The programs for A110293, the canonical program `A110293.P11445818463521899774` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110293 has offset 0).

The definition of A110293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110293.P13066864005012883009

`ogf((1+7x-x^2-x^3)/(1-14x^2+x^4))`
-/

namespace A110293.P13066864005012883009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, -1, -1] [1, 0, -14, 0, 1] n

end

end A110293.P13066864005012883009

namespace A110293

/-- `ogf((1+7x-x^2-x^3)/(1-14x^2+x^4))` -/
def P13066864005012883009.Spec : Prop :=
  ∀ n, P13066864005012883009.a n = A110293 n

/-- Found by the tactic `generating_function`. -/
theorem P13066864005012883009.correct : P13066864005012883009.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110293, Nat.add_sub_cancel, A110293.P13066864005012883009.a, A110293.P11445818463521899774.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A110293

/-! ## A110293.P11445818463521899774

`14*a(n-2)-a(n-4)` with `a(0)=1, a(1)=7, a(2)=13, a(3)=97`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110293

/-- `14*a(n-2)-a(n-4)` -/
def P11445818463521899774.Spec : Prop :=
  ∀ n, P11445818463521899774.a n = A110293 n

theorem P11445818463521899774.correct : P11445818463521899774.Spec := by
  intro n
  simp only [A110293]

end A110293

/-! ## A110293.P6523628790978154370

`Δ[A254710(1+n)]`
-/

namespace A110293.P6523628790978154370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254710 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A110293.P6523628790978154370

namespace A110293

/-- `Δ[A254710(1+n)]` -/
def P6523628790978154370.Spec : Prop :=
  ∀ n, P6523628790978154370.a n = A110293 n

end A110293

/-! ## A110293.P1753294361931536410

`Δ[A001571(n)]/gcd(2, n)`
-/

namespace A110293.P1753294361931536410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001571 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (Nat.gcd 2 n : ℚ)

end

end A110293.P1753294361931536410

namespace A110293

/-- `Δ[A001571(n)]/gcd(2, n)` -/
def P1753294361931536410.Spec : Prop :=
  ∀ n, P1753294361931536410.a n = (A110293 n : ℚ)

end A110293

/-! ## A110293.P1538840811862659969

`lcm(2, A001075(n+1))/2`
-/

namespace A110293.P1538840811862659969
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A001075 (n + 1)) : ℚ) / 2

end

end A110293.P1538840811862659969

namespace A110293

/-- `lcm(2, A001075(n+1))/2` -/
def P1538840811862659969.Spec : Prop :=
  ∀ n, P1538840811862659969.a n = (A110293 n : ℚ)

end A110293

/-! ## A110293.P18052467929449821619

`A097948(n)+floor((sqrt(3)+2)*a(n-1))` with `a(0)=1`
-/

namespace A110293.P18052467929449821619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A097948 n + ⌊(Real.sqrt (3 : ℝ) + 2) * (a (n - 1) : ℝ)⌋

end

end A110293.P18052467929449821619

namespace A110293

/-- `A097948(n)+floor((sqrt(3)+2)*a(n-1))` -/
def P18052467929449821619.Spec : Prop :=
  ∀ n, P18052467929449821619.a n = A110293 n

end A110293

/-! ## A110293.P13210373610638419502

`A173299(A103517(n))`
-/

namespace A110293.P13210373610638419502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173299 (A103517 n).toNat

end

end A110293.P13210373610638419502

namespace A110293

/-- `A173299(A103517(n))` -/
def P13210373610638419502.Spec : Prop :=
  ∀ n, P13210373610638419502.a n = A110293 n

end A110293

/-! ## A110293.P4344844194532494297

`Δ[A001571(n)]/A000034(n+1)`
-/

namespace A110293.P4344844194532494297
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001571 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A110293.P4344844194532494297

namespace A110293

/-- `Δ[A001571(n)]/A000034(n+1)` -/
def P4344844194532494297.Spec : Prop :=
  ∀ n, P4344844194532494297.a n = (A110293 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4344844194532494297.correct : P4344844194532494297.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A110293] [A110293.P4344844194532494297.f1, A110293.P4344844194532494297.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A001571, A001571.P17712931005654912009.a]

end A110293

/-! ## A110293.P11290980950119641999

`Δ[A102871(n)]/A000034(n+1)`
-/

namespace A110293.P11290980950119641999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A000034 (n + 1) : ℚ)

end

end A110293.P11290980950119641999

namespace A110293

/-- `Δ[A102871(n)]/A000034(n+1)` -/
def P11290980950119641999.Spec : Prop :=
  ∀ n, P11290980950119641999.a n = (A110293 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P11290980950119641999.correct : P11290980950119641999.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A110293] [A110293.P11290980950119641999.f1, A110293.P11290980950119641999.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A102871, A102871.P8703874535526848163.a]

end A110293

/-! ## A110293.P17636446954057527191

`Δ[A102871(n)]/A134451(n+2)`
-/

namespace A110293.P17636446954057527191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A134451 (n + 2) : ℚ)

end

end A110293.P17636446954057527191

namespace A110293

/-- `Δ[A102871(n)]/A134451(n+2)` -/
def P17636446954057527191.Spec : Prop :=
  ∀ n, P17636446954057527191.a n = (A110293 n : ℚ)

end A110293

/-! ## A110293.P12226385344683724424

`A000034(n)/2*Δ[A001571(n)]`
-/

namespace A110293.P12226385344683724424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001571 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A110293.P12226385344683724424

namespace A110293

/-- `A000034(n)/2*Δ[A001571(n)]` -/
def P12226385344683724424.Spec : Prop :=
  ∀ n, P12226385344683724424.a n = (A110293 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12226385344683724424.correct : P12226385344683724424.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110293] [A110293.P12226385344683724424.f1, A110293.P12226385344683724424.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A001571, A001571.P17712931005654912009.a]

end A110293

/-! ## A110293.P5312828536421608966

`A000034(n)/2*Δ[A102871(n)]`
-/

namespace A110293.P5312828536421608966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102871 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000034 n : ℚ) / 2 * (f1 (n + 1) - f1 n : ℚ)

end

end A110293.P5312828536421608966

namespace A110293

/-- `A000034(n)/2*Δ[A102871(n)]` -/
def P5312828536421608966.Spec : Prop :=
  ∀ n, P5312828536421608966.a n = (A110293 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5312828536421608966.correct : P5312828536421608966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110293] [A110293.P5312828536421608966.f1, A110293.P5312828536421608966.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A102871, A102871.P8703874535526848163.a]

end A110293

/-! ## A110293.P15291621714069650602

`A254710(n+2)-A254710(n+1)`
-/

namespace A110293.P15291621714069650602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254710 (n + 2) - A254710 (n + 1)

end

end A110293.P15291621714069650602

namespace A110293

/-- `A254710(n+2)-A254710(n+1)` -/
def P15291621714069650602.Spec : Prop :=
  ∀ n, P15291621714069650602.a n = A110293 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15291621714069650602.correct : P15291621714069650602.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110293] [A110293.P15291621714069650602.a, A110293.P11445818463521899774.a] [A254710, A254710.P11721759978177624269.a]

end A110293

/-! ## A110293.P10448385626384146047

`A001075(n+1)/A000034(n+1)`
-/

namespace A110293.P10448385626384146047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001075 (n + 1) : ℚ) / (A000034 (n + 1) : ℚ)

end

end A110293.P10448385626384146047

namespace A110293

/-- `A001075(n+1)/A000034(n+1)` -/
def P10448385626384146047.Spec : Prop :=
  ∀ n, P10448385626384146047.a n = (A110293 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P10448385626384146047.correct : P10448385626384146047.Spec := by
  sequence_tactic Tactics.window7_closers_references [A110293] [A110293.P10448385626384146047.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A001075, A001075.P11337327749206570882.a]

end A110293

/-! ## A110293.P2049877531695725610

`A001075(n+1)/A040001(n+2)`
-/

namespace A110293.P2049877531695725610
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001075 (n + 1) : ℚ) / (A040001 (n + 2) : ℚ)

end

end A110293.P2049877531695725610

namespace A110293

/-- `A001075(n+1)/A040001(n+2)` -/
def P2049877531695725610.Spec : Prop :=
  ∀ n, P2049877531695725610.a n = (A110293 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2049877531695725610.correct : P2049877531695725610.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A110293] [A110293.P2049877531695725610.a, A110293.P11445818463521899774.a] [A001075, A001075.P11337327749206570882.a, A040001, A040001.P3736219326973752799.a]

end A110293

/-! ## A110293.P7160231528932555883

`A001075(n+1)/(2-A000035(n))`
-/

namespace A110293.P7160231528932555883
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001075 (n + 1) : ℚ) / (2 - A000035 n : ℚ)

end

end A110293.P7160231528932555883

namespace A110293

/-- `A001075(n+1)/(2-A000035(n))` -/
def P7160231528932555883.Spec : Prop :=
  ∀ n, P7160231528932555883.a n = (A110293 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7160231528932555883.correct : P7160231528932555883.Spec := by
  sequence_tactic Tactics.window7_closers_references [A110293] [A110293.P7160231528932555883.a, A110293.P11445818463521899774.a] [A000035, A000035.P2023072528413494694.a, A001075, A001075.P11337327749206570882.a]

end A110293

/-! ## A110293.P13178080926122382168

`A259593(2*n)/A000034(n+1)`
-/

namespace A110293.P13178080926122382168
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259593 (2 * n) : ℚ) / (A000034 (n + 1) : ℚ)

end

end A110293.P13178080926122382168

namespace A110293

/-- `A259593(2*n)/A000034(n+1)` -/
def P13178080926122382168.Spec : Prop :=
  ∀ n, P13178080926122382168.a n = (A110293 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13178080926122382168.correct : P13178080926122382168.Spec := by
  sequence_tactic Tactics.window7_closers_references [A110293] [A110293.P13178080926122382168.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A259593, A259593.P18165950714788455209.a]

end A110293

/-! ## A110293.P12634543078596083353

`A001075(n+1)/Δ[A001651(n+2)]`
-/

namespace A110293.P12634543078596083353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001075 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A110293.P12634543078596083353

namespace A110293

/-- `A001075(n+1)/Δ[A001651(n+2)]` -/
def P12634543078596083353.Spec : Prop :=
  ∀ n, P12634543078596083353.a n = (A110293 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P12634543078596083353.correct : P12634543078596083353.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A110293] [A110293.P12634543078596083353.f1, A110293.P12634543078596083353.a, A110293.P11445818463521899774.a] [A001075, A001075.P11337327749206570882.a, A001651, A001651.P13723075172717705446.a]

end A110293

/-! ## A110293.P122598821518801315

`A001075(n+1)/(A000035(n+1)+1)`
-/

namespace A110293.P122598821518801315
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001075 (n + 1) : ℚ) / (A000035 (n + 1) + 1 : ℚ)

end

end A110293.P122598821518801315

namespace A110293

/-- `A001075(n+1)/(A000035(n+1)+1)` -/
def P122598821518801315.Spec : Prop :=
  ∀ n, P122598821518801315.a n = (A110293 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P122598821518801315.correct : P122598821518801315.Spec := by
  sequence_tactic Tactics.window7_closers_references [A110293] [A110293.P122598821518801315.a, A110293.P11445818463521899774.a] [A000035, A000035.P2023072528413494694.a, A001075, A001075.P11337327749206570882.a]

end A110293

/-! ## A110293.P13722252696641519740

`(A092184(n+1)+1)/A000034(n+1)`
-/

namespace A110293.P13722252696641519740
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092184 (n + 1) + 1 : ℚ) / (A000034 (n + 1) : ℚ)

end

end A110293.P13722252696641519740

namespace A110293

/-- `(A092184(n+1)+1)/A000034(n+1)` -/
def P13722252696641519740.Spec : Prop :=
  ∀ n, P13722252696641519740.a n = (A110293 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P13722252696641519740.correct : P13722252696641519740.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A110293] [A110293.P13722252696641519740.a, A110293.P11445818463521899774.a] [A000034, A000034.P10773112074177680709.a, A092184, A092184.P3874901060963972069.a]

end A110293

/-!
# A110294: a(2*n) = A028230(n), a(2*n+1) = -A067900(n+1).

The programs for A110294, the canonical program `A110294.P11122591786776270417` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110294 has offset 0).

The definition of A110294 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A110294.P15429896553994200888

`ogf((1-8x+x^2)/(1-14x^2+x^4))`
-/

namespace A110294.P15429896553994200888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8, 1] [1, 0, -14, 0, 1] n

end

end A110294.P15429896553994200888

namespace A110294

/-- `ogf((1-8x+x^2)/(1-14x^2+x^4))` -/
def P15429896553994200888.Spec : Prop :=
  ∀ n, P15429896553994200888.a n = A110294 n

/-- Found by the tactic `generating_function`. -/
theorem P15429896553994200888.correct : P15429896553994200888.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A110294, Nat.add_sub_cancel, A110294.P15429896553994200888.a, A110294.P11122591786776270417.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A110294

/-! ## A110294.P11122591786776270417

`14*a(n-2)-a(n-4)` with `a(0)=1, a(1)=-8, a(2)=15, a(3)=-112`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A110294

/-- `14*a(n-2)-a(n-4)` -/
def P11122591786776270417.Spec : Prop :=
  ∀ n, P11122591786776270417.a n = A110294 n

theorem P11122591786776270417.correct : P11122591786776270417.Spec := by
  intro n
  simp only [A110294]

end A110294

/-! ## A110294.P7455359676219234054

`(3*(-1)^n-1)*A001353(n+1)/2`
-/

namespace A110294.P7455359676219234054
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (-1) ^ n - 1) * A001353 (n + 1) : ℚ) / 2

end

end A110294.P7455359676219234054

namespace A110294

/-- `(3*(-1)^n-1)*A001353(n+1)/2` -/
def P7455359676219234054.Spec : Prop :=
  ∀ n, P7455359676219234054.a n = (A110294 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7455359676219234054.correct : P7455359676219234054.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110294] [A110294.P7455359676219234054.a, A110294.P11122591786776270417.a] [A001353, A001353.P13512861713370832559.a]

end A110294

/-! ## A110294.P4934699029306422022

`(1+n%2)*A125905(n)`
-/

namespace A110294.P4934699029306422022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + n % 2 : ℕ) : ℤ) * A125905 n

end

end A110294.P4934699029306422022

namespace A110294

/-- `(1+n%2)*A125905(n)` -/
def P4934699029306422022.Spec : Prop :=
  ∀ n, P4934699029306422022.a n = A110294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4934699029306422022.correct : P4934699029306422022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110294] [A110294.P4934699029306422022.a, A110294.P11122591786776270417.a] [A125905, A125905.P9792326582043427263.a]

end A110294

/-! ## A110294.P2914689922971231275

`A000034(n)*A125905(n)`
-/

namespace A110294.P2914689922971231275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A125905 n

end

end A110294.P2914689922971231275

namespace A110294

/-- `A000034(n)*A125905(n)` -/
def P2914689922971231275.Spec : Prop :=
  ∀ n, P2914689922971231275.a n = A110294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2914689922971231275.correct : P2914689922971231275.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110294] [A110294.P2914689922971231275.a, A110294.P11122591786776270417.a] [A000034, A000034.P10773112074177680709.a, A125905, A125905.P9792326582043427263.a]

end A110294

/-! ## A110294.P17888394113777611313

`(A000035(n)+1)*A125905(n)`
-/

namespace A110294.P17888394113777611313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A125905 n

end

end A110294.P17888394113777611313

namespace A110294

/-- `(A000035(n)+1)*A125905(n)` -/
def P17888394113777611313.Spec : Prop :=
  ∀ n, P17888394113777611313.a n = A110294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17888394113777611313.correct : P17888394113777611313.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110294] [A110294.P17888394113777611313.a, A110294.P11122591786776270417.a] [A000035, A000035.P2023072528413494694.a, A125905, A125905.P9792326582043427263.a]

end A110294

/-! ## A110294.P1611229639329772219

`(A010693(n)-1)*A125905(n)`
-/

namespace A110294.P1611229639329772219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A010693 n - 1) * A125905 n

end

end A110294.P1611229639329772219

namespace A110294

/-- `(A010693(n)-1)*A125905(n)` -/
def P1611229639329772219.Spec : Prop :=
  ∀ n, P1611229639329772219.a n = A110294 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1611229639329772219.correct : P1611229639329772219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A110294] [A110294.P1611229639329772219.a, A110294.P11122591786776270417.a] [A010693, A010693.P9719559114122647880.a, A125905, A125905.P9792326582043427263.a]

end A110294

/-! ## A110294.P4720967150443819079

`A001075(n)%3*A125905(n)`
-/

namespace A110294.P4720967150443819079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001075 n) 3 * A125905 n

end

end A110294.P4720967150443819079

namespace A110294

/-- `A001075(n)%3*A125905(n)` -/
def P4720967150443819079.Spec : Prop :=
  ∀ n, P4720967150443819079.a n = A110294 n

end A110294

/-! ## A110294.P8918576844548862540

`A001834(n)%3*A125905(n)`
-/

namespace A110294.P8918576844548862540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A001834 n) 3 * A125905 n

end

end A110294.P8918576844548862540

namespace A110294

/-- `A001834(n)%3*A125905(n)` -/
def P8918576844548862540.Spec : Prop :=
  ∀ n, P8918576844548862540.a n = A110294 n

end A110294

/-! ## A110294.P10627298356819244043

`val(A003500(n), 2)*A125905(n)`
-/

namespace A110294.P10627298356819244043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A003500 n).toNat 2 : ℤ) * A125905 n

end

end A110294.P10627298356819244043

namespace A110294

/-- `val(A003500(n), 2)*A125905(n)` -/
def P10627298356819244043.Spec : Prop :=
  ∀ n, P10627298356819244043.a n = A110294 n

end A110294

/-! ## A110294.P5170541454937727098

`(Δ[A008619(n)]+1)*A125905(n)`
-/

namespace A110294.P5170541454937727098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n + 1) * A125905 n

end

end A110294.P5170541454937727098

namespace A110294

/-- `(Δ[A008619(n)]+1)*A125905(n)` -/
def P5170541454937727098.Spec : Prop :=
  ∀ n, P5170541454937727098.a n = A110294 n

end A110294

/-! ## A110294.P2309365799082384209

`A125905(n)*A223142(Δ[A008619(n)])`
-/

namespace A110294.P2309365799082384209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125905 n * A223142 (f1 (n + 1) - f1 n).toNat

end

end A110294.P2309365799082384209

namespace A110294

/-- `A125905(n)*A223142(Δ[A008619(n)])` -/
def P2309365799082384209.Spec : Prop :=
  ∀ n, P2309365799082384209.a n = A110294 n

end A110294

/-! ## A110294.P9233900334793634791

`(A110657(2*n+1)-A110657(2*n))*A001353(n+1)`
-/

namespace A110294.P9233900334793634791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A110657 (2 * n + 1) - A110657 (2 * n)) * A001353 (n + 1)

end

end A110294.P9233900334793634791

namespace A110294

/-- `(A110657(2*n+1)-A110657(2*n))*A001353(n+1)` -/
def P9233900334793634791.Spec : Prop :=
  ∀ n, P9233900334793634791.a n = A110294 n

end A110294

/-! ## A110294.P3600108844693147827

`(A328579(A328579(n))+1)*A125905(n)/3`
-/

namespace A110294.P3600108844693147827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A328579 (A328579 n).toNat + 1) * A125905 n : ℚ) / 3

end

end A110294.P3600108844693147827

namespace A110294

/-- `(A328579(A328579(n))+1)*A125905(n)/3` -/
def P3600108844693147827.Spec : Prop :=
  ∀ n, P3600108844693147827.a n = (A110294 n : ℚ)

end A110294

/-! ## A110294.P5325919818822670027

`A058306((n+1)²)*A125905(n)`
-/

namespace A110294.P5325919818822670027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058306 ((n + 1) ^ 2) * A125905 n

end

end A110294.P5325919818822670027

namespace A110294

/-- `A058306((n+1)²)*A125905(n)` -/
def P5325919818822670027.Spec : Prop :=
  ∀ n, P5325919818822670027.a n = A110294 n

end A110294

/-!
# A110295: a(n) = 2^(n-1) * prime(n).

The programs for A110295, the canonical program `A110295.P17507591994782524109` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110295 has offset 1).

The definition of A110295 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n*A000040(n+1)` (program `A110295.P17507591994782524109`, by `A110295.P17507591994782524109.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110295.P6653660605356503184

`2*A239885(n+1)`
-/

namespace A110295.P6653660605356503184
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A239885 (n + 1)

end

end A110295.P6653660605356503184

namespace A110295

/-- `2*A239885(n+1)` -/
def P6653660605356503184.Spec : Prop :=
  ∀ n, P6653660605356503184.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P17507591994782524109

`2^n*A000040(n+1)`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110295

/-- `2^n*A000040(n+1)` -/
def P17507591994782524109.Spec : Prop :=
  ∀ n, P17507591994782524109.a n = A110295 (n + 1)

theorem P17507591994782524109.correct : P17507591994782524109.Spec := by
  intro n
  simp only [A110295, Nat.add_sub_cancel]

end A110295

/-! ## A110295.P3844287185897758211

`2^n*p?[comp[n²]]`
-/

namespace A110295.P3844287185897758211
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A110295.P3844287185897758211

namespace A110295

/-- `2^n*p?[comp[n²]]` -/
def P3844287185897758211.Spec : Prop :=
  ∀ n, (P3844287185897758211.a n : ℤ) = A110295 (n + 1)

end A110295

/-! ## A110295.P13466530991506524745

`2^n*record[∑{p}[n+2, #]]`
-/

namespace A110295.P13466530991506524745
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110295.P13466530991506524745

namespace A110295

/-- `2^n*record[∑{p}[n+2, #]]` -/
def P13466530991506524745.Spec : Prop :=
  ∀ n, (P13466530991506524745.a n : ℤ) = A110295 (n + 1)

end A110295

/-! ## A110295.P7075055175870642454

`2^n*Δ[A007504(n)]`
-/

namespace A110295.P7075055175870642454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * (f1 (n + 1) - f1 n)

end

end A110295.P7075055175870642454

namespace A110295

/-- `2^n*Δ[A007504(n)]` -/
def P7075055175870642454.Spec : Prop :=
  ∀ n, P7075055175870642454.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P5853189443089533801

`2^n*A008578(n+2)`
-/

namespace A110295.P5853189443089533801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A008578 (n + 2)

end

end A110295.P5853189443089533801

namespace A110295

/-- `2^n*A008578(n+2)` -/
def P5853189443089533801.Spec : Prop :=
  ∀ n, P5853189443089533801.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P5549883480109396975

`2^n*A158611(n+3)`
-/

namespace A110295.P5549883480109396975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A158611 (n + 3)

end

end A110295.P5549883480109396975

namespace A110295

/-- `2^n*A158611(n+3)` -/
def P5549883480109396975.Spec : Prop :=
  ∀ n, P5549883480109396975.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P7308720917800277143

`2^n*record[A006530(n+2)]`
-/

namespace A110295.P7308720917800277143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110295.P7308720917800277143

namespace A110295

/-- `2^n*record[A006530(n+2)]` -/
def P7308720917800277143.Spec : Prop :=
  ∀ n, P7308720917800277143.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P5243758811968616065

`2^n*record[A020639(n+2)]`
-/

namespace A110295.P5243758811968616065
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110295.P5243758811968616065

namespace A110295

/-- `2^n*record[A020639(n+2)]` -/
def P5243758811968616065.Spec : Prop :=
  ∀ n, P5243758811968616065.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P17635450255585405208

`Δ[A007504(n)]*A000079(n)`
-/

namespace A110295.P17635450255585405208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000079 n

end

end A110295.P17635450255585405208

namespace A110295

/-- `Δ[A007504(n)]*A000079(n)` -/
def P17635450255585405208.Spec : Prop :=
  ∀ n, P17635450255585405208.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P11832182369435516775

`p?[A057979(n)]*A000079(n)`
-/

namespace A110295.P11832182369435516775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057979 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) * A000079 n

end

end A110295.P11832182369435516775

namespace A110295

/-- `p?[A057979(n)]*A000079(n)` -/
def P11832182369435516775.Spec : Prop :=
  ∀ n, P11832182369435516775.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P6310056223293141555

`A000040(n+1)*A000079(n)`
-/

namespace A110295.P6310056223293141555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A000079 n

end

end A110295.P6310056223293141555

namespace A110295

/-- `A000040(n+1)*A000079(n)` -/
def P6310056223293141555.Spec : Prop :=
  ∀ n, P6310056223293141555.a n = A110295 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6310056223293141555.correct : P6310056223293141555.Spec := by
  intro n
  simp only [A110295, Nat.add_sub_cancel, A110295.P6310056223293141555.a, A110295.P17507591994782524109.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000079, A000079.P10855139691139572931.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A110295

/-! ## A110295.P3627755948170306511

`eq[1, A105700(n)]*A000079(n)`
-/

namespace A110295.P3627755948170306511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105700 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) * A000079 n

end

end A110295.P3627755948170306511

namespace A110295

/-- `eq[1, A105700(n)]*A000079(n)` -/
def P3627755948170306511.Spec : Prop :=
  ∀ n, P3627755948170306511.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P13098220402219886725

`A000040(n+1)*∑[A011782(n)]`
-/

namespace A110295.P13098220402219886725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A110295.P13098220402219886725

namespace A110295

/-- `A000040(n+1)*∑[A011782(n)]` -/
def P13098220402219886725.Spec : Prop :=
  ∀ n, P13098220402219886725.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P13678718051308729764

`A000040(n+1)*Δ[A000051(n)]`
-/

namespace A110295.P13678718051308729764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (f1 (n + 1) - f1 n)

end

end A110295.P13678718051308729764

namespace A110295

/-- `A000040(n+1)*Δ[A000051(n)]` -/
def P13678718051308729764.Spec : Prop :=
  ∀ n, P13678718051308729764.a n = A110295 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13678718051308729764.correct : P13678718051308729764.Spec := by
  intro n
  simp only [A110295, Nat.add_sub_cancel, A110295.P13678718051308729764.f1, A110295.P13678718051308729764.a, A110295.P17507591994782524109.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000051, A000051.P14067217022188782580.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A110295

/-! ## A110295.P3364546637579831356

`A000040(n+1)*Δ[A000225(n)]`
-/

namespace A110295.P3364546637579831356
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * (f1 (n + 1) - f1 n)

end

end A110295.P3364546637579831356

namespace A110295

/-- `A000040(n+1)*Δ[A000225(n)]` -/
def P3364546637579831356.Spec : Prop :=
  ∀ n, P3364546637579831356.a n = A110295 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3364546637579831356.correct : P3364546637579831356.Spec := by
  intro n
  simp only [A110295, Nat.add_sub_cancel, A110295.P3364546637579831356.f1, A110295.P3364546637579831356.a, A110295.P17507591994782524109.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A110295

/-! ## A110295.P6474794927111740799

`A000040(n+1)*record[A072345(n)]`
-/

namespace A110295.P6474794927111740799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072345 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110295.P6474794927111740799

namespace A110295

/-- `A000040(n+1)*record[A072345(n)]` -/
def P6474794927111740799.Spec : Prop :=
  ∀ n, P6474794927111740799.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P12004428927941181506

`record[A006530(n+2)]*A000079(n)`
-/

namespace A110295.P12004428927941181506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A000079 n

end

end A110295.P12004428927941181506

namespace A110295

/-- `record[A006530(n+2)]*A000079(n)` -/
def P12004428927941181506.Spec : Prop :=
  ∀ n, P12004428927941181506.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P8942037659074216617

`record[A020639(n+2)]*A000079(n)`
-/

namespace A110295.P8942037659074216617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A000079 n

end

end A110295.P8942037659074216617

namespace A110295

/-- `record[A020639(n+2)]*A000079(n)` -/
def P8942037659074216617.Spec : Prop :=
  ∀ n, P8942037659074216617.a n = A110295 (n + 1)

end A110295

/-! ## A110295.P970594342332755319

`(A006093(n+1)+1)*A000079(n)`
-/

namespace A110295.P970594342332755319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A006093 (n + 1) + 1) * A000079 n

end

end A110295.P970594342332755319

namespace A110295

/-- `(A006093(n+1)+1)*A000079(n)` -/
def P970594342332755319.Spec : Prop :=
  ∀ n, P970594342332755319.a n = A110295 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P970594342332755319.correct : P970594342332755319.Spec := by
  intro n
  simp only [A110295, Nat.add_sub_cancel, A110295.P970594342332755319.a, A110295.P17507591994782524109.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000079, A000079.P10855139691139572931.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A110295

/-!
# A110296: 8-almost primes p*q*r*s*t*u*v*w relatively prime to p+q+r+s+t+u+v+w.

The programs for A110296, there is no canonical definition to state claims against.
-/

/-! ## A110296.P2887327391825680415

`record[A082344(A046310(n+2))]`
-/

namespace A110296.P2887327391825680415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082344 (A046310 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110296.P2887327391825680415

/-!
# A110297: 8-almost primes p*q*r*s*t*u*v*w not relatively prime to p+q+r+s+t+u+v+w.

The programs for A110297, there is no canonical definition to state claims against.
-/

/-! ## A110297.P5652853323014169937

`record[A046310(n+1)%A306413(A096698(n+1))]`
-/

namespace A110297.P5652853323014169937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A046310 (n + 1)) (A306413 (A096698 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A110297.P5652853323014169937

/-!
# A110298: Triangle read by rows: T(n,k) (1 <= k <= n) is the number of secondary structures of size n (i.e., with n nodes) for which node k is the last node in the block that contains node 1.

The programs for A110298, there is no canonical definition to state claims against.
-/

/-! ## A110298.P3146007827402862890

`A184946(A184948(n+1))+A144157(A061579(n))`
-/

namespace A110298.P3146007827402862890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184946 (A184948 (n + 1)).toNat + A144157 (A061579 n).toNat

end

end A110298.P3146007827402862890

/-! ## A110298.P11830330379966344675

`A120885(A000212(n)+5)-1`
-/

namespace A110298.P11830330379966344675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120885 (A000212 n + 5).toNat - 1

end

end A110298.P11830330379966344675

/-! ## A110298.P9827663988281110882

`A259287(A095131(n+2))`
-/

namespace A110298.P9827663988281110882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259287 (A095131 (n + 2)).toNat

end

end A110298.P9827663988281110882

/-!
# A110299: a(n) = Sum_{i=0..n-1} 2^i*prime(n-i).

The programs for A110299, the canonical program `A110299.P12988664444214760020` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A110299 has offset 1).

The definition of A110299 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, 2^#*A000040(n+1-#)]` (program `A110299.P12988664444214760020`, by `A110299.P12988664444214760020.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A110299.P2058534056676210056

`2*a(n-1)+A000040(n+1)` with `a(0)=2`
-/

namespace A110299.P2058534056676210056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  2 * a (n - 1) + A000040 (n + 1)

end

end A110299.P2058534056676210056

namespace A110299

/-- `2*a(n-1)+A000040(n+1)` -/
def P2058534056676210056.Spec : Prop :=
  ∀ n, P2058534056676210056.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P12988664444214760020

`∑{#}[n, 2^#*A000040(n+1-#)]`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A110299

/-- `∑{#}[n, 2^#*A000040(n+1-#)]` -/
def P12988664444214760020.Spec : Prop :=
  ∀ n, P12988664444214760020.a n = A110299 (n + 1)

theorem P12988664444214760020.correct : P12988664444214760020.Spec := by
  intro n
  simp only [A110299, Nat.add_sub_cancel]

end A110299

/-! ## A110299.P14323801455997029878

`A125180(n+2)-A000040(n+2)`
-/

namespace A110299.P14323801455997029878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125180 (n + 2) - A000040 (n + 2)

end

end A110299.P14323801455997029878

namespace A110299

/-- `A125180(n+2)-A000040(n+2)` -/
def P14323801455997029878.Spec : Prop :=
  ∀ n, P14323801455997029878.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P12831074418031173403

`∑[A125180(1+n)]`
-/

namespace A110299.P12831074418031173403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125180 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110299.P12831074418031173403

namespace A110299

/-- `∑[A125180(1+n)]` -/
def P12831074418031173403.Spec : Prop :=
  ∀ n, P12831074418031173403.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P180036212610061560

`A065091(n)+2*a(n-1)` with `a(0)=2`
-/

namespace A110299.P180036212610061560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A065091 n + 2 * a (n - 1)

end

end A110299.P180036212610061560

namespace A110299

/-- `A065091(n)+2*a(n-1)` -/
def P180036212610061560.Spec : Prop :=
  ∀ n, P180036212610061560.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P10552664783421844402

`∑[A054541(n+1)]+2*a(n-1)` with `a(0)=2`
-/

namespace A110299.P10552664783421844402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2 * a (n - 1)

end

end A110299.P10552664783421844402

namespace A110299

/-- `∑[A054541(n+1)]+2*a(n-1)` -/
def P10552664783421844402.Spec : Prop :=
  ∀ n, P10552664783421844402.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P14971885165281243540

`record[A006530(n+2)]+2*a(n-1)` with `a(0)=2`
-/

namespace A110299.P14971885165281243540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2 * a (n - 1)

end

end A110299.P14971885165281243540

namespace A110299

/-- `record[A006530(n+2)]+2*a(n-1)` -/
def P14971885165281243540.Spec : Prop :=
  ∀ n, P14971885165281243540.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P18396912126972441656

`record[A014963(n+2)]+2*a(n-1)` with `a(0)=2`
-/

namespace A110299.P18396912126972441656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2 * a (n - 1)

end

end A110299.P18396912126972441656

namespace A110299

/-- `record[A014963(n+2)]+2*a(n-1)` -/
def P18396912126972441656.Spec : Prop :=
  ∀ n, P18396912126972441656.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P11469477662537244580

`record[A020639(n+2)]+2*a(n-1)` with `a(0)=2`
-/

namespace A110299.P11469477662537244580
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 2 * a (n - 1)

end

end A110299.P11469477662537244580

namespace A110299

/-- `record[A020639(n+2)]+2*a(n-1)` -/
def P11469477662537244580.Spec : Prop :=
  ∀ n, P11469477662537244580.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P4211694636248970802

`A111209(n+1)+A053210(n)`
-/

namespace A110299.P4211694636248970802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111209 (n + 1) + A053210 n

end

end A110299.P4211694636248970802

namespace A110299

/-- `A111209(n+1)+A053210(n)` -/
def P4211694636248970802.Spec : Prop :=
  ∀ n, P4211694636248970802.a n = A110299 (n + 1)

end A110299

/-! ## A110299.P9967925022952415536

`∑[A000079(n)+A053210(n)/2]`
-/

namespace A110299.P9967925022952415536
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000079 n : ℚ) + (A053210 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A110299.P9967925022952415536

namespace A110299

/-- `∑[A000079(n)+A053210(n)/2]` -/
def P9967925022952415536.Spec : Prop :=
  ∀ n, P9967925022952415536.a n = (A110299 (n + 1) : ℚ)

end A110299

/-! ## A110299.P1597336151102542486

`∑[A000040(n+1)/A000079(n)]*A000079(n)`
-/

namespace A110299.P1597336151102542486
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℚ) / (A000079 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A000079 n : ℚ)

end

end A110299.P1597336151102542486

namespace A110299

/-- `∑[A000040(n+1)/A000079(n)]*A000079(n)` -/
def P1597336151102542486.Spec : Prop :=
  ∀ n, P1597336151102542486.a n = (A110299 (n + 1) : ℚ)

end A110299

