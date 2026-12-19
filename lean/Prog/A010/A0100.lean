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
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C006
import Seq.B001.C009
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A010000: a(0) = 1, a(n) = n^2 + 2 for n > 0.

The programs for A010000, the canonical program `A010000.P1819067532629414312` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010000 has offset 0).

The definition of A010000 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010000.P1819067532629414312

`ogf((1+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010000

/-- `ogf((1+x^3)/(1-3x+3x^2-x^3))` -/
def P1819067532629414312.Spec : Prop :=
  ∀ n, P1819067532629414312.a n = A010000 n

theorem P1819067532629414312.correct : P1819067532629414312.Spec := by
  intro n
  simp only [A010000]

end A010000

/-! ## A010000.P9873787831123152472

`ceil(cot(atan(acot(n))²))`
-/

namespace A010000.P9873787831123152472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (Real.arctan (SequenceMachineLib.acot (n : ℝ)) ^ 2)⌉

end

end A010000.P9873787831123152472

namespace A010000

/-- `ceil(cot(atan(acot(n))²))` -/
def P9873787831123152472.Spec : Prop :=
  ∀ n, P9873787831123152472.a n = A010000 n

end A010000

/-! ## A010000.P17514590059480775661

`ceil(cot(tanh(acot(n))²))`
-/

namespace A010000.P17514590059480775661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cot (Real.tanh (SequenceMachineLib.acot (n : ℝ)) ^ 2)⌉

end

end A010000.P17514590059480775661

namespace A010000

/-- `ceil(cot(tanh(acot(n))²))` -/
def P17514590059480775661.Spec : Prop :=
  ∀ n, P17514590059480775661.a n = A010000 n

end A010000

/-! ## A010000.P1566762943512777595

`ceil(n/acot(n))+1`
-/

namespace A010000.P1566762943512777595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℝ) / SequenceMachineLib.acot (n : ℝ)⌉ + 1

end

end A010000.P1566762943512777595

namespace A010000

/-- `ceil(n/acot(n))+1` -/
def P1566762943512777595.Spec : Prop :=
  ∀ n, P1566762943512777595.a n = A010000 n

end A010000

/-! ## A010000.P16029536852217194664

`round((1/acot(n))²)+1`
-/

namespace A010000.P16029536852217194664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((1 / SequenceMachineLib.acot (n : ℝ)) ^ 2) + 1

end

end A010000.P16029536852217194664

namespace A010000

/-- `round((1/acot(n))²)+1` -/
def P16029536852217194664.Spec : Prop :=
  ∀ n, P16029536852217194664.a n = A010000 n

end A010000

/-! ## A010000.P14141782869447036924

`∑[record[abs(xor(1, n-2))]]`
-/

namespace A010000.P14141782869447036924
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor 1 ((n : ℤ) - 2)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010000.P14141782869447036924

namespace A010000

/-- `∑[record[abs(xor(1, n-2))]]` -/
def P14141782869447036924.Spec : Prop :=
  ∀ n, P14141782869447036924.a n = A010000 n

end A010000

/-! ## A010000.P142921098834567886

`floor((2/acot(n/2))²)`
-/

namespace A010000.P142921098834567886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot ((n : ℚ) / 2 : ℝ)) ^ 2⌋

end

end A010000.P142921098834567886

namespace A010000

/-- `floor((2/acot(n/2))²)` -/
def P142921098834567886.Spec : Prop :=
  ∀ n, P142921098834567886.a n = A010000 n

end A010000

/-! ## A010000.P11924657580516115207

`∑[comp[2*(char[1]+n)]]`
-/

namespace A010000.P11924657580516115207
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * ((if ∃ j, f3 j = n then 1 else 0) + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010000.P11924657580516115207

namespace A010000

/-- `∑[comp[2*(char[1]+n)]]` -/
def P11924657580516115207.Spec : Prop :=
  ∀ n, (P11924657580516115207.a n : ℤ) = A010000 n

end A010000

/-! ## A010000.P8710690933475592230

`ceil(atan(n+1)+n²)`
-/

namespace A010000.P8710690933475592230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ) + (n ^ 2 : ℝ)⌉

end

end A010000.P8710690933475592230

namespace A010000

/-- `ceil(atan(n+1)+n²)` -/
def P8710690933475592230.Spec : Prop :=
  ∀ n, P8710690933475592230.a n = A010000 n

end A010000

/-! ## A010000.P10929745345621788789

`ceil((acot(n+1)+n)²)`
-/

namespace A010000.P10929745345621788789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.acot (n + 1 : ℝ) + (n : ℝ)) ^ 2⌉

end

end A010000.P10929745345621788789

namespace A010000

/-- `ceil((acot(n+1)+n)²)` -/
def P10929745345621788789.Spec : Prop :=
  ∀ n, P10929745345621788789.a n = A010000 n

end A010000

/-! ## A010000.P10054036493099530062

`n²+2-floor(acot(n))`
-/

namespace A010000.P10054036493099530062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (2 - ⌊SequenceMachineLib.acot (n : ℝ)⌋)

end

end A010000.P10054036493099530062

namespace A010000

/-- `n²+2-floor(acot(n))` -/
def P10054036493099530062.Spec : Prop :=
  ∀ n, P10054036493099530062.a n = A010000 n

end A010000

/-! ## A010000.P6313773132389015938

`2-floor(acot(n)-n²)`
-/

namespace A010000.P6313773132389015938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ⌊SequenceMachineLib.acot (n : ℝ) - (n ^ 2 : ℝ)⌋

end

end A010000.P6313773132389015938

namespace A010000

/-- `2-floor(acot(n)-n²)` -/
def P6313773132389015938.Spec : Prop :=
  ∀ n, P6313773132389015938.a n = A010000 n

end A010000

/-! ## A010000.P784645898334088648

`ceil(n²-(acot(n)-2))`
-/

namespace A010000.P784645898334088648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n ^ 2 : ℝ) - (SequenceMachineLib.acot (n : ℝ) - 2)⌉

end

end A010000.P784645898334088648

namespace A010000

/-- `ceil(n²-(acot(n)-2))` -/
def P784645898334088648.Spec : Prop :=
  ∀ n, P784645898334088648.a n = A010000 n

end A010000

/-! ## A010000.P970588256805782315

`∑[round(2/acot(n))]-n`
-/

namespace A010000.P970588256805782315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (2 / SequenceMachineLib.acot (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A010000.P970588256805782315

namespace A010000

/-- `∑[round(2/acot(n))]-n` -/
def P970588256805782315.Spec : Prop :=
  ∀ n, P970588256805782315.a n = A010000 n

end A010000

/-! ## A010000.P3971415110764784206

`floor(∑[acot(n²)]+n²)`
-/

namespace A010000.P3971415110764784206
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.acot (n ^ 2 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℝ)⌋

end

end A010000.P3971415110764784206

namespace A010000

/-- `floor(∑[acot(n²)]+n²)` -/
def P3971415110764784206.Spec : Prop :=
  ∀ n, P3971415110764784206.a n = A010000 n

end A010000

/-! ## A010000.P9377888089630629455

`gcd(2, C(2, n²))+n²`
-/

namespace A010000.P9377888089630629455
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (Nat.choose 2 (n ^ 2)) + n ^ 2

end

end A010000.P9377888089630629455

namespace A010000

/-- `gcd(2, C(2, n²))+n²` -/
def P9377888089630629455.Spec : Prop :=
  ∀ n, (P9377888089630629455.a n : ℤ) = A010000 n

end A010000

/-! ## A010000.P13644526527744484124

`or(n², (2%(n+2))!)`
-/

namespace A010000.P13644526527744484124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n ^ 2) (Nat.factorial (2 % (n + 2)))

end

end A010000.P13644526527744484124

namespace A010000

/-- `or(n², (2%(n+2))!)` -/
def P13644526527744484124.Spec : Prop :=
  ∀ n, (P13644526527744484124.a n : ℤ) = A010000 n

end A010000

/-! ## A010000.P16396425170400652756

`round(atan(n+2)²+n²)`
-/

namespace A010000.P16396425170400652756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan (n + 2 : ℝ) ^ 2 + (n ^ 2 : ℝ))

end

end A010000.P16396425170400652756

namespace A010000

/-- `round(atan(n+2)²+n²)` -/
def P16396425170400652756.Spec : Prop :=
  ∀ n, P16396425170400652756.a n = A010000 n

end A010000

/-! ## A010000.P8384395049177121062

`∑[a(n-1)+2]` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A010000.P8384395049177121062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010000.P8384395049177121062

namespace A010000

/-- `∑[a(n-1)+2]` -/
def P8384395049177121062.Spec : Prop :=
  ∀ n, (P8384395049177121062.a n : ℤ) = A010000 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8384395049177121062.correct : P8384395049177121062.Spec := by
  sequence_tactic Tactics.keepers_merged [A010000] [A010000.P8384395049177121062.f1, A010000.P8384395049177121062.a, A010000.P1819067532629414312.a] []

end A010000

/-! ## A010000.P2414599499372889384

`n²+2-C(2, n+2)`
-/

namespace A010000.P2414599499372889384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (2 - (Nat.choose 2 (n + 2) : ℤ))

end

end A010000.P2414599499372889384

namespace A010000

/-- `n²+2-C(2, n+2)` -/
def P2414599499372889384.Spec : Prop :=
  ∀ n, P2414599499372889384.a n = A010000 n

end A010000

/-!
# A010001: a(0) = 1, a(n) = 5*n^2 + 2 for n>0.

The programs for A010001, the canonical program `A010001.P11700790750139267510` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010001 has offset 0).

The definition of A010001 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010001.P11700790750139267510

`ogf((1+4x+4x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010001

/-- `ogf((1+4x+4x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P11700790750139267510.Spec : Prop :=
  ∀ n, P11700790750139267510.a n = A010001 n

theorem P11700790750139267510.correct : P11700790750139267510.Spec := by
  intro n
  simp only [A010001]

end A010001

/-! ## A010001.P3338426645468494873

`floor((2/acot(n))²)+n²`
-/

namespace A010001.P3338426645468494873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (n : ℝ)) ^ 2⌋ + (n ^ 2 : ℤ)

end

end A010001.P3338426645468494873

namespace A010001

/-- `floor((2/acot(n))²)+n²` -/
def P3338426645468494873.Spec : Prop :=
  ∀ n, P3338426645468494873.a n = A010001 n

end A010001

/-! ## A010001.P11867169511704705781

`∑[a(n-1)+10]` with `a(0)=1, a(1)=6, a(2)=15`
-/

namespace A010001.P11867169511704705781
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 6, 15] fun n f1 =>
  f1 (n - 1) + 10

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010001.P11867169511704705781

namespace A010001

/-- `∑[a(n-1)+10]` -/
def P11867169511704705781.Spec : Prop :=
  ∀ n, (P11867169511704705781.a n : ℤ) = A010001 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11867169511704705781.correct : P11867169511704705781.Spec := by
  sequence_tactic Tactics.keepers_merged [A010001] [A010001.P11867169511704705781.f1, A010001.P11867169511704705781.a, A010001.P11700790750139267510.a] []

end A010001

/-! ## A010001.P4459908336038823510

`ceil(atan(n+1))+5*n²`
-/

namespace A010001.P4459908336038823510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ)⌉ + (5 * n ^ 2 : ℤ)

end

end A010001.P4459908336038823510

namespace A010001

/-- `ceil(atan(n+1))+5*n²` -/
def P4459908336038823510.Spec : Prop :=
  ∀ n, P4459908336038823510.a n = A010001 n

end A010001

/-! ## A010001.P1662491785515402073

`∑[ogf((1+4x+4x^2+x^3)/(1-2x+x^2))]`
-/

namespace A010001.P1662491785515402073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4, 4, 1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010001.P1662491785515402073

namespace A010001

/-- `∑[ogf((1+4x+4x^2+x^3)/(1-2x+x^2))]` -/
def P1662491785515402073.Spec : Prop :=
  ∀ n, P1662491785515402073.a n = A010001 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1662491785515402073.correct : P1662491785515402073.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010001, Nat.add_sub_cancel, A010001.P1662491785515402073.f1, A010001.P1662491785515402073.a, A010001.P11700790750139267510.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 4, 4, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 4, 4, 1] [1, -2, 1] [1] [1, -2, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010001

/-! ## A010001.P12506530037479195192

`5*n^(2%a(n-1))+2` with `a(0)=1`
-/

namespace A010001.P12506530037479195192
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  5 * n ^ (2 % a (n - 1)) + 2

end

end A010001.P12506530037479195192

namespace A010001

/-- `5*n^(2%a(n-1))+2` -/
def P12506530037479195192.Spec : Prop :=
  ∀ n, (P12506530037479195192.a n : ℤ) = A010001 n

end A010001

/-! ## A010001.P6399023908608038589

`round((2*n*5*n-1)/2)+2`
-/

namespace A010001.P6399023908608038589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((2 * n * (5 * n) : ℤ) - 1 : ℚ) / 2) + 2

end

end A010001.P6399023908608038589

namespace A010001

/-- `round((2*n*5*n-1)/2)+2` -/
def P6399023908608038589.Spec : Prop :=
  ∀ n, P6399023908608038589.a n = A010001 n

end A010001

/-! ## A010001.P178098091721761028

`xor(A033429(n), A040000(n))`
-/

namespace A010001.P178098091721761028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A033429 n) (A040000 n)

end

end A010001.P178098091721761028

namespace A010001

/-- `xor(A033429(n), A040000(n))` -/
def P178098091721761028.Spec : Prop :=
  ∀ n, P178098091721761028.a n = A010001 n

end A010001

/-! ## A010001.P7316923927481597341

`∑[A357778(2*(n+1))]`
-/

namespace A010001.P7316923927481597341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357778 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010001.P7316923927481597341

namespace A010001

/-- `∑[A357778(2*(n+1))]` -/
def P7316923927481597341.Spec : Prop :=
  ∀ n, P7316923927481597341.a n = A010001 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7316923927481597341.correct : P7316923927481597341.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010001] [A010001.P7316923927481597341.f1, A010001.P7316923927481597341.a, A010001.P11700790750139267510.a] [A357778, A357778.P7829751490279233252.a]

end A010001

/-! ## A010001.P9715538432722324751

`fp[n/sqrt(n+2)]+(2*n)²`
-/

namespace A010001.P9715538432722324751
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) / Real.sqrt (n + 2 : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0 + (2 * n) ^ 2

end

end A010001.P9715538432722324751

namespace A010001

/-- `fp[n/sqrt(n+2)]+(2*n)²` -/
def P9715538432722324751.Spec : Prop :=
  ∀ n, (P9715538432722324751.a n : ℤ) = A010001 n

end A010001

/-! ## A010001.P3268515390159008694

`A016873(n²)^floor(atan(n+1))`
-/

namespace A010001.P3268515390159008694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016873 (n ^ 2) : ℚ) ^ (⌊Real.arctan (n + 1 : ℝ)⌋ : ℤ)

end

end A010001.P3268515390159008694

namespace A010001

/-- `A016873(n²)^floor(atan(n+1))` -/
def P3268515390159008694.Spec : Prop :=
  ∀ n, P3268515390159008694.a n = (A010001 n : ℚ)

end A010001

/-! ## A010001.P5782199004182141528

`A305897(A005901(n))`
-/

namespace A010001.P5782199004182141528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305897 (A005901 n).toNat

end

end A010001.P5782199004182141528

namespace A010001

/-- `A305897(A005901(n))` -/
def P5782199004182141528.Spec : Prop :=
  ∀ n, P5782199004182141528.a n = A010001 n

end A010001

/-! ## A010001.P9603460495442402823

`A319702(A158187(n))`
-/

namespace A010001.P9603460495442402823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (A158187 n).toNat

end

end A010001.P9603460495442402823

namespace A010001

/-- `A319702(A158187(n))` -/
def P9603460495442402823.Spec : Prop :=
  ∀ n, P9603460495442402823.a n = A010001 n

end A010001

/-!
# A010002: a(0) = 1, a(n) = 9*n^2 + 2 for n>0.

The programs for A010002, the canonical program `A010002.P2939585778080088653` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010002 has offset 0).

The definition of A010002 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010002.P2939585778080088653

`ogf((1+8x+8x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010002

/-- `ogf((1+8x+8x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P2939585778080088653.Spec : Prop :=
  ∀ n, P2939585778080088653.a n = A010002 n

theorem P2939585778080088653.correct : P2939585778080088653.Spec := by
  intro n
  simp only [A010002]

end A010002

/-! ## A010002.P1804341613515248426

`ceil(atan(n+1)+(3*n)²)`
-/

namespace A010002.P1804341613515248426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ) + ((3 * n) ^ 2 : ℝ)⌉

end

end A010002.P1804341613515248426

namespace A010002

/-- `ceil(atan(n+1)+(3*n)²)` -/
def P1804341613515248426.Spec : Prop :=
  ∀ n, P1804341613515248426.a n = A010002 n

end A010002

/-! ## A010002.P3212071110383076949

`ceil(2/acot(2*n)²)+n²`
-/

namespace A010002.P3212071110383076949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (2 * n : ℝ) ^ 2⌉ + (n ^ 2 : ℤ)

end

end A010002.P3212071110383076949

namespace A010002

/-- `ceil(2/acot(2*n)²)+n²` -/
def P3212071110383076949.Spec : Prop :=
  ∀ n, P3212071110383076949.a n = A010002 n

end A010002

/-! ## A010002.P5248581771501727849

`floor((sqrt(n²+1)+n+n)²)`
-/

namespace A010002.P5248581771501727849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.sqrt (n ^ 2 + 1 : ℝ) + (n : ℝ) + (n : ℝ)) ^ 2⌋

end

end A010002.P5248581771501727849

namespace A010002

/-- `floor((sqrt(n²+1)+n+n)²)` -/
def P5248581771501727849.Spec : Prop :=
  ∀ n, P5248581771501727849.a n = A010002 n

end A010002

/-! ## A010002.P8711309323058570127

`A008527(n)+n²`
-/

namespace A010002.P8711309323058570127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008527 n + (n ^ 2 : ℤ)

end

end A010002.P8711309323058570127

namespace A010002

/-- `A008527(n)+n²` -/
def P8711309323058570127.Spec : Prop :=
  ∀ n, P8711309323058570127.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8711309323058570127.correct : P8711309323058570127.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P8711309323058570127.a, A010002.P2939585778080088653.a, A008527, A008527.P465163722049944829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P13993523526416530219

`A005901(n)-n²`
-/

namespace A010002.P13993523526416530219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005901 n - (n ^ 2 : ℤ)

end

end A010002.P13993523526416530219

namespace A010002

/-- `A005901(n)-n²` -/
def P13993523526416530219.Spec : Prop :=
  ∀ n, P13993523526416530219.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13993523526416530219.correct : P13993523526416530219.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P13993523526416530219.a, A010002.P2939585778080088653.a, A005901, A005901.P9680993664205733330.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 9, 9, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P136829468062007954

`ceil((A010008(n)+1)/2)`
-/

namespace A010002.P136829468062007954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A010008 n + 1 : ℚ) / 2⌉

end

end A010002.P136829468062007954

namespace A010002

/-- `ceil((A010008(n)+1)/2)` -/
def P136829468062007954.Spec : Prop :=
  ∀ n, P136829468062007954.a n = A010002 n

end A010002

/-! ## A010002.P12349494592932955595

`ceil((A010017(n)+2)/3)`
-/

namespace A010002.P12349494592932955595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A010017 n + 2 : ℚ) / 3⌉

end

end A010002.P12349494592932955595

namespace A010002

/-- `ceil((A010017(n)+2)/3)` -/
def P12349494592932955595.Spec : Prop :=
  ∀ n, P12349494592932955595.a n = A010002 n

end A010002

/-! ## A010002.P9728572359346341850

`A005919(n)+2*n²`
-/

namespace A010002.P9728572359346341850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005919 n + (2 * n ^ 2 : ℤ)

end

end A010002.P9728572359346341850

namespace A010002

/-- `A005919(n)+2*n²` -/
def P9728572359346341850.Spec : Prop :=
  ∀ n, P9728572359346341850.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9728572359346341850.correct : P9728572359346341850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P9728572359346341850.a, A010002.P2939585778080088653.a, A005919, A005919.P11472428845517152074.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P2836002346981749512

`A010001(n)+(2*n)²`
-/

namespace A010002.P2836002346981749512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010001 n + ((2 * n) ^ 2 : ℤ)

end

end A010002.P2836002346981749512

namespace A010002

/-- `A010001(n)+(2*n)²` -/
def P2836002346981749512.Spec : Prop :=
  ∀ n, P2836002346981749512.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P2836002346981749512.correct : P2836002346981749512.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P2836002346981749512.a, A010002.P2939585778080088653.a, A010001, A010001.P11700790750139267510.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 4, 4, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P11025411903412902648

`A005897(n)+3*n²`
-/

namespace A010002.P11025411903412902648
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005897 n + (3 * n ^ 2 : ℤ)

end

end A010002.P11025411903412902648

namespace A010002

/-- `A005897(n)+3*n²` -/
def P11025411903412902648.Spec : Prop :=
  ∀ n, P11025411903412902648.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P11025411903412902648.correct : P11025411903412902648.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P11025411903412902648.a, A010002.P2939585778080088653.a, A005897, A005897.P17448091336519590882.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P10498584079736033681

`A010003(n)-2*n²`
-/

namespace A010002.P10498584079736033681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010003 n - (2 * n ^ 2 : ℤ)

end

end A010002.P10498584079736033681

namespace A010002

/-- `A010003(n)-2*n²` -/
def P10498584079736033681.Spec : Prop :=
  ∀ n, P10498584079736033681.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10498584079736033681.correct : P10498584079736033681.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P10498584079736033681.a, A010002.P2939585778080088653.a, A010003, A010003.P6836198914367904407.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 10, 10, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P4670518578316605961

`A010004(n)-(2*n)²`
-/

namespace A010002.P4670518578316605961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010004 n - ((2 * n) ^ 2 : ℤ)

end

end A010002.P4670518578316605961

namespace A010002

/-- `A010004(n)-(2*n)²` -/
def P4670518578316605961.Spec : Prop :=
  ∀ n, P4670518578316605961.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4670518578316605961.correct : P4670518578316605961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P4670518578316605961.a, A010002.P2939585778080088653.a, A010004, A010004.P13947412662615547243.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, 12, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P7163734316350963038

`A005914(n)-3*n²`
-/

namespace A010002.P7163734316350963038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005914 n - (3 * n ^ 2 : ℤ)

end

end A010002.P7163734316350963038

namespace A010002

/-- `A005914(n)-3*n²` -/
def P7163734316350963038.Spec : Prop :=
  ∀ n, P7163734316350963038.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P7163734316350963038.correct : P7163734316350963038.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P7163734316350963038.a, A010002.P2939585778080088653.a, A005914, A005914.P8929701374310542003.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P6053833549732637965

`A005899(n)+5*n²`
-/

namespace A010002.P6053833549732637965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 n + (5 * n ^ 2 : ℤ)

end

end A010002.P6053833549732637965

namespace A010002

/-- `A005899(n)+5*n²` -/
def P6053833549732637965.Spec : Prop :=
  ∀ n, P6053833549732637965.a n = A010002 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6053833549732637965.correct : P6053833549732637965.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010002, Nat.add_sub_cancel, A010002.P6053833549732637965.a, A010002.P2939585778080088653.a, A005899, A005899.P4162979677913820766.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 8, 8, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010002

/-! ## A010002.P1170870887385331085

`A000032(C(2, n+2))+(3*n)²`
-/

namespace A010002.P1170870887385331085
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (Nat.choose 2 (n + 2)) + ((3 * n) ^ 2 : ℤ)

end

end A010002.P1170870887385331085

namespace A010002

/-- `A000032(C(2, n+2))+(3*n)²` -/
def P1170870887385331085.Spec : Prop :=
  ∀ n, P1170870887385331085.a n = A010002 n

end A010002

/-! ## A010002.P2367948170667394124

`gcd(2, A000010(2*n+1))+(3*n)²`
-/

namespace A010002.P2367948170667394124
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 2 (A000010 (2 * n + 1)) + (3 * n) ^ 2

end

end A010002.P2367948170667394124

namespace A010002

/-- `gcd(2, A000010(2*n+1))+(3*n)²` -/
def P2367948170667394124.Spec : Prop :=
  ∀ n, (P2367948170667394124.a n : ℤ) = A010002 n

end A010002

/-! ## A010002.P9602958530662522353

`A016742(n)+A010001(n)`
-/

namespace A010002.P9602958530662522353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n + A010001 n

end

end A010002.P9602958530662522353

namespace A010002

/-- `A016742(n)+A010001(n)` -/
def P9602958530662522353.Spec : Prop :=
  ∀ n, P9602958530662522353.a n = A010002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9602958530662522353.correct : P9602958530662522353.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010002] [A010002.P9602958530662522353.a, A010002.P2939585778080088653.a] [A010001, A010001.P11700790750139267510.a, A016742, A016742.P17821809754172938154.a]

end A010002

/-! ## A010002.P12981043699836958932

`A033428(n)+A005897(n)`
-/

namespace A010002.P12981043699836958932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 n + A005897 n

end

end A010002.P12981043699836958932

namespace A010002

/-- `A033428(n)+A005897(n)` -/
def P12981043699836958932.Spec : Prop :=
  ∀ n, P12981043699836958932.a n = A010002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12981043699836958932.correct : P12981043699836958932.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010002] [A010002.P12981043699836958932.a, A010002.P2939585778080088653.a] [A005897, A005897.P17448091336519590882.a, A033428, A033428.P10473664201403486648.a]

end A010002

/-! ## A010002.P11281777152621304479

`A033429(n)+A005899(n)`
-/

namespace A010002.P11281777152621304479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033429 n + A005899 n

end

end A010002.P11281777152621304479

namespace A010002

/-- `A033429(n)+A005899(n)` -/
def P11281777152621304479.Spec : Prop :=
  ∀ n, P11281777152621304479.a n = A010002 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11281777152621304479.correct : P11281777152621304479.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010002] [A010002.P11281777152621304479.a, A010002.P2939585778080088653.a] [A005899, A005899.P4162979677913820766.a, A033429, A033429.P6959806467874002675.a]

end A010002

/-!
# A010003: a(0) = 1, a(n) = 11*n^2 + 2 for n>0.

The programs for A010003, the canonical program `A010003.P6836198914367904407` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010003 has offset 0).

The definition of A010003 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010003.P6836198914367904407

`ogf((1+10x+10x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010003

/-- `ogf((1+10x+10x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P6836198914367904407.Spec : Prop :=
  ∀ n, P6836198914367904407.a n = A010003 n

theorem P6836198914367904407.correct : P6836198914367904407.Spec := by
  intro n
  simp only [A010003]

end A010003

/-! ## A010003.P12805604353394794357

`round(3/acot(2*n)²)-n²`
-/

namespace A010003.P12805604353394794357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (2 * n : ℝ) ^ 2) - (n ^ 2 : ℤ)

end

end A010003.P12805604353394794357

namespace A010003

/-- `round(3/acot(2*n)²)-n²` -/
def P12805604353394794357.Spec : Prop :=
  ∀ n, P12805604353394794357.a n = A010003 n

end A010003

/-! ## A010003.P3770395246698320154

`abs(floor((2/acot(2*n))²)-5*n²)`
-/

namespace A010003.P3770395246698320154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(2 / SequenceMachineLib.acot (2 * n : ℝ)) ^ 2⌋ - (5 * n ^ 2 : ℤ)|

end

end A010003.P3770395246698320154

namespace A010003

/-- `abs(floor((2/acot(2*n))²)-5*n²)` -/
def P3770395246698320154.Spec : Prop :=
  ∀ n, P3770395246698320154.a n = A010003 n

end A010003

/-! ## A010003.P9781393696188887233

`Δ[Δ[(n-1)²²]]-C(2, n+2)-n²`
-/

namespace A010003.P9781393696188887233
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 1) ^ 2) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (Nat.choose 2 (n + 2) : ℤ) - (n ^ 2 : ℤ)

end

end A010003.P9781393696188887233

namespace A010003

/-- `Δ[Δ[(n-1)²²]]-C(2, n+2)-n²` -/
def P9781393696188887233.Spec : Prop :=
  ∀ n, P9781393696188887233.a n = A010003 n

end A010003

/-! ## A010003.P16592010741518870894

`n²+round((2*n*10*n-1)/2)+2`
-/

namespace A010003.P16592010741518870894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (SequenceMachineLib.roundAway (((2 * n * (10 * n) : ℤ) - 1 : ℚ) / 2) + 2)

end

end A010003.P16592010741518870894

namespace A010003

/-- `n²+round((2*n*10*n-1)/2)+2` -/
def P16592010741518870894.Spec : Prop :=
  ∀ n, P16592010741518870894.a n = A010003 n

end A010003

/-! ## A010003.P10698719896930623012

`abs((2*n)²+ceil(2/acot(2*n)²)-n²)`
-/

namespace A010003.P10698719896930623012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((2 * n) ^ 2 : ℤ) + (⌈2 / SequenceMachineLib.acot (2 * n : ℝ) ^ 2⌉ - (n ^ 2 : ℤ))|

end

end A010003.P10698719896930623012

namespace A010003

/-- `abs((2*n)²+ceil(2/acot(2*n)²)-n²)` -/
def P10698719896930623012.Spec : Prop :=
  ∀ n, P10698719896930623012.a n = A010003 n

end A010003

/-! ## A010003.P1354535253525868682

`abs(7*n²-A010008(n))`
-/

namespace A010003.P1354535253525868682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(7 * n ^ 2 : ℤ) - A010008 n|

end

end A010003.P1354535253525868682

namespace A010003

/-- `abs(7*n²-A010008(n))` -/
def P1354535253525868682.Spec : Prop :=
  ∀ n, P1354535253525868682.a n = A010003 n

end A010003

/-! ## A010003.P10493215626596161515

`(A008527(n)+A005905(n))/2`
-/

namespace A010003.P10493215626596161515
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008527 n + A005905 n : ℚ) / 2

end

end A010003.P10493215626596161515

namespace A010003

/-- `(A008527(n)+A005905(n))/2` -/
def P10493215626596161515.Spec : Prop :=
  ∀ n, P10493215626596161515.a n = (A010003 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10493215626596161515.correct : P10493215626596161515.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010003, Nat.add_sub_cancel, A010003.P10493215626596161515.a, A010003.P6836198914367904407.a, A005905, A005905.P7800343722994549359.a, A008527, A008527.P465163722049944829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 10, 10, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010003

/-! ## A010003.P8839103641340137478

`(A010011(n)+A010000(n))/2`
-/

namespace A010003.P8839103641340137478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010011 n + A010000 n : ℚ) / 2

end

end A010003.P8839103641340137478

namespace A010003

/-- `(A010011(n)+A010000(n))/2` -/
def P8839103641340137478.Spec : Prop :=
  ∀ n, P8839103641340137478.a n = (A010003 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8839103641340137478.correct : P8839103641340137478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010003, Nat.add_sub_cancel, A010003.P8839103641340137478.a, A010003.P6836198914367904407.a, A010000, A010000.P1819067532629414312.a, A010011, A010011.P16070147969316040611.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 10, 10, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 20, 20, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 0, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010003

/-! ## A010003.P10070432715332552227

`record[A131179(n)+A131174(3*(n+1))]`
-/

namespace A010003.P10070432715332552227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131179 n + A131174 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010003.P10070432715332552227

namespace A010003

/-- `record[A131179(n)+A131174(3*(n+1))]` -/
def P10070432715332552227.Spec : Prop :=
  ∀ n, P10070432715332552227.a n = A010003 n

end A010003

/-!
# A010004: a(0) = 1, a(n) = 13*n^2 + 2 for n>0.

The programs for A010004, the canonical program `A010004.P13947412662615547243` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010004 has offset 0).

The definition of A010004 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010004.P13947412662615547243

`ogf((1+12x+12x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010004

/-- `ogf((1+12x+12x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P13947412662615547243.Spec : Prop :=
  ∀ n, P13947412662615547243.a n = A010004 n

theorem P13947412662615547243.correct : P13947412662615547243.Spec := by
  intro n
  simp only [A010004]

end A010004

/-! ## A010004.P7475228171613122789

`or(13*n², ceil(cosh(sin(n))))`
-/

namespace A010004.P7475228171613122789
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (13 * n ^ 2 : ℤ) ⌈Real.cosh (Real.sin (n : ℝ))⌉

end

end A010004.P7475228171613122789

namespace A010004

/-- `or(13*n², ceil(cosh(sin(n))))` -/
def P7475228171613122789.Spec : Prop :=
  ∀ n, P7475228171613122789.a n = A010004 n

end A010004

/-! ## A010004.P17844424801706428347

`∑[a(n-1)+26]` with `a(0)=1, a(1)=14, a(2)=39`
-/

namespace A010004.P17844424801706428347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 14, 39] fun n f1 =>
  f1 (n - 1) + 26

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010004.P17844424801706428347

namespace A010004

/-- `∑[a(n-1)+26]` -/
def P17844424801706428347.Spec : Prop :=
  ∀ n, (P17844424801706428347.a n : ℤ) = A010004 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17844424801706428347.correct : P17844424801706428347.Spec := by
  sequence_tactic Tactics.keepers_merged [A010004] [A010004.P17844424801706428347.f1, A010004.P17844424801706428347.a, A010004.P13947412662615547243.a] []

end A010004

/-! ## A010004.P12436179909152800566

`round(3/acot(2*n)²)+n²`
-/

namespace A010004.P12436179909152800566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (2 * n : ℝ) ^ 2) + (n ^ 2 : ℤ)

end

end A010004.P12436179909152800566

namespace A010004

/-- `round(3/acot(2*n)²)+n²` -/
def P12436179909152800566.Spec : Prop :=
  ∀ n, P12436179909152800566.a n = A010004 n

end A010004

/-! ## A010004.P12235618893147691658

`abs(floor((2/acot(2*n))²)-3*n²)`
-/

namespace A010004.P12235618893147691658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊(2 / SequenceMachineLib.acot (2 * n : ℝ)) ^ 2⌋ - (3 * n ^ 2 : ℤ)|

end

end A010004.P12235618893147691658

namespace A010004

/-- `abs(floor((2/acot(2*n))²)-3*n²)` -/
def P12235618893147691658.Spec : Prop :=
  ∀ n, P12235618893147691658.a n = A010004 n

end A010004

/-! ## A010004.P7812884413561106927

`abs(round(3/acot(3*n)²)-14*n²)`
-/

namespace A010004.P7812884413561106927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2) - (14 * n ^ 2 : ℤ)|

end

end A010004.P7812884413561106927

namespace A010004

/-- `abs(round(3/acot(3*n)²)-14*n²)` -/
def P7812884413561106927.Spec : Prop :=
  ∀ n, P7812884413561106927.a n = A010004 n

end A010004

/-! ## A010004.P10055109165091192421

`∑[comp[2*n+3]]+12*n²+1+n`
-/

namespace A010004.P10055109165091192421
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (12 * n ^ 2 + 1 + n)

end

end A010004.P10055109165091192421

namespace A010004

/-- `∑[comp[2*n+3]]+12*n²+1+n` -/
def P10055109165091192421.Spec : Prop :=
  ∀ n, (P10055109165091192421.a n : ℤ) = A010004 n

end A010004

/-! ## A010004.P18407824044075838959

`abs(6*n²+ceil(2/acot(2*n)²)-n²)`
-/

namespace A010004.P18407824044075838959
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(6 * n ^ 2 : ℤ) + (⌈2 / SequenceMachineLib.acot (2 * n : ℝ) ^ 2⌉ - (n ^ 2 : ℤ))|

end

end A010004.P18407824044075838959

namespace A010004

/-- `abs(6*n²+ceil(2/acot(2*n)²)-n²)` -/
def P18407824044075838959.Spec : Prop :=
  ∀ n, P18407824044075838959.a n = A010004 n

end A010004

/-! ## A010004.P10826859587696675369

`round((A010016(n)+1)/2)`
-/

namespace A010004.P10826859587696675369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A010016 n + 1 : ℚ) / 2)

end

end A010004.P10826859587696675369

namespace A010004

/-- `round((A010016(n)+1)/2)` -/
def P10826859587696675369.Spec : Prop :=
  ∀ n, P10826859587696675369.a n = A010004 n

end A010004

/-! ## A010004.P10680103601393395607

`(13*n²+2)/A054977(n)`
-/

namespace A010004.P10680103601393395607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (13 * n ^ 2 + 2 : ℚ) / (A054977 n : ℚ)

end

end A010004.P10680103601393395607

namespace A010004

/-- `(13*n²+2)/A054977(n)` -/
def P10680103601393395607.Spec : Prop :=
  ∀ n, P10680103601393395607.a n = (A010004 n : ℚ)

end A010004

/-! ## A010004.P971998121320060389

`ceil(abs(A010017(n)+1-n²)/2)`
-/

namespace A010004.P971998121320060389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(|A010017 n + 1 - (n ^ 2 : ℤ)| : ℚ) / 2⌉

end

end A010004.P971998121320060389

namespace A010004

/-- `ceil(abs(A010017(n)+1-n²)/2)` -/
def P971998121320060389.Spec : Prop :=
  ∀ n, P971998121320060389.a n = A010004 n

end A010004

/-! ## A010004.P10385301968736957511

`xor(A040000(n), A152742(n))`
-/

namespace A010004.P10385301968736957511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A040000 n) (A152742 n)

end

end A010004.P10385301968736957511

namespace A010004

/-- `xor(A040000(n), A152742(n))` -/
def P10385301968736957511.Spec : Prop :=
  ∀ n, P10385301968736957511.a n = A010004 n

end A010004

/-! ## A010004.P10936742195984200362

`abs(A001105(n)-A010005(n))`
-/

namespace A010004.P10936742195984200362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001105 n - A010005 n|

end

end A010004.P10936742195984200362

namespace A010004

/-- `abs(A001105(n)-A010005(n))` -/
def P10936742195984200362.Spec : Prop :=
  ∀ n, P10936742195984200362.a n = A010004 n

end A010004

/-! ## A010004.P16004076085710744146

`(A010013(n)+A005918(n))/2`
-/

namespace A010004.P16004076085710744146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010013 n + A005918 n : ℚ) / 2

end

end A010004.P16004076085710744146

namespace A010004

/-- `(A010013(n)+A005918(n))/2` -/
def P16004076085710744146.Spec : Prop :=
  ∀ n, P16004076085710744146.a n = (A010004 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16004076085710744146.correct : P16004076085710744146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010004, Nat.add_sub_cancel, A010004.P16004076085710744146.a, A010004.P13947412662615547243.a, A005918, A005918.P1284474615267403510.a, A010013, A010013.P15084759916162877215.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, 12, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 22, 22, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010004

/-! ## A010004.P2150049754606658550

`(A010008(n)+A008527(n))/2`
-/

namespace A010004.P2150049754606658550
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010008 n + A008527 n : ℚ) / 2

end

end A010004.P2150049754606658550

namespace A010004

/-- `(A010008(n)+A008527(n))/2` -/
def P2150049754606658550.Spec : Prop :=
  ∀ n, P2150049754606658550.a n = (A010004 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2150049754606658550.correct : P2150049754606658550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010004, Nat.add_sub_cancel, A010004.P2150049754606658550.a, A010004.P13947412662615547243.a, A008527, A008527.P465163722049944829.a, A010008, A010008.P3457364330003034057.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, 12, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 17, 17, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010004

/-! ## A010004.P560175305201988534

`(A010005(n)+A010003(n))/2`
-/

namespace A010004.P560175305201988534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010005 n + A010003 n : ℚ) / 2

end

end A010004.P560175305201988534

namespace A010004

/-- `(A010005(n)+A010003(n))/2` -/
def P560175305201988534.Spec : Prop :=
  ∀ n, P560175305201988534.a n = (A010004 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P560175305201988534.correct : P560175305201988534.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010004, Nat.add_sub_cancel, A010004.P560175305201988534.a, A010004.P13947412662615547243.a, A010003, A010003.P6836198914367904407.a, A010005, A010005.P4714991137652583790.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, 12, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 14, 14, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 10, 10, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010004

/-! ## A010004.P3243953392962690276

`(A010015(n)+A010000(n))/2`
-/

namespace A010004.P3243953392962690276
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010015 n + A010000 n : ℚ) / 2

end

end A010004.P3243953392962690276

namespace A010004

/-- `(A010015(n)+A010000(n))/2` -/
def P3243953392962690276.Spec : Prop :=
  ∀ n, P3243953392962690276.a n = (A010004 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P3243953392962690276.correct : P3243953392962690276.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010004, Nat.add_sub_cancel, A010004.P3243953392962690276.a, A010004.P13947412662615547243.a, A010000, A010000.P1819067532629414312.a, A010015, A010015.P13355791957574392326.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, 12, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 24, 24, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 0, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010004

/-! ## A010004.P3523250065133886047

`or(A152742(n), A152765(A152749(n)))`
-/

namespace A010004.P3523250065133886047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A152742 n) (A152765 (A152749 n).toNat)

end

end A010004.P3523250065133886047

namespace A010004

/-- `or(A152742(n), A152765(A152749(n)))` -/
def P3523250065133886047.Spec : Prop :=
  ∀ n, P3523250065133886047.a n = A010004 n

end A010004

/-! ## A010004.P13939937686076730764

`or(A152742(n), A152765(A152740(n)))`
-/

namespace A010004.P13939937686076730764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A152742 n) (A152765 (A152740 n).toNat)

end

end A010004.P13939937686076730764

namespace A010004

/-- `or(A152742(n), A152765(A152740(n)))` -/
def P13939937686076730764.Spec : Prop :=
  ∀ n, P13939937686076730764.a n = A010004 n

end A010004

/-! ## A010004.P15225184227819654286

`or(A152742(n), A152765(A152741(n)))`
-/

namespace A010004.P15225184227819654286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A152742 n) (A152765 (A152741 n).toNat)

end

end A010004.P15225184227819654286

namespace A010004

/-- `or(A152742(n), A152765(A152741(n)))` -/
def P15225184227819654286.Spec : Prop :=
  ∀ n, P15225184227819654286.a n = A010004 n

end A010004

/-!
# A010005: a(0) = 1, a(n) = 15*n^2 + 2 for n>0.

The programs for A010005, the canonical program `A010005.P4714991137652583790` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010005 has offset 0).

The definition of A010005 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010005.P4714991137652583790

`ogf((1+14x+14x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010005

/-- `ogf((1+14x+14x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P4714991137652583790.Spec : Prop :=
  ∀ n, P4714991137652583790.a n = A010005 n

theorem P4714991137652583790.correct : P4714991137652583790.Spec := by
  intro n
  simp only [A010005]

end A010005

/-! ## A010005.P800938162706742539

`floor((2/acot(2*n))²)-n²`
-/

namespace A010005.P800938162706742539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (2 * n : ℝ)) ^ 2⌋ - (n ^ 2 : ℤ)

end

end A010005.P800938162706742539

namespace A010005

/-- `floor((2/acot(2*n))²)-n²` -/
def P800938162706742539.Spec : Prop :=
  ∀ n, P800938162706742539.a n = A010005 n

end A010005

/-! ## A010005.P2595809061508129783

`2-C(col(n), n)+15*n²`
-/

namespace A010005.P2595809061508129783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose (SequenceMachineLib.triCol n) n : ℤ) + (15 * n ^ 2 : ℤ)

end

end A010005.P2595809061508129783

namespace A010005

/-- `2-C(col(n), n)+15*n²` -/
def P2595809061508129783.Spec : Prop :=
  ∀ n, P2595809061508129783.a n = A010005 n

end A010005

/-! ## A010005.P6649949726766557683

`2-C(floor(n/2), n)+15*n²`
-/

namespace A010005.P6649949726766557683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose ⌊(n : ℚ) / 2⌋.toNat n : ℤ) + (15 * n ^ 2 : ℤ)

end

end A010005.P6649949726766557683

namespace A010005

/-- `2-C(floor(n/2), n)+15*n²` -/
def P6649949726766557683.Spec : Prop :=
  ∀ n, P6649949726766557683.a n = A010005 n

end A010005

/-! ## A010005.P11670488506535268718

`round((3*n*10*n-1)/2)+2`
-/

namespace A010005.P11670488506535268718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((3 * n * (10 * n) : ℤ) - 1 : ℚ) / 2) + 2

end

end A010005.P11670488506535268718

namespace A010005

/-- `round((3*n*10*n-1)/2)+2` -/
def P11670488506535268718.Spec : Prop :=
  ∀ n, P11670488506535268718.a n = A010005 n

end A010005

/-! ## A010005.P2444053676968201096

`ceil((6/acot(n/2+n+n))²/15)`
-/

namespace A010005.P2444053676968201096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(6 / SequenceMachineLib.acot ((n : ℚ) / 2 + (n : ℚ) + (n : ℚ) : ℝ)) ^ 2 / 15⌉

end

end A010005.P2444053676968201096

namespace A010005

/-- `ceil((6/acot(n/2+n+n))²/15)` -/
def P2444053676968201096.Spec : Prop :=
  ∀ n, P2444053676968201096.a n = A010005 n

end A010005

/-! ## A010005.P11227252655026972503

`abs(round(3/acot(3*n)²)-12*n²)`
-/

namespace A010005.P11227252655026972503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2) - (12 * n ^ 2 : ℤ)|

end

end A010005.P11227252655026972503

namespace A010005

/-- `abs(round(3/acot(3*n)²)-12*n²)` -/
def P11227252655026972503.Spec : Prop :=
  ∀ n, P11227252655026972503.a n = A010005 n

end A010005

/-! ## A010005.P13485228679081852445

`floor((3*A005901(n)-1)/2)`
-/

namespace A010005.P13485228679081852445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * A005901 n - 1 : ℚ) / 2⌋

end

end A010005.P13485228679081852445

namespace A010005

/-- `floor((3*A005901(n)-1)/2)` -/
def P13485228679081852445.Spec : Prop :=
  ∀ n, P13485228679081852445.a n = A010005 n

end A010005

/-! ## A010005.P12781688438768790434

`(A010012(n)+A008527(n))/2`
-/

namespace A010005.P12781688438768790434
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010012 n + A008527 n : ℚ) / 2

end

end A010005.P12781688438768790434

namespace A010005

/-- `(A010012(n)+A008527(n))/2` -/
def P12781688438768790434.Spec : Prop :=
  ∀ n, P12781688438768790434.a n = (A010005 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P12781688438768790434.correct : P12781688438768790434.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010005, Nat.add_sub_cancel, A010005.P12781688438768790434.a, A010005.P4714991137652583790.a, A008527, A008527.P465163722049944829.a, A010012, A010012.P3236188719175987070.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 14, 14, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 21, 21, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010005

/-! ## A010005.P553997136730672796

`(A010007(n)+A010004(n))/2`
-/

namespace A010005.P553997136730672796
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010007 n + A010004 n : ℚ) / 2

end

end A010005.P553997136730672796

namespace A010005

/-- `(A010007(n)+A010004(n))/2` -/
def P553997136730672796.Spec : Prop :=
  ∀ n, P553997136730672796.a n = (A010005 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P553997136730672796.correct : P553997136730672796.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010005, Nat.add_sub_cancel, A010005.P553997136730672796.a, A010005.P4714991137652583790.a, A010004, A010004.P13947412662615547243.a, A010007, A010007.P8961903141937218078.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 14, 14, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 16, 16, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 12, 12, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010005

/-! ## A010005.P2201299560354798976

`(A010009(n)+A010003(n))/2`
-/

namespace A010005.P2201299560354798976
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010009 n + A010003 n : ℚ) / 2

end

end A010005.P2201299560354798976

namespace A010005

/-- `(A010009(n)+A010003(n))/2` -/
def P2201299560354798976.Spec : Prop :=
  ∀ n, P2201299560354798976.a n = (A010005 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2201299560354798976.correct : P2201299560354798976.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010005, Nat.add_sub_cancel, A010005.P2201299560354798976.a, A010005.P4714991137652583790.a, A010003, A010003.P6836198914367904407.a, A010009, A010009.P439040808029030833.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 14, 14, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 18, 18, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 10, 10, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010005

/-! ## A010005.P3918774811403162349

`abs((3*n)²-A005897(2*n))`
-/

namespace A010005.P3918774811403162349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((3 * n) ^ 2 : ℤ) - A005897 (2 * n)|

end

end A010005.P3918774811403162349

namespace A010005

/-- `abs((3*n)²-A005897(2*n))` -/
def P3918774811403162349.Spec : Prop :=
  ∀ n, P3918774811403162349.a n = A010005 n

end A010005

/-!
# A010006: Coordination sequence for C_3 lattice: a(n) = 16*n^2 + 2 (n>0), a(0)=1.

The programs for A010006, the canonical program `A010006.P5769748677517528426` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010006 has offset 0).

The definition of A010006 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010006.P9700956727741543266

`ogf((1+15x+15x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A010006.P9700956727741543266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 15, 15, 1] [1, -3, 3, -1] n

end

end A010006.P9700956727741543266

namespace A010006

/-- `ogf((1+15x+15x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P9700956727741543266.Spec : Prop :=
  ∀ n, P9700956727741543266.a n = A010006 n

/-- Found by the tactic `generating_function`. -/
theorem P9700956727741543266.correct : P9700956727741543266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010006, Nat.add_sub_cancel, A010006.P9700956727741543266.a, A010006.P5769748677517528426.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A010006

/-! ## A010006.P5769748677517528426

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=18, a(2)=66, a(3)=146`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010006

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P5769748677517528426.Spec : Prop :=
  ∀ n, P5769748677517528426.a n = A010006 n

theorem P5769748677517528426.correct : P5769748677517528426.Spec := by
  intro n
  simp only [A010006]

end A010006

/-! ## A010006.P11676219165289757439

`floor((2/acot(2*n))²)`
-/

namespace A010006.P11676219165289757439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (2 * n : ℝ)) ^ 2⌋

end

end A010006.P11676219165289757439

namespace A010006

/-- `floor((2/acot(2*n))²)` -/
def P11676219165289757439.Spec : Prop :=
  ∀ n, P11676219165289757439.a n = A010006 n

end A010006

/-! ## A010006.P4289079763959998273

`ceil(atan(n+1))+(4*n)²`
-/

namespace A010006.P4289079763959998273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan (n + 1 : ℝ)⌉ + ((4 * n) ^ 2 : ℤ)

end

end A010006.P4289079763959998273

namespace A010006

/-- `ceil(atan(n+1))+(4*n)²` -/
def P4289079763959998273.Spec : Prop :=
  ∀ n, P4289079763959998273.a n = A010006 n

end A010006

/-! ## A010006.P11212208639979472367

`ceil(n/(n+1))+(4*n)²+1`
-/

namespace A010006.P11212208639979472367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / (n + 1 : ℚ)⌉ + ((4 * n) ^ 2 : ℤ) + 1

end

end A010006.P11212208639979472367

namespace A010006

/-- `ceil(n/(n+1))+(4*n)²+1` -/
def P11212208639979472367.Spec : Prop :=
  ∀ n, P11212208639979472367.a n = A010006 n

end A010006

/-! ## A010006.P13098421401675394854

`record[(n+1)*xor(3, n-3)+n+3]`
-/

namespace A010006.P13098421401675394854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.xor 3 ((n : ℤ) - 3) + (n + 3 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010006.P13098421401675394854

namespace A010006

/-- `record[(n+1)*xor(3, n-3)+n+3]` -/
def P13098421401675394854.Spec : Prop :=
  ∀ n, P13098421401675394854.a n = A010006 n

end A010006

/-! ## A010006.P3408398296200658386

`xor((4*n)², A040000(n))`
-/

namespace A010006.P3408398296200658386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((4 * n) ^ 2 : ℤ) (A040000 n)

end

end A010006.P3408398296200658386

namespace A010006

/-- `xor((4*n)², A040000(n))` -/
def P3408398296200658386.Spec : Prop :=
  ∀ n, P3408398296200658386.a n = A010006 n

end A010006

/-! ## A010006.P2127323637484702769

`A040000(n)*A081585(n)`
-/

namespace A010006.P2127323637484702769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A081585 n

end

end A010006.P2127323637484702769

namespace A010006

/-- `A040000(n)*A081585(n)` -/
def P2127323637484702769.Spec : Prop :=
  ∀ n, P2127323637484702769.a n = A010006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2127323637484702769.correct : P2127323637484702769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010006] [A010006.P2127323637484702769.a, A010006.P5769748677517528426.a] [A040000, A040000.P13981935369101830614.a, A081585, A081585.P16109978161650450954.a]

end A010006

/-! ## A010006.P8833126823830512572

`A005899(2*n)`
-/

namespace A010006.P8833126823830512572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005899 (2 * n)

end

end A010006.P8833126823830512572

namespace A010006

/-- `A005899(2*n)` -/
def P8833126823830512572.Spec : Prop :=
  ∀ n, P8833126823830512572.a n = A010006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8833126823830512572.correct : P8833126823830512572.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010006] [A010006.P8833126823830512572.a, A010006.P5769748677517528426.a] [A005899, A005899.P4162979677913820766.a]

end A010006

/-! ## A010006.P18445661108673597768

`A040000(n)*A058331(2*n)`
-/

namespace A010006.P18445661108673597768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A058331 (2 * n)

end

end A010006.P18445661108673597768

namespace A010006

/-- `A040000(n)*A058331(2*n)` -/
def P18445661108673597768.Spec : Prop :=
  ∀ n, P18445661108673597768.a n = A010006 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18445661108673597768.correct : P18445661108673597768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010006] [A010006.P18445661108673597768.a, A010006.P5769748677517528426.a] [A040000, A040000.P13981935369101830614.a, A058331, A058331.P11448505833250118096.a]

end A010006

/-! ## A010006.P15726227687527549046

`A160842(A008574(n))`
-/

namespace A010006.P15726227687527549046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160842 (A008574 n).toNat

end

end A010006.P15726227687527549046

namespace A010006

/-- `A160842(A008574(n))` -/
def P15726227687527549046.Spec : Prop :=
  ∀ n, P15726227687527549046.a n = A010006 n

end A010006

/-! ## A010006.P5498169323100121974

`A086955(A014681(4*n))`
-/

namespace A010006.P5498169323100121974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086955 (A014681 (4 * n)).toNat

end

end A010006.P5498169323100121974

namespace A010006

/-- `A086955(A014681(4*n))` -/
def P5498169323100121974.Spec : Prop :=
  ∀ n, P5498169323100121974.a n = A010006 n

end A010006

/-! ## A010006.P13142686727000353361

`A010000(4*n)`
-/

namespace A010006.P13142686727000353361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010000 (4 * n)

end

end A010006.P13142686727000353361

namespace A010006

/-- `A010000(4*n)` -/
def P13142686727000353361.Spec : Prop :=
  ∀ n, P13142686727000353361.a n = A010006 n

end A010006

/-! ## A010006.P3044692618433585379

`A066714(4*n)`
-/

namespace A010006.P3044692618433585379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066714 (4 * n)

end

end A010006.P3044692618433585379

namespace A010006

/-- `A066714(4*n)` -/
def P3044692618433585379.Spec : Prop :=
  ∀ n, P3044692618433585379.a n = A010006 n

end A010006

/-! ## A010006.P3194256831503042917

`A028309(A017077(n))`
-/

namespace A010006.P3194256831503042917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028309 (A017077 n).toNat

end

end A010006.P3194256831503042917

namespace A010006

/-- `A028309(A017077(n))` -/
def P3194256831503042917.Spec : Prop :=
  ∀ n, P3194256831503042917.a n = A010006 n

end A010006

/-!
# A010007: a(0) = 1, a(n) = 17*n^2 + 2 for n>0.

The programs for A010007, the canonical program `A010007.P8961903141937218078` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010007 has offset 0).

The definition of A010007 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010007.P8961903141937218078

`ogf((1+16x+16x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010007

/-- `ogf((1+16x+16x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P8961903141937218078.Spec : Prop :=
  ∀ n, P8961903141937218078.a n = A010007 n

theorem P8961903141937218078.correct : P8961903141937218078.Spec := by
  intro n
  simp only [A010007]

end A010007

/-! ## A010007.P16561505994334663419

`floor((2/acot(2*n))²)+n²`
-/

namespace A010007.P16561505994334663419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 / SequenceMachineLib.acot (2 * n : ℝ)) ^ 2⌋ + (n ^ 2 : ℤ)

end

end A010007.P16561505994334663419

namespace A010007

/-- `floor((2/acot(2*n))²)+n²` -/
def P16561505994334663419.Spec : Prop :=
  ∀ n, P16561505994334663419.a n = A010007 n

end A010007

/-! ## A010007.P7416720687141072858

`ceil(2/acot(3*n)²)-n²`
-/

namespace A010007.P7416720687141072858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2⌉ - (n ^ 2 : ℤ)

end

end A010007.P7416720687141072858

namespace A010007

/-- `ceil(2/acot(3*n)²)-n²` -/
def P7416720687141072858.Spec : Prop :=
  ∀ n, P7416720687141072858.a n = A010007 n

end A010007

/-! ## A010007.P12664740621073203296

`n²+ceil(n/(n+1))+(4*n)²+1`
-/

namespace A010007.P12664740621073203296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (⌈(n : ℚ) / (n + 1 : ℚ)⌉ + ((4 * n) ^ 2 : ℤ) + 1)

end

end A010007.P12664740621073203296

namespace A010007

/-- `n²+ceil(n/(n+1))+(4*n)²+1` -/
def P12664740621073203296.Spec : Prop :=
  ∀ n, P12664740621073203296.a n = A010007 n

end A010007

/-! ## A010007.P5484375384616130144

`xor(A040000(n), A244630(n))`
-/

namespace A010007.P5484375384616130144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A040000 n) (A244630 n)

end

end A010007.P5484375384616130144

namespace A010007

/-- `xor(A040000(n), A244630(n))` -/
def P5484375384616130144.Spec : Prop :=
  ∀ n, P5484375384616130144.a n = A010007 n

end A010007

/-! ## A010007.P10863243142727019242

`or(A000122(A000120(n)²), A244630(n))`
-/

namespace A010007.P10863243142727019242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000122 (A000120 n ^ 2).toNat) (A244630 n)

end

end A010007.P10863243142727019242

namespace A010007

/-- `or(A000122(A000120(n)²), A244630(n))` -/
def P10863243142727019242.Spec : Prop :=
  ∀ n, P10863243142727019242.a n = A010007 n

end A010007

/-! ## A010007.P10230482834906717250

`or(gcd(2, A008904(2*n+1)), A244630(n))`
-/

namespace A010007.P10230482834906717250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Int.gcd 2 (A008904 (2 * n + 1)) : ℤ) (A244630 n)

end

end A010007.P10230482834906717250

namespace A010007

/-- `or(gcd(2, A008904(2*n+1)), A244630(n))` -/
def P10230482834906717250.Spec : Prop :=
  ∀ n, P10230482834906717250.a n = A010007 n

end A010007

/-! ## A010007.P2998223348106176726

`∑[A284672(a(n-1))]` with `a(0)=1`
-/

namespace A010007.P2998223348106176726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A284672 (f1 (n - 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010007.P2998223348106176726

namespace A010007

/-- `∑[A284672(a(n-1))]` -/
def P2998223348106176726.Spec : Prop :=
  ∀ n, P2998223348106176726.a n = A010007 n

end A010007

/-! ## A010007.P235779428196709368

`or(A000122(A246277(n+1)²), A244630(n))`
-/

namespace A010007.P235779428196709368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000122 (A246277 (n + 1) ^ 2).toNat) (A244630 n)

end

end A010007.P235779428196709368

namespace A010007

/-- `or(A000122(A246277(n+1)²), A244630(n))` -/
def P235779428196709368.Spec : Prop :=
  ∀ n, P235779428196709368.a n = A010007 n

end A010007

/-! ## A010007.P8886696902570440728

`xor(gcd(2, A000984(n)), A244630(n))`
-/

namespace A010007.P8886696902570440728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Int.gcd 2 (A000984 n) : ℤ) (A244630 n)

end

end A010007.P8886696902570440728

namespace A010007

/-- `xor(gcd(2, A000984(n)), A244630(n))` -/
def P8886696902570440728.Spec : Prop :=
  ∀ n, P8886696902570440728.a n = A010007 n

end A010007

/-! ## A010007.P4887468808444508223

`or(A000122(n²), A244630(n))`
-/

namespace A010007.P4887468808444508223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000122 (n ^ 2)) (A244630 n)

end

end A010007.P4887468808444508223

namespace A010007

/-- `or(A000122(n²), A244630(n))` -/
def P4887468808444508223.Spec : Prop :=
  ∀ n, P4887468808444508223.a n = A010007 n

end A010007

/-!
# A010008: a(0) = 1, a(n) = 18*n^2 + 2 for n>0.

The programs for A010008, the canonical program `A010008.P3457364330003034057` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010008 has offset 0).

The definition of A010008 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010008.P3457364330003034057

`ogf((1+17x+17x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010008

/-- `ogf((1+17x+17x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P3457364330003034057.Spec : Prop :=
  ∀ n, P3457364330003034057.a n = A010008 n

theorem P3457364330003034057.correct : P3457364330003034057.Spec := by
  intro n
  simp only [A010008]

end A010008

/-! ## A010008.P13323257043492684016

`ceil(2/acot(3*n)²)`
-/

namespace A010008.P13323257043492684016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2⌉

end

end A010008.P13323257043492684016

namespace A010008

/-- `ceil(2/acot(3*n)²)` -/
def P13323257043492684016.Spec : Prop :=
  ∀ n, P13323257043492684016.a n = A010008 n

end A010008

/-! ## A010008.P14793257350236112295

`((3*n)²+1)*lcm(2, n^C(2, a(n-1)))` with `a(0)=1`
-/

namespace A010008.P14793257350236112295
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  ((3 * n) ^ 2 + 1) * Nat.lcm 2 (n ^ Nat.choose 2 (a (n - 1)))

end

end A010008.P14793257350236112295

namespace A010008

/-- `((3*n)²+1)*lcm(2, n^C(2, a(n-1)))` -/
def P14793257350236112295.Spec : Prop :=
  ∀ n, (P14793257350236112295.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P7347664314979273612

`Δ[floor((2*n)²/(2*n+1))^3]+n²-(2*n)²-3*n²`
-/

namespace A010008.P7347664314979273612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n ^ 2 : ℤ) - ((2 * n) ^ 2 : ℤ) - (3 * n ^ 2 : ℤ)

end

end A010008.P7347664314979273612

namespace A010008

/-- `Δ[floor((2*n)²/(2*n+1))^3]+n²-(2*n)²-3*n²` -/
def P7347664314979273612.Spec : Prop :=
  ∀ n, P7347664314979273612.a n = A010008 n

end A010008

/-! ## A010008.P7634751915018749982

`A008355(n)/(n²+1)`
-/

namespace A010008.P7634751915018749982
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008355 n : ℚ) / (n ^ 2 + 1 : ℚ)

end

end A010008.P7634751915018749982

namespace A010008

/-- `A008355(n)/(n²+1)` -/
def P7634751915018749982.Spec : Prop :=
  ∀ n, P7634751915018749982.a n = (A010008 n : ℚ)

end A010008

/-! ## A010008.P16681724193525806573

`abs(3*n²-A010011(n))`
-/

namespace A010008.P16681724193525806573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n ^ 2 : ℤ) - A010011 n|

end

end A010008.P16681724193525806573

namespace A010008

/-- `abs(3*n²-A010011(n))` -/
def P16681724193525806573.Spec : Prop :=
  ∀ n, P16681724193525806573.a n = A010008 n

end A010008

/-! ## A010008.P18279526932313399679

`lcm(A247792(n), A382713(n))`
-/

namespace A010008.P18279526932313399679
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A247792 n) (A382713 n)

end

end A010008.P18279526932313399679

namespace A010008

/-- `lcm(A247792(n), A382713(n))` -/
def P18279526932313399679.Spec : Prop :=
  ∀ n, (P18279526932313399679.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P7746620267662272014

`(A010016(n)+A005901(n))/2`
-/

namespace A010008.P7746620267662272014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010016 n + A005901 n : ℚ) / 2

end

end A010008.P7746620267662272014

namespace A010008

/-- `(A010016(n)+A005901(n))/2` -/
def P7746620267662272014.Spec : Prop :=
  ∀ n, P7746620267662272014.a n = (A010008 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P7746620267662272014.correct : P7746620267662272014.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010008, Nat.add_sub_cancel, A010008.P7746620267662272014.a, A010008.P3457364330003034057.a, A005901, A005901.P9680993664205733330.a, A010016, A010016.P14773369281335298448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 17, 17, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 25, 25, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 9, 9, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010008

/-! ## A010008.P847977666823088575

`A009946(2*n)`
-/

namespace A010008.P847977666823088575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 (2 * n)

end

end A010008.P847977666823088575

namespace A010008

/-- `A009946(2*n)` -/
def P847977666823088575.Spec : Prop :=
  ∀ n, P847977666823088575.a n = A010008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P847977666823088575.correct : P847977666823088575.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010008] [A010008.P847977666823088575.a, A010008.P3457364330003034057.a] [A009946, A009946.P18323634591044186742.a]

end A010008

/-! ## A010008.P5371796115687176102

`A005893(3*n)`
-/

namespace A010008.P5371796115687176102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005893 (3 * n)

end

end A010008.P5371796115687176102

namespace A010008

/-- `A005893(3*n)` -/
def P5371796115687176102.Spec : Prop :=
  ∀ n, P5371796115687176102.a n = A010008 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5371796115687176102.correct : P5371796115687176102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010008] [A010008.P5371796115687176102.a, A010008.P3457364330003034057.a] [A005893, A005893.P12560717778126936227.a]

end A010008

/-! ## A010008.P11841865220785008388

`∩[A005893(n), A009946(n)]`
-/

namespace A010008.P11841865220785008388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005893 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010008.P11841865220785008388

namespace A010008

/-- `∩[A005893(n), A009946(n)]` -/
def P11841865220785008388.Spec : Prop :=
  ∀ n, (P11841865220785008388.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P1714690702750077862

`A105343(6*n)`
-/

namespace A010008.P1714690702750077862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105343 (6 * n)

end

end A010008.P1714690702750077862

namespace A010008

/-- `A105343(6*n)` -/
def P1714690702750077862.Spec : Prop :=
  ∀ n, P1714690702750077862.a n = A010008 n

end A010008

/-! ## A010008.P3277080998557735314

`A092534(A016921(n))`
-/

namespace A010008.P3277080998557735314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092534 (A016921 n).toNat

end

end A010008.P3277080998557735314

namespace A010008

/-- `A092534(A016921(n))` -/
def P3277080998557735314.Spec : Prop :=
  ∀ n, P3277080998557735314.a n = A010008 n

end A010008

/-! ## A010008.P8935784835218919762

`A236283(A008458(n))`
-/

namespace A010008.P8935784835218919762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236283 (A008458 n).toNat

end

end A010008.P8935784835218919762

namespace A010008

/-- `A236283(A008458(n))` -/
def P8935784835218919762.Spec : Prop :=
  ∀ n, P8935784835218919762.a n = A010008 n

end A010008

/-! ## A010008.P10020877662457598071

`A340528(A271114(n))`
-/

namespace A010008.P10020877662457598071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340528 (A271114 n).toNat

end

end A010008.P10020877662457598071

namespace A010008

/-- `A340528(A271114(n))` -/
def P10020877662457598071.Spec : Prop :=
  ∀ n, P10020877662457598071.a n = A010008 n

end A010008

/-! ## A010008.P1809762446281876085

`∩[A009946(n), A105343(n)]`
-/

namespace A010008.P1809762446281876085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105343 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010008.P1809762446281876085

namespace A010008

/-- `∩[A009946(n), A105343(n)]` -/
def P1809762446281876085.Spec : Prop :=
  ∀ n, (P1809762446281876085.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P10756240941431090309

`∩[A009946(n), A267459(n)]`
-/

namespace A010008.P10756240941431090309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267459 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010008.P10756240941431090309

namespace A010008

/-- `∩[A009946(n), A267459(n)]` -/
def P10756240941431090309.Spec : Prop :=
  ∀ n, (P10756240941431090309.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P4875597053780140490

`∩[A236283(n+1), A009946(n)]`
-/

namespace A010008.P4875597053780140490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236283 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010008.P4875597053780140490

namespace A010008

/-- `∩[A236283(n+1), A009946(n)]` -/
def P4875597053780140490.Spec : Prop :=
  ∀ n, (P4875597053780140490.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P15810403803291920113

`∩[A340528(n+1), A009946(n)]`
-/

namespace A010008.P15810403803291920113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340528 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010008.P15810403803291920113

namespace A010008

/-- `∩[A340528(n+1), A009946(n)]` -/
def P15810403803291920113.Spec : Prop :=
  ∀ n, (P15810403803291920113.a n : ℤ) = A010008 n

end A010008

/-! ## A010008.P6394262375575824760

`∩[A397042(n+1), A009946(n)]`
-/

namespace A010008.P6394262375575824760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397042 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009946 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010008.P6394262375575824760

namespace A010008

/-- `∩[A397042(n+1), A009946(n)]` -/
def P6394262375575824760.Spec : Prop :=
  ∀ n, (P6394262375575824760.a n : ℤ) = A010008 n

end A010008

/-!
# A010009: a(0) = 1, a(n) = 19*n^2 + 2 for n>0.

The programs for A010009, the canonical program `A010009.P439040808029030833` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010009 has offset 0).

The definition of A010009 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010009.P439040808029030833

`ogf((1+18x+18x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010009

/-- `ogf((1+18x+18x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P439040808029030833.Spec : Prop :=
  ∀ n, P439040808029030833.a n = A010009 n

theorem P439040808029030833.correct : P439040808029030833.Spec := by
  intro n
  simp only [A010009]

end A010009

/-! ## A010009.P9418211965026060940

`ceil(2/acot(3*n)²)+n²`
-/

namespace A010009.P9418211965026060940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2⌉ + (n ^ 2 : ℤ)

end

end A010009.P9418211965026060940

namespace A010009

/-- `ceil(2/acot(3*n)²)+n²` -/
def P9418211965026060940.Spec : Prop :=
  ∀ n, P9418211965026060940.a n = A010009 n

end A010009

/-! ## A010009.P3094044320595005444

`19*n²-(T(1, 3)-2)` with `a(0)=1`
-/

namespace A010009.P3094044320595005444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (19 * n ^ 2 : ℤ) - (SequenceMachineLib.triAt a 1 3 - 2)

end

end A010009.P3094044320595005444

namespace A010009

/-- `19*n²-(T(1, 3)-2)` -/
def P3094044320595005444.Spec : Prop :=
  ∀ n, P3094044320595005444.a n = A010009 n

end A010009

/-! ## A010009.P7499749282540507796

`Δ[C(abs(1-4*n), 3)]-13*n²`
-/

namespace A010009.P7499749282540507796
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - (4 * n : ℤ)|.toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (13 * n ^ 2 : ℤ)

end

end A010009.P7499749282540507796

namespace A010009

/-- `Δ[C(abs(1-4*n), 3)]-13*n²` -/
def P7499749282540507796.Spec : Prop :=
  ∀ n, P7499749282540507796.a n = A010009 n

end A010009

/-! ## A010009.P9017451196181395428

`Δ[floor((2*n)²/(2*n+1))^3]+n²-6*n²`
-/

namespace A010009.P9017451196181395428
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n ^ 2 : ℤ) - (6 * n ^ 2 : ℤ)

end

end A010009.P9017451196181395428

namespace A010009

/-- `Δ[floor((2*n)²/(2*n+1))^3]+n²-6*n²` -/
def P9017451196181395428.Spec : Prop :=
  ∀ n, P9017451196181395428.a n = A010009 n

end A010009

/-! ## A010009.P1615556315417858936

`ceil(sqrt(A064415(n+1)+(19*n²+1)²+n))`
-/

namespace A010009.P1615556315417858936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A064415 (n + 1) + ((19 * n ^ 2 + 1) ^ 2 + n : ℤ) : ℝ)⌉

end

end A010009.P1615556315417858936

namespace A010009

/-- `ceil(sqrt(A064415(n+1)+(19*n²+1)²+n))` -/
def P1615556315417858936.Spec : Prop :=
  ∀ n, P1615556315417858936.a n = A010009 n

end A010009

/-! ## A010009.P14441695609373809060

`A008000(3*n)`
-/

namespace A010009.P14441695609373809060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008000 (3 * n)

end

end A010009.P14441695609373809060

namespace A010009

/-- `A008000(3*n)` -/
def P14441695609373809060.Spec : Prop :=
  ∀ n, P14441695609373809060.a n = A010009 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14441695609373809060.correct : P14441695609373809060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010009] [A010009.P14441695609373809060.a, A010009.P439040808029030833.a] [A008000, A008000.P7378627453975402357.a]

end A010009

/-! ## A010009.P9204794651697076024

`A319702(A158593(n))`
-/

namespace A010009.P9204794651697076024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319702 (A158593 n).toNat

end

end A010009.P9204794651697076024

namespace A010009

/-- `A319702(A158593(n))` -/
def P9204794651697076024.Spec : Prop :=
  ∀ n, P9204794651697076024.a n = A010009 n

end A010009

/-!
# A010010: a(0) = 1, a(n) = 20*n^2 + 2 for n>0.

The programs for A010010, the canonical program `A010010.P5897698355536724790` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010010 has offset 0).

The definition of A010010 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010010.P5897698355536724790

`ogf((1+19x+19x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010010

/-- `ogf((1+19x+19x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P5897698355536724790.Spec : Prop :=
  ∀ n, P5897698355536724790.a n = A010010 n

theorem P5897698355536724790.correct : P5897698355536724790.Spec := by
  intro n
  simp only [A010010]

end A010010

/-! ## A010010.P2349105762916980410

`1+ceil(n/(1+n))+20*n²`
-/

namespace A010010.P2349105762916980410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌈(n : ℚ) / (1 + n : ℚ)⌉ + (20 * n ^ 2 : ℤ)

end

end A010010.P2349105762916980410

namespace A010010

/-- `1+ceil(n/(1+n))+20*n²` -/
def P2349105762916980410.Spec : Prop :=
  ∀ n, P2349105762916980410.a n = A010010 n

end A010010

/-! ## A010010.P7255373925509877754

`ceil((A010022(n)+1)/2)`
-/

namespace A010010.P7255373925509877754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A010022 n + 1 : ℚ) / 2⌉

end

end A010010.P7255373925509877754

namespace A010010

/-- `ceil((A010022(n)+1)/2)` -/
def P7255373925509877754.Spec : Prop :=
  ∀ n, P7255373925509877754.a n = A010010 n

end A010010

/-! ## A010010.P12555532639247127904

`A040000(n)*A158187(n)`
-/

namespace A010010.P12555532639247127904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A158187 n

end

end A010010.P12555532639247127904

namespace A010010

/-- `A040000(n)*A158187(n)` -/
def P12555532639247127904.Spec : Prop :=
  ∀ n, P12555532639247127904.a n = A010010 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12555532639247127904.correct : P12555532639247127904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010010] [A010010.P12555532639247127904.a, A010010.P5897698355536724790.a] [A040000, A040000.P13981935369101830614.a, A158187, A158187.P2080251887677523797.a]

end A010010

/-! ## A010010.P156033465809722565

`xor(A040000(n), A195322(n))`
-/

namespace A010010.P156033465809722565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A040000 n) (A195322 n)

end

end A010010.P156033465809722565

namespace A010010

/-- `xor(A040000(n), A195322(n))` -/
def P156033465809722565.Spec : Prop :=
  ∀ n, P156033465809722565.a n = A010010 n

end A010010

/-! ## A010010.P6357923661927109433

`xor(A067824(A244080(n+1)), A195322(n))`
-/

namespace A010010.P6357923661927109433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A067824 (A244080 (n + 1)).toNat) (A195322 n)

end

end A010010.P6357923661927109433

namespace A010010

/-- `xor(A067824(A244080(n+1)), A195322(n))` -/
def P6357923661927109433.Spec : Prop :=
  ∀ n, P6357923661927109433.a n = A010010 n

end A010010

/-! ## A010010.P4559548415806011986

`A009925(2*n)`
-/

namespace A010010.P4559548415806011986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009925 (2 * n)

end

end A010010.P4559548415806011986

namespace A010010

/-- `A009925(2*n)` -/
def P4559548415806011986.Spec : Prop :=
  ∀ n, P4559548415806011986.a n = A010010 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4559548415806011986.correct : P4559548415806011986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010010] [A010010.P4559548415806011986.a, A010010.P5897698355536724790.a] [A009925, A009925.P18242165070490235488.a]

end A010010

/-! ## A010010.P8691071689740529013

`A010001(2*n)`
-/

namespace A010010.P8691071689740529013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010001 (2 * n)

end

end A010010.P8691071689740529013

namespace A010010

/-- `A010001(2*n)` -/
def P8691071689740529013.Spec : Prop :=
  ∀ n, P8691071689740529013.a n = A010010 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8691071689740529013.correct : P8691071689740529013.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010010] [A010010.P8691071689740529013.a, A010010.P5897698355536724790.a] [A010001, A010001.P11700790750139267510.a]

end A010010

/-! ## A010010.P1856248768193620226

`Δ[A004068(A004273(n))]`
-/

namespace A010010.P1856248768193620226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004068 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010010.P1856248768193620226

namespace A010010

/-- `Δ[A004068(A004273(n))]` -/
def P1856248768193620226.Spec : Prop :=
  ∀ n, P1856248768193620226.a n = A010010 n

end A010010

/-! ## A010010.P2228882499769839058

`record[A010001(A129760(n+1))]`
-/

namespace A010010.P2228882499769839058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010001 (A129760 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010010.P2228882499769839058

namespace A010010

/-- `record[A010001(A129760(n+1))]` -/
def P2228882499769839058.Spec : Prop :=
  ∀ n, P2228882499769839058.a n = A010010 n

end A010010

/-! ## A010010.P9057968396966839750

`A008255(3*n)`
-/

namespace A010010.P9057968396966839750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008255 (3 * n)

end

end A010010.P9057968396966839750

namespace A010010

/-- `A008255(3*n)` -/
def P9057968396966839750.Spec : Prop :=
  ∀ n, P9057968396966839750.a n = A010010 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9057968396966839750.correct : P9057968396966839750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010010] [A010010.P9057968396966839750.a, A010010.P5897698355536724790.a] [A008255, A008255.P2196277972984046333.a]

end A010010

/-! ## A010010.P17624616630884896240

`∩[A008255(n), A010001(n)]`
-/

namespace A010010.P17624616630884896240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008255 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010001 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010010.P17624616630884896240

namespace A010010

/-- `∩[A008255(n), A010001(n)]` -/
def P17624616630884896240.Spec : Prop :=
  ∀ n, (P17624616630884896240.a n : ℤ) = A010010 n

end A010010

/-! ## A010010.P9336662447512538694

`A017281(n²)*A040000(n)`
-/

namespace A010010.P9336662447512538694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017281 (n ^ 2) * A040000 n

end

end A010010.P9336662447512538694

namespace A010010

/-- `A017281(n²)*A040000(n)` -/
def P9336662447512538694.Spec : Prop :=
  ∀ n, P9336662447512538694.a n = A010010 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9336662447512538694.correct : P9336662447512538694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010010] [A010010.P9336662447512538694.a, A010010.P5897698355536724790.a] [A017281, A017281.P12372910670058171543.a, A040000, A040000.P13981935369101830614.a]

end A010010

/-!
# A010011: a(0) = 1, a(n) = 21*n^2 + 2 for n>0.

The programs for A010011, the canonical program `A010011.P16070147969316040611` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010011 has offset 0).

The definition of A010011 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010011.P16070147969316040611

`ogf((1+20x+20x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010011

/-- `ogf((1+20x+20x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P16070147969316040611.Spec : Prop :=
  ∀ n, P16070147969316040611.a n = A010011 n

theorem P16070147969316040611.correct : P16070147969316040611.Spec := by
  intro n
  simp only [A010011]

end A010011

/-! ## A010011.P17316514942084424294

`a(and(2, n²))+1+21*n²` with `a(0)=1`
-/

namespace A010011.P17316514942084424294
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (Nat.land 2 (n ^ 2)) + 1 + 21 * n ^ 2

end

end A010011.P17316514942084424294

namespace A010011

/-- `a(and(2, n²))+1+21*n²` -/
def P17316514942084424294.Spec : Prop :=
  ∀ n, (P17316514942084424294.a n : ℤ) = A010011 n

end A010011

/-! ## A010011.P6616286060803376937

`2^(n²%(n+1))+21*n²`
-/

namespace A010011.P6616286060803376937
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n ^ 2 % (n + 1)) + 21 * n ^ 2

end

end A010011.P6616286060803376937

namespace A010011

/-- `2^(n²%(n+1))+21*n²` -/
def P6616286060803376937.Spec : Prop :=
  ∀ n, (P6616286060803376937.a n : ℤ) = A010011 n

end A010011

/-! ## A010011.P12688611158165500856

`1+floor(2*n/(n+1))+21*n²`
-/

namespace A010011.P12688611158165500856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(2 * n : ℚ) / (n + 1 : ℚ)⌋ + (21 * n ^ 2 : ℤ)

end

end A010011.P12688611158165500856

namespace A010011

/-- `1+floor(2*n/(n+1))+21*n²` -/
def P12688611158165500856.Spec : Prop :=
  ∀ n, P12688611158165500856.a n = A010011 n

end A010011

/-! ## A010011.P6722814371134343682

`xor(A040000(n), A064762(n))`
-/

namespace A010011.P6722814371134343682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A040000 n) (A064762 n)

end

end A010011.P6722814371134343682

namespace A010011

/-- `xor(A040000(n), A064762(n))` -/
def P6722814371134343682.Spec : Prop :=
  ∀ n, P6722814371134343682.a n = A010011 n

end A010011

/-! ## A010011.P13024022881034409329

`floor((2+A007899(2*n))/2)`
-/

namespace A010011.P13024022881034409329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 + A007899 (2 * n) : ℚ) / 2⌋

end

end A010011.P13024022881034409329

namespace A010011

/-- `floor((2+A007899(2*n))/2)` -/
def P13024022881034409329.Spec : Prop :=
  ∀ n, P13024022881034409329.a n = A010011 n

end A010011

/-! ## A010011.P15966531126828093606

`or(A040000(n), A195049(2*n))`
-/

namespace A010011.P15966531126828093606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A040000 n) (A195049 (2 * n))

end

end A010011.P15966531126828093606

namespace A010011

/-- `or(A040000(n), A195049(2*n))` -/
def P15966531126828093606.Spec : Prop :=
  ∀ n, P15966531126828093606.a n = A010011 n

end A010011

/-! ## A010011.P14215157041881636345

`or(A000005(A091382(n+1)), A195049(2*n))`
-/

namespace A010011.P14215157041881636345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000005 (A091382 (n + 1)).toNat) (A195049 (2 * n))

end

end A010011.P14215157041881636345

namespace A010011

/-- `or(A000005(A091382(n+1)), A195049(2*n))` -/
def P14215157041881636345.Spec : Prop :=
  ∀ n, P14215157041881636345.a n = A010011 n

end A010011

/-! ## A010011.P13214541791760723802

`xor(A064762(n), A143432(4*n))`
-/

namespace A010011.P13214541791760723802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A064762 n) (A143432 (4 * n))

end

end A010011.P13214541791760723802

namespace A010011

/-- `xor(A064762(n), A143432(4*n))` -/
def P13214541791760723802.Spec : Prop :=
  ∀ n, P13214541791760723802.a n = A010011 n

end A010011

/-!
# A010012: a(0) = 1, a(n) = 22*n^2 + 2 for n>0.

The programs for A010012, the canonical program `A010012.P3236188719175987070` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010012 has offset 0).

The definition of A010012 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010012.P3236188719175987070

`ogf((1+21x+21x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010012

/-- `ogf((1+21x+21x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P3236188719175987070.Spec : Prop :=
  ∀ n, P3236188719175987070.a n = A010012 n

theorem P3236188719175987070.correct : P3236188719175987070.Spec := by
  intro n
  simp only [A010012]

end A010012

/-! ## A010012.P1238539700957815316

`Δ[floor((2*n)²/(2*n+1))^3]+n²-3*n²`
-/

namespace A010012.P1238539700957815316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n ^ 2 : ℤ) - (3 * n ^ 2 : ℤ)

end

end A010012.P1238539700957815316

namespace A010012

/-- `Δ[floor((2*n)²/(2*n+1))^3]+n²-3*n²` -/
def P1238539700957815316.Spec : Prop :=
  ∀ n, P1238539700957815316.a n = A010012 n

end A010012

/-! ## A010012.P10767925836627719028

`A054275(2*n)`
-/

namespace A010012.P10767925836627719028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054275 (2 * n)

end

end A010012.P10767925836627719028

namespace A010012

/-- `A054275(2*n)` -/
def P10767925836627719028.Spec : Prop :=
  ∀ n, P10767925836627719028.a n = A010012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10767925836627719028.correct : P10767925836627719028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010012] [A010012.P10767925836627719028.a, A010012.P3236188719175987070.a] [A054275, A054275.P16507263762178672501.a]

end A010012

/-! ## A010012.P17157499997734660493

`record[A054275(n)/(-1)^n]`
-/

namespace A010012.P17157499997734660493
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054275 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010012.P17157499997734660493

namespace A010012

/-- `record[A054275(n)/(-1)^n]` -/
def P17157499997734660493.Spec : Prop :=
  ∀ n, P17157499997734660493.a n = (A010012 n : ℚ)

end A010012

/-! ## A010012.P2436784134434880373

`A008258(3*n)`
-/

namespace A010012.P2436784134434880373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008258 (3 * n)

end

end A010012.P2436784134434880373

namespace A010012

/-- `A008258(3*n)` -/
def P2436784134434880373.Spec : Prop :=
  ∀ n, P2436784134434880373.a n = A010012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2436784134434880373.correct : P2436784134434880373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010012] [A010012.P2436784134434880373.a, A010012.P3236188719175987070.a] [A008258, A008258.P9014836012206253401.a]

end A010012

/-! ## A010012.P10269635207109416331

`A008259(3*n)`
-/

namespace A010012.P10269635207109416331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008259 (3 * n)

end

end A010012.P10269635207109416331

namespace A010012

/-- `A008259(3*n)` -/
def P10269635207109416331.Spec : Prop :=
  ∀ n, P10269635207109416331.a n = A010012 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10269635207109416331.correct : P10269635207109416331.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010012] [A010012.P10269635207109416331.a, A010012.P3236188719175987070.a] [A008259, A008259.P11193004008776569791.a]

end A010012

/-! ## A010012.P6309753471411901425

`∩[A008258(n), A054275(n)]`
-/

namespace A010012.P6309753471411901425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008258 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010012.P6309753471411901425

namespace A010012

/-- `∩[A008258(n), A054275(n)]` -/
def P6309753471411901425.Spec : Prop :=
  ∀ n, (P6309753471411901425.a n : ℤ) = A010012 n

end A010012

/-! ## A010012.P17134215918482404899

`∩[A008259(n), A054275(n)]`
-/

namespace A010012.P17134215918482404899
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008259 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A010012.P17134215918482404899

namespace A010012

/-- `∩[A008259(n), A054275(n)]` -/
def P17134215918482404899.Spec : Prop :=
  ∀ n, (P17134215918482404899.a n : ℤ) = A010012 n

end A010012

/-! ## A010012.P2651374064099044737

`∑[A106252(A101103(n+1))]`
-/

namespace A010012.P2651374064099044737
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106252 (A101103 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010012.P2651374064099044737

namespace A010012

/-- `∑[A106252(A101103(n+1))]` -/
def P2651374064099044737.Spec : Prop :=
  ∀ n, P2651374064099044737.a n = A010012 n

end A010012

/-! ## A010012.P6271854328455804230

`A319714(A005903(n))`
-/

namespace A010012.P6271854328455804230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319714 (A005903 n).toNat

end

end A010012.P6271854328455804230

namespace A010012

/-- `A319714(A005903(n))` -/
def P6271854328455804230.Spec : Prop :=
  ∀ n, P6271854328455804230.a n = A010012 n

end A010012

/-!
# A010013: a(0) = 1, a(n) = 23*n^2 + 2 for n>0.

The programs for A010013, the canonical program `A010013.P15084759916162877215` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010013 has offset 0).

The definition of A010013 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010013.P15084759916162877215

`ogf((1+22x+22x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010013

/-- `ogf((1+22x+22x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P15084759916162877215.Spec : Prop :=
  ∀ n, P15084759916162877215.a n = A010013 n

theorem P15084759916162877215.correct : P15084759916162877215.Spec := by
  intro n
  simp only [A010013]

end A010013

/-! ## A010013.P4042072450895413028

`2^((n+2)%(n+1))+23*n²`
-/

namespace A010013.P4042072450895413028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ ((n + 2) % (n + 1)) + 23 * n ^ 2

end

end A010013.P4042072450895413028

namespace A010013

/-- `2^((n+2)%(n+1))+23*n²` -/
def P4042072450895413028.Spec : Prop :=
  ∀ n, (P4042072450895413028.a n : ℤ) = A010013 n

end A010013

/-! ## A010013.P9038414601807590439

`a(val(n²+1, 8))+1+23*n²` with `a(0)=1`
-/

namespace A010013.P9038414601807590439
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  a (SequenceMachineLib.valuation (n ^ 2 + 1) 8) + 1 + 23 * n ^ 2

end

end A010013.P9038414601807590439

namespace A010013

/-- `a(val(n²+1, 8))+1+23*n²` -/
def P9038414601807590439.Spec : Prop :=
  ∀ n, (P9038414601807590439.a n : ℤ) = A010013 n

end A010013

/-! ## A010013.P13932641814248036944

`Δ[floor((2*n)²/(2*n+1))^3]-n²`
-/

namespace A010013.P13932641814248036944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n ^ 2 : ℤ)

end

end A010013.P13932641814248036944

namespace A010013

/-- `Δ[floor((2*n)²/(2*n+1))^3]-n²` -/
def P13932641814248036944.Spec : Prop :=
  ∀ n, P13932641814248036944.a n = A010013 n

end A010013

/-! ## A010013.P9243645498803405699

`abs(n²-A010014(n))`
-/

namespace A010013.P9243645498803405699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ 2 : ℤ) - A010014 n|

end

end A010013.P9243645498803405699

namespace A010013

/-- `abs(n²-A010014(n))` -/
def P9243645498803405699.Spec : Prop :=
  ∀ n, P9243645498803405699.a n = A010013 n

end A010013

/-! ## A010013.P7190920558326925030

`abs(A001105(n)-A010015(n))`
-/

namespace A010013.P7190920558326925030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001105 n - A010015 n|

end

end A010013.P7190920558326925030

namespace A010013

/-- `abs(A001105(n)-A010015(n))` -/
def P7190920558326925030.Spec : Prop :=
  ∀ n, P7190920558326925030.a n = A010013 n

end A010013

/-! ## A010013.P9641274563621399683

`(A010022(n)+A005897(n))/2`
-/

namespace A010013.P9641274563621399683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010022 n + A005897 n : ℚ) / 2

end

end A010013.P9641274563621399683

namespace A010013

/-- `(A010022(n)+A005897(n))/2` -/
def P9641274563621399683.Spec : Prop :=
  ∀ n, P9641274563621399683.a n = (A010013 n : ℚ)

end A010013

/-! ## A010013.P4563236743951605811

`(A010021(n)+A005905(n))/2`
-/

namespace A010013.P4563236743951605811
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010021 n + A005905 n : ℚ) / 2

end

end A010013.P4563236743951605811

namespace A010013

/-- `(A010021(n)+A005905(n))/2` -/
def P4563236743951605811.Spec : Prop :=
  ∀ n, P4563236743951605811.a n = (A010013 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4563236743951605811.correct : P4563236743951605811.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010013] [A010013.P4563236743951605811.a, A010013.P15084759916162877215.a] [A005905, A005905.P7800343722994549359.a, A010021, A010021.P18321663100364544978.a, A008527, A008527.P465163722049944829.a]

end A010013

/-! ## A010013.P16721640985945501090

`(A010016(n)+A010010(n))/2`
-/

namespace A010013.P16721640985945501090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010016 n + A010010 n : ℚ) / 2

end

end A010013.P16721640985945501090

namespace A010013

/-- `(A010016(n)+A010010(n))/2` -/
def P16721640985945501090.Spec : Prop :=
  ∀ n, P16721640985945501090.a n = (A010013 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16721640985945501090.correct : P16721640985945501090.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010013, Nat.add_sub_cancel, A010013.P16721640985945501090.a, A010013.P15084759916162877215.a, A010010, A010010.P5897698355536724790.a, A010016, A010016.P14773369281335298448.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 22, 22, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 25, 25, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 19, 19, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010013

/-! ## A010013.P14492178139300822850

`(A010017(n)+A010009(n))/2`
-/

namespace A010013.P14492178139300822850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010017 n + A010009 n : ℚ) / 2

end

end A010013.P14492178139300822850

namespace A010013

/-- `(A010017(n)+A010009(n))/2` -/
def P14492178139300822850.Spec : Prop :=
  ∀ n, P14492178139300822850.a n = (A010013 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14492178139300822850.correct : P14492178139300822850.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010013, Nat.add_sub_cancel, A010013.P14492178139300822850.a, A010013.P15084759916162877215.a, A010009, A010009.P439040808029030833.a, A010017, A010017.P4279936489675537084.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 22, 22, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 18, 18, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010013

/-!
# A010014: a(0) = 1, a(n) = 24*n^2 + 2 for n>0.

The programs for A010014, the canonical program `A010014.P9318243435609865965` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010014 has offset 0).

The definition of A010014 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010014.P16349024170486645243

`ogf((1+23x+23x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A010014.P16349024170486645243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 23, 23, 1] [1, -3, 3, -1] n

end

end A010014.P16349024170486645243

namespace A010014

/-- `ogf((1+23x+23x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P16349024170486645243.Spec : Prop :=
  ∀ n, P16349024170486645243.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16349024170486645243.correct : P16349024170486645243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P16349024170486645243.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P9318243435609865965

`A005899(n)+A195322(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010014

/-- `A005899(n)+A195322(n)` -/
def P9318243435609865965.Spec : Prop :=
  ∀ n, P9318243435609865965.a n = A010014 n

theorem P9318243435609865965.correct : P9318243435609865965.Spec := by
  intro n
  simp only [A010014]

end A010014

/-! ## A010014.P3211266689933942679

`Δ[comp[2*(1+n)]^3]`
-/

namespace A010014.P3211266689933942679
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (1 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A010014.P3211266689933942679

namespace A010014

/-- `Δ[comp[2*(1+n)]^3]` -/
def P3211266689933942679.Spec : Prop :=
  ∀ n, P3211266689933942679.a n = A010014 n

end A010014

/-! ## A010014.P15278139996741195211

`(2%(2+n))!+24*n²`
-/

namespace A010014.P15278139996741195211
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (2 % (2 + n)) + 24 * n ^ 2

end

end A010014.P15278139996741195211

namespace A010014

/-- `(2%(2+n))!+24*n²` -/
def P15278139996741195211.Spec : Prop :=
  ∀ n, (P15278139996741195211.a n : ℤ) = A010014 n

end A010014

/-! ## A010014.P13628010206404602906

`char[xor(1, n)+1]+1+24*n²`
-/

namespace A010014.P13628010206404602906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + 1 + 24 * n ^ 2

end

end A010014.P13628010206404602906

namespace A010014

/-- `char[xor(1, n)+1]+1+24*n²` -/
def P13628010206404602906.Spec : Prop :=
  ∀ n, (P13628010206404602906.a n : ℤ) = A010014 n

end A010014

/-! ## A010014.P12807588469125122685

`A010013(n)+n²`
-/

namespace A010014.P12807588469125122685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010013 n + (n ^ 2 : ℤ)

end

end A010014.P12807588469125122685

namespace A010014

/-- `A010013(n)+n²` -/
def P12807588469125122685.Spec : Prop :=
  ∀ n, P12807588469125122685.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12807588469125122685.correct : P12807588469125122685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P12807588469125122685.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010013, A010013.P15084759916162877215.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P1388599138807870966

`A010015(n)-n²`
-/

namespace A010014.P1388599138807870966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010015 n - (n ^ 2 : ℤ)

end

end A010014.P1388599138807870966

namespace A010014

/-- `A010015(n)-n²` -/
def P1388599138807870966.Spec : Prop :=
  ∀ n, P1388599138807870966.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1388599138807870966.correct : P1388599138807870966.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P1388599138807870966.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010015, A010015.P13355791957574392326.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P14752182593526882203

`A010010(n)+(2*n)²`
-/

namespace A010014.P14752182593526882203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010010 n + ((2 * n) ^ 2 : ℤ)

end

end A010014.P14752182593526882203

namespace A010014

/-- `A010010(n)+(2*n)²` -/
def P14752182593526882203.Spec : Prop :=
  ∀ n, P14752182593526882203.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14752182593526882203.correct : P14752182593526882203.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P14752182593526882203.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010010, A010010.P5897698355536724790.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P10589399171632485299

`A010012(n)+2*n²`
-/

namespace A010014.P10589399171632485299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010012 n + (2 * n ^ 2 : ℤ)

end

end A010014.P10589399171632485299

namespace A010014

/-- `A010012(n)+2*n²` -/
def P10589399171632485299.Spec : Prop :=
  ∀ n, P10589399171632485299.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10589399171632485299.correct : P10589399171632485299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P10589399171632485299.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010012, A010012.P3236188719175987070.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P5508273282658816168

`A010016(n)-2*n²`
-/

namespace A010014.P5508273282658816168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010016 n - (2 * n ^ 2 : ℤ)

end

end A010014.P5508273282658816168

namespace A010014

/-- `A010016(n)-2*n²` -/
def P5508273282658816168.Spec : Prop :=
  ∀ n, P5508273282658816168.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5508273282658816168.correct : P5508273282658816168.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P5508273282658816168.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010016, A010016.P14773369281335298448.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P12031731712366019360

`A010018(n)-(2*n)²`
-/

namespace A010014.P12031731712366019360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010018 n - ((2 * n) ^ 2 : ℤ)

end

end A010014.P12031731712366019360

namespace A010014

/-- `A010018(n)-(2*n)²` -/
def P12031731712366019360.Spec : Prop :=
  ∀ n, P12031731712366019360.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12031731712366019360.correct : P12031731712366019360.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P12031731712366019360.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010018, A010018.P855610245463904534.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P11626866683740043521

`A016802(n)+A008527(n)`
-/

namespace A010014.P11626866683740043521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016802 n + A008527 n

end

end A010014.P11626866683740043521

namespace A010014

/-- `A016802(n)+A008527(n)` -/
def P11626866683740043521.Spec : Prop :=
  ∀ n, P11626866683740043521.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11626866683740043521.correct : P11626866683740043521.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P11626866683740043521.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A008527, A008527.P465163722049944829.a, A016802, A016802.P8146297889048034948.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P14171052334869760386

`A016742(n)+A010010(n)`
-/

namespace A010014.P14171052334869760386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016742 n + A010010 n

end

end A010014.P14171052334869760386

namespace A010014

/-- `A016742(n)+A010010(n)` -/
def P14171052334869760386.Spec : Prop :=
  ∀ n, P14171052334869760386.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14171052334869760386.correct : P14171052334869760386.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P14171052334869760386.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010010, A010010.P5897698355536724790.a, A016742, A016742.P17821809754172938154.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P4182094427681998524

`A016766(n)+A010005(n)`
-/

namespace A010014.P4182094427681998524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A010005 n

end

end A010014.P4182094427681998524

namespace A010014

/-- `A016766(n)+A010005(n)` -/
def P4182094427681998524.Spec : Prop :=
  ∀ n, P4182094427681998524.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4182094427681998524.correct : P4182094427681998524.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P4182094427681998524.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010005, A010005.P4714991137652583790.a, A016766, A016766.P3834823630241441293.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P11548588181537945339

`A033583(n)+A005905(n)`
-/

namespace A010014.P11548588181537945339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n + A005905 n

end

end A010014.P11548588181537945339

namespace A010014

/-- `A033583(n)+A005905(n)` -/
def P11548588181537945339.Spec : Prop :=
  ∀ n, P11548588181537945339.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11548588181537945339.correct : P11548588181537945339.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P11548588181537945339.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A005905, A005905.P7800343722994549359.a, A033583, A033583.P12285480609414282410.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P7683358711562997092

`A033429(n)+A010009(n)`
-/

namespace A010014.P7683358711562997092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033429 n + A010009 n

end

end A010014.P7683358711562997092

namespace A010014

/-- `A033429(n)+A010009(n)` -/
def P7683358711562997092.Spec : Prop :=
  ∀ n, P7683358711562997092.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7683358711562997092.correct : P7683358711562997092.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P7683358711562997092.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010009, A010009.P439040808029030833.a, A033429, A033429.P6959806467874002675.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P9504230506863017139

`A033428(n)+A010011(n)`
-/

namespace A010014.P9504230506863017139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 n + A010011 n

end

end A010014.P9504230506863017139

namespace A010014

/-- `A033428(n)+A010011(n)` -/
def P9504230506863017139.Spec : Prop :=
  ∀ n, P9504230506863017139.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9504230506863017139.correct : P9504230506863017139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P9504230506863017139.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010011, A010011.P16070147969316040611.a, A033428, A033428.P10473664201403486648.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P18260357176299309481

`A033584(n)+A010004(n)`
-/

namespace A010014.P18260357176299309481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n + A010004 n

end

end A010014.P18260357176299309481

namespace A010014

/-- `A033584(n)+A010004(n)` -/
def P18260357176299309481.Spec : Prop :=
  ∀ n, P18260357176299309481.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18260357176299309481.correct : P18260357176299309481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P18260357176299309481.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010004, A010004.P13947412662615547243.a, A033584, A033584.P5749212620470657919.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P566150571706437576

`A033581(n)+A010008(n)`
-/

namespace A010014.P566150571706437576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033581 n + A010008 n

end

end A010014.P566150571706437576

namespace A010014

/-- `A033581(n)+A010008(n)` -/
def P566150571706437576.Spec : Prop :=
  ∀ n, P566150571706437576.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P566150571706437576.correct : P566150571706437576.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P566150571706437576.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010008, A010008.P3457364330003034057.a, A033581, A033581.P13583599227635646969.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-! ## A010014.P3500538973865710665

`A033582(n)+A010007(n)`
-/

namespace A010014.P3500538973865710665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033582 n + A010007 n

end

end A010014.P3500538973865710665

namespace A010014

/-- `A033582(n)+A010007(n)` -/
def P3500538973865710665.Spec : Prop :=
  ∀ n, P3500538973865710665.a n = A010014 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3500538973865710665.correct : P3500538973865710665.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010014] [A010014.P3500538973865710665.a, A010014.P9318243435609865965.a] [A005899, A005899.P4162979677913820766.a, A010007, A010007.P8961903141937218078.a, A033582, A033582.P4303886374806047270.a, A195322, A195322.P14642345599838426870.a]

end A010014

/-!
# A010015: a(0) = 1, a(n) = 25*n^2 + 2 for n > 0.

The programs for A010015, the canonical program `A010015.P13355791957574392326` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010015 has offset 0).

The definition of A010015 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010015.P13355791957574392326

`ogf((1+24x+24x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010015

/-- `ogf((1+24x+24x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P13355791957574392326.Spec : Prop :=
  ∀ n, P13355791957574392326.a n = A010015 n

theorem P13355791957574392326.correct : P13355791957574392326.Spec := by
  intro n
  simp only [A010015]

end A010015

/-! ## A010015.P2326224303730609139

`or(2, ((5*n)%(7*a(n-1))²)²)` with `a(0)=1`
-/

namespace A010015.P2326224303730609139
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 2 ((5 * n % (7 * a (n - 1)) ^ 2) ^ 2)

end

end A010015.P2326224303730609139

namespace A010015

/-- `or(2, ((5*n)%(7*a(n-1))²)²)` -/
def P2326224303730609139.Spec : Prop :=
  ∀ n, (P2326224303730609139.a n : ℤ) = A010015 n

end A010015

/-! ## A010015.P16015543156412613921

`Δ[floor((2*n)²/(2*n+1))^3]+n²`
-/

namespace A010015.P16015543156412613921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n ^ 2 : ℤ)

end

end A010015.P16015543156412613921

namespace A010015

/-- `Δ[floor((2*n)²/(2*n+1))^3]+n²` -/
def P16015543156412613921.Spec : Prop :=
  ∀ n, P16015543156412613921.a n = A010015 n

end A010015

/-! ## A010015.P9327571620549541127

`or((5*n)², A040000(n))`
-/

namespace A010015.P9327571620549541127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((5 * n) ^ 2 : ℤ) (A040000 n)

end

end A010015.P9327571620549541127

namespace A010015

/-- `or((5*n)², A040000(n))` -/
def P9327571620549541127.Spec : Prop :=
  ∀ n, P9327571620549541127.a n = A010015 n

end A010015

/-! ## A010015.P16533047387957569214

`or((5*n)², A174296(n))`
-/

namespace A010015.P16533047387957569214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((5 * n) ^ 2 : ℤ) (A174296 n)

end

end A010015.P16533047387957569214

namespace A010015

/-- `or((5*n)², A174296(n))` -/
def P16533047387957569214.Spec : Prop :=
  ∀ n, P16533047387957569214.a n = A010015 n

end A010015

/-! ## A010015.P12802889703226238567

`abs((4*n)²-A206399(n))`
-/

namespace A010015.P12802889703226238567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((4 * n) ^ 2 : ℤ) - A206399 n|

end

end A010015.P12802889703226238567

namespace A010015

/-- `abs((4*n)²-A206399(n))` -/
def P12802889703226238567.Spec : Prop :=
  ∀ n, P12802889703226238567.a n = A010015 n

end A010015

/-! ## A010015.P1518342815519800777

`or((5*n)², A036453(n+1))`
-/

namespace A010015.P1518342815519800777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((5 * n) ^ 2 : ℤ) (A036453 (n + 1))

end

end A010015.P1518342815519800777

namespace A010015

/-- `or((5*n)², A036453(n+1))` -/
def P1518342815519800777.Spec : Prop :=
  ∀ n, P1518342815519800777.a n = A010015 n

end A010015

/-! ## A010015.P1885238825309538384

`or((5*n)², A000032(C(2, n+2)))`
-/

namespace A010015.P1885238825309538384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((5 * n) ^ 2 : ℤ) (A000032 (Nat.choose 2 (n + 2)))

end

end A010015.P1885238825309538384

namespace A010015

/-- `or((5*n)², A000032(C(2, n+2)))` -/
def P1885238825309538384.Spec : Prop :=
  ∀ n, P1885238825309538384.a n = A010015 n

end A010015

/-! ## A010015.P13497231552959359660

`xor(A016850(n), A040000(n))`
-/

namespace A010015.P13497231552959359660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A016850 n) (A040000 n)

end

end A010015.P13497231552959359660

namespace A010015

/-- `xor(A016850(n), A040000(n))` -/
def P13497231552959359660.Spec : Prop :=
  ∀ n, P13497231552959359660.a n = A010015 n

end A010015

/-! ## A010015.P18039127857160693310

`xor((5*n)², A000005(A008578(n+1)))`
-/

namespace A010015.P18039127857160693310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((5 * n) ^ 2 : ℤ) (A000005 (A008578 (n + 1)).toNat)

end

end A010015.P18039127857160693310

namespace A010015

/-- `xor((5*n)², A000005(A008578(n+1)))` -/
def P18039127857160693310.Spec : Prop :=
  ∀ n, P18039127857160693310.a n = A010015 n

end A010015

/-! ## A010015.P11374009764040635222

`(A008253(2*n)+A005901(2*n))/2`
-/

namespace A010015.P11374009764040635222
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008253 (2 * n) + A005901 (2 * n) : ℚ) / 2

end

end A010015.P11374009764040635222

namespace A010015

/-- `(A008253(2*n)+A005901(2*n))/2` -/
def P11374009764040635222.Spec : Prop :=
  ∀ n, P11374009764040635222.a n = (A010015 n : ℚ)

end A010015

/-! ## A010015.P16954575839316664774

`or((5*n)², A020639(A004011(n)))`
-/

namespace A010015.P16954575839316664774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((5 * n) ^ 2 : ℤ) (A020639 (A004011 n).toNat)

end

end A010015.P16954575839316664774

namespace A010015

/-- `or((5*n)², A020639(A004011(n)))` -/
def P16954575839316664774.Spec : Prop :=
  ∀ n, P16954575839316664774.a n = A010015 n

end A010015

/-! ## A010015.P17155341025311895820

`A160842(A008706(n))`
-/

namespace A010015.P17155341025311895820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160842 (A008706 n).toNat

end

end A010015.P17155341025311895820

namespace A010015

/-- `A160842(A008706(n))` -/
def P17155341025311895820.Spec : Prop :=
  ∀ n, P17155341025311895820.a n = A010015 n

end A010015

/-! ## A010015.P16792798138975513896

`A010000(5*n)`
-/

namespace A010015.P16792798138975513896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010000 (5 * n)

end

end A010015.P16792798138975513896

namespace A010015

/-- `A010000(5*n)` -/
def P16792798138975513896.Spec : Prop :=
  ∀ n, P16792798138975513896.a n = A010015 n

end A010015

/-! ## A010015.P6618467770001938780

`or((5*n)², A060594(record[A000010(n+1)]+1))`
-/

namespace A010015.P6618467770001938780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((5 * n) ^ 2 : ℤ) (A060594 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1).toNat)

end

end A010015.P6618467770001938780

namespace A010015

/-- `or((5*n)², A060594(record[A000010(n+1)]+1))` -/
def P6618467770001938780.Spec : Prop :=
  ∀ n, P6618467770001938780.a n = A010015 n

end A010015

/-! ## A010015.P18091276964974426086

`A028309(A017281(n))`
-/

namespace A010015.P18091276964974426086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028309 (A017281 n).toNat

end

end A010015.P18091276964974426086

namespace A010015

/-- `A028309(A017281(n))` -/
def P18091276964974426086.Spec : Prop :=
  ∀ n, P18091276964974426086.a n = A010015 n

end A010015

/-!
# A010016: a(0) = 1, a(n) = 26*n^2 + 2 for n>0.

The programs for A010016, the canonical program `A010016.P14773369281335298448` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010016 has offset 0).

The definition of A010016 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010016.P14773369281335298448

`ogf((1+25x+25x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010016

/-- `ogf((1+25x+25x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P14773369281335298448.Spec : Prop :=
  ∀ n, P14773369281335298448.a n = A010016 n

theorem P14773369281335298448.correct : P14773369281335298448.Spec := by
  intro n
  simp only [A010016]

end A010016

/-! ## A010016.P8702625715217235269

`round(3/acot(3*n)²)-n²`
-/

namespace A010016.P8702625715217235269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2) - (n ^ 2 : ℤ)

end

end A010016.P8702625715217235269

namespace A010016

/-- `round(3/acot(3*n)²)-n²` -/
def P8702625715217235269.Spec : Prop :=
  ∀ n, P8702625715217235269.a n = A010016 n

end A010016

/-! ## A010016.P12043892177258998522

`2-C(2, n+2)+26*n²`
-/

namespace A010016.P12043892177258998522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - (Nat.choose 2 (n + 2) : ℤ) + (26 * n ^ 2 : ℤ)

end

end A010016.P12043892177258998522

namespace A010016

/-- `2-C(2, n+2)+26*n²` -/
def P12043892177258998522.Spec : Prop :=
  ∀ n, P12043892177258998522.a n = A010016 n

end A010016

/-! ## A010016.P12965143676553022093

`n²+Δ[floor((2*n)²/(2*n+1))^3]+n²`
-/

namespace A010016.P12965143676553022093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (f1 (n + 1) - f1 n + (n ^ 2 : ℤ))

end

end A010016.P12965143676553022093

namespace A010016

/-- `n²+Δ[floor((2*n)²/(2*n+1))^3]+n²` -/
def P12965143676553022093.Spec : Prop :=
  ∀ n, P12965143676553022093.a n = A010016 n

end A010016

/-! ## A010016.P117296524199380446

`abs(15*n²-A206399(n))`
-/

namespace A010016.P117296524199380446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(15 * n ^ 2 : ℤ) - A206399 n|

end

end A010016.P117296524199380446

namespace A010016

/-- `abs(15*n²-A206399(n))` -/
def P117296524199380446.Spec : Prop :=
  ∀ n, P117296524199380446.a n = A010016 n

end A010016

/-! ## A010016.P11546682017767551381

`(A152742(n)+1)*A040000(n)`
-/

namespace A010016.P11546682017767551381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A152742 n + 1) * A040000 n

end

end A010016.P11546682017767551381

namespace A010016

/-- `(A152742(n)+1)*A040000(n)` -/
def P11546682017767551381.Spec : Prop :=
  ∀ n, P11546682017767551381.a n = A010016 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11546682017767551381.correct : P11546682017767551381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010016] [A010016.P11546682017767551381.a, A010016.P14773369281335298448.a] [A040000, A040000.P13981935369101830614.a, A152742, A152742.P4687310680346739208.a]

end A010016

/-! ## A010016.P2474228288783433693

`A299289(2*n)`
-/

namespace A010016.P2474228288783433693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299289 (2 * n)

end

end A010016.P2474228288783433693

namespace A010016

/-- `A299289(2*n)` -/
def P2474228288783433693.Spec : Prop :=
  ∀ n, P2474228288783433693.a n = A010016 n

end A010016

/-! ## A010016.P4138798789407358349

`record[A299289(n%or(1, n))]`
-/

namespace A010016.P4138798789407358349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299289 (n % Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010016.P4138798789407358349

namespace A010016

/-- `record[A299289(n%or(1, n))]` -/
def P4138798789407358349.Spec : Prop :=
  ∀ n, P4138798789407358349.a n = A010016 n

end A010016

/-! ## A010016.P15983523975934153637

`ceil(cosh(log(A010004(2*n))))`
-/

namespace A010016.P15983523975934153637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.cosh (Real.log (A010004 (2 * n) : ℝ))⌉

end

end A010016.P15983523975934153637

namespace A010016

/-- `ceil(cosh(log(A010004(2*n))))` -/
def P15983523975934153637.Spec : Prop :=
  ∀ n, P15983523975934153637.a n = A010016 n

end A010016

/-! ## A010016.P6293573568275455974

`A358243(A005899(n))`
-/

namespace A010016.P6293573568275455974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358243 (A005899 n).toNat

end

end A010016.P6293573568275455974

namespace A010016

/-- `A358243(A005899(n))` -/
def P6293573568275455974.Spec : Prop :=
  ∀ n, P6293573568275455974.a n = A010016 n

end A010016

/-!
# A010017: a(0) = 1, a(n) = 27*n^2 + 2 for n>0.

The programs for A010017, the canonical program `A010017.P4279936489675537084` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010017 has offset 0).

The definition of A010017 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010017.P8734051712205101272

`ogf((1+26x+26x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A010017.P8734051712205101272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 26, 26, 1] [1, -3, 3, -1] n

end

end A010017.P8734051712205101272

namespace A010017

/-- `ogf((1+26x+26x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P8734051712205101272.Spec : Prop :=
  ∀ n, P8734051712205101272.a n = A010017 n

/-- Found by the tactic `generating_function`. -/
theorem P8734051712205101272.correct : P8734051712205101272.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010017, Nat.add_sub_cancel, A010017.P8734051712205101272.a, A010017.P4279936489675537084.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A010017

/-! ## A010017.P4279936489675537084

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=29, a(2)=110, a(3)=245`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010017

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P4279936489675537084.Spec : Prop :=
  ∀ n, P4279936489675537084.a n = A010017 n

theorem P4279936489675537084.correct : P4279936489675537084.Spec := by
  intro n
  simp only [A010017]

end A010017

/-! ## A010017.P12649286341599251700

`round(3/acot(3*n)²)`
-/

namespace A010017.P12649286341599251700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2)

end

end A010017.P12649286341599251700

namespace A010017

/-- `round(3/acot(3*n)²)` -/
def P12649286341599251700.Spec : Prop :=
  ∀ n, P12649286341599251700.a n = A010017 n

end A010017

/-! ## A010017.P14141318073406859746

`ceil(abs(sin(n)))+27*n²+1`
-/

namespace A010017.P14141318073406859746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈|Real.sin (n : ℝ)|⌉ + (27 * n ^ 2 + 1 : ℤ)

end

end A010017.P14141318073406859746

namespace A010017

/-- `ceil(abs(sin(n)))+27*n²+1` -/
def P14141318073406859746.Spec : Prop :=
  ∀ n, P14141318073406859746.a n = A010017 n

end A010017

/-! ## A010017.P18226482590900830711

`12*n²+round((3*n*10*n-1)/2)+2`
-/

namespace A010017.P18226482590900830711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (12 * n ^ 2 : ℤ) + (SequenceMachineLib.roundAway (((3 * n * (10 * n) : ℤ) - 1 : ℚ) / 2) + 2)

end

end A010017.P18226482590900830711

namespace A010017

/-- `12*n²+round((3*n*10*n-1)/2)+2` -/
def P18226482590900830711.Spec : Prop :=
  ∀ n, P18226482590900830711.a n = A010017 n

end A010017

/-! ## A010017.P4849161461155583455

`abs(4-3*A010002(n))`
-/

namespace A010017.P4849161461155583455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |4 - 3 * A010002 n|

end

end A010017.P4849161461155583455

namespace A010017

/-- `abs(4-3*A010002(n))` -/
def P4849161461155583455.Spec : Prop :=
  ∀ n, P4849161461155583455.a n = A010017 n

end A010017

/-! ## A010017.P7640087832697696588

`abs(5*n²-A010021(n))`
-/

namespace A010017.P7640087832697696588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(5 * n ^ 2 : ℤ) - A010021 n|

end

end A010017.P7640087832697696588

namespace A010017

/-- `abs(5*n²-A010021(n))` -/
def P7640087832697696588.Spec : Prop :=
  ∀ n, P7640087832697696588.a n = A010017 n

end A010017

/-! ## A010017.P4332110101605544719

`abs(14*n²-A206399(n))`
-/

namespace A010017.P4332110101605544719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(14 * n ^ 2 : ℤ) - A206399 n|

end

end A010017.P4332110101605544719

namespace A010017

/-- `abs(14*n²-A206399(n))` -/
def P4332110101605544719.Spec : Prop :=
  ∀ n, P4332110101605544719.a n = A010017 n

end A010017

/-! ## A010017.P9856157621216529334

`A005918(3*n)`
-/

namespace A010017.P9856157621216529334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005918 (3 * n)

end

end A010017.P9856157621216529334

namespace A010017

/-- `A005918(3*n)` -/
def P9856157621216529334.Spec : Prop :=
  ∀ n, P9856157621216529334.a n = A010017 n

end A010017

/-!
# A010018: a(0) = 1, a(n) = 28*n^2 + 2 for n>0.

The programs for A010018, the canonical program `A010018.P855610245463904534` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010018 has offset 0).

The definition of A010018 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010018.P855610245463904534

`ogf((1+27x+27x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010018

/-- `ogf((1+27x+27x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P855610245463904534.Spec : Prop :=
  ∀ n, P855610245463904534.a n = A010018 n

theorem P855610245463904534.correct : P855610245463904534.Spec := by
  intro n
  simp only [A010018]

end A010018

/-! ## A010018.P5161279344160083074

`round(3/acot(3*n)²)+n²`
-/

namespace A010018.P5161279344160083074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2) + (n ^ 2 : ℤ)

end

end A010018.P5161279344160083074

namespace A010018

/-- `round(3/acot(3*n)²)+n²` -/
def P5161279344160083074.Spec : Prop :=
  ∀ n, P5161279344160083074.a n = A010018 n

end A010018

/-! ## A010018.P15175630316119601582

`3*n²+Δ[floor((2*n)²/(2*n+1))^3]+n²`
-/

namespace A010018.P15175630316119601582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * n ^ 2 : ℤ) + (f1 (n + 1) - f1 n + (n ^ 2 : ℤ))

end

end A010018.P15175630316119601582

namespace A010018

/-- `3*n²+Δ[floor((2*n)²/(2*n+1))^3]+n²` -/
def P15175630316119601582.Spec : Prop :=
  ∀ n, P15175630316119601582.a n = A010018 n

end A010018

/-! ## A010018.P17308905407380282142

`ceil(sqrt(A158556(n)²+n))`
-/

namespace A010018.P17308905407380282142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A158556 n ^ 2 + (n : ℤ) : ℝ)⌉

end

end A010018.P17308905407380282142

namespace A010018

/-- `ceil(sqrt(A158556(n)²+n))` -/
def P17308905407380282142.Spec : Prop :=
  ∀ n, P17308905407380282142.a n = A010018 n

end A010018

/-! ## A010018.P12696751908544193708

`or(A040000(n), A064763(n))`
-/

namespace A010018.P12696751908544193708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A040000 n) (A064763 n)

end

end A010018.P12696751908544193708

namespace A010018

/-- `or(A040000(n), A064763(n))` -/
def P12696751908544193708.Spec : Prop :=
  ∀ n, P12696751908544193708.a n = A010018 n

end A010018

/-! ## A010018.P17587859688725397640

`A005919(2*n)`
-/

namespace A010018.P17587859688725397640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005919 (2 * n)

end

end A010018.P17587859688725397640

namespace A010018

/-- `A005919(2*n)` -/
def P17587859688725397640.Spec : Prop :=
  ∀ n, P17587859688725397640.a n = A010018 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17587859688725397640.correct : P17587859688725397640.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010018] [A010018.P17587859688725397640.a, A010018.P855610245463904534.a] [A005919, A005919.P11472428845517152074.a]

end A010018

/-!
# A010019: a(0) = 1, a(n) = 29*n^2 + 2 for n>0.

The programs for A010019, the canonical program `A010019.P6032382299626974240` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010019 has offset 0).

The definition of A010019 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010019.P6032382299626974240

`ogf((1+28x+28x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010019

/-- `ogf((1+28x+28x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P6032382299626974240.Spec : Prop :=
  ∀ n, P6032382299626974240.a n = A010019 n

theorem P6032382299626974240.correct : P6032382299626974240.Spec := by
  intro n
  simp only [A010019]

end A010019

/-! ## A010019.P2751025296551014042

`abs(n²-(ceil(abs(sin(n)))+30*n²+1))`
-/

namespace A010019.P2751025296551014042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((n ^ 2 : ℤ) - (⌈|Real.sin (n : ℝ)|⌉ + (30 * n ^ 2 + 1 : ℤ)))|

end

end A010019.P2751025296551014042

namespace A010019

/-- `abs(n²-(ceil(abs(sin(n)))+30*n²+1))` -/
def P2751025296551014042.Spec : Prop :=
  ∀ n, P2751025296551014042.a n = A010019 n

end A010019

/-! ## A010019.P3243958765859657616

`abs(3*n²+round(3/acot(3*n)²)-n²)`
-/

namespace A010019.P3243958765859657616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n ^ 2 : ℤ) + (SequenceMachineLib.roundAway (3 / SequenceMachineLib.acot (3 * n : ℝ) ^ 2) - (n ^ 2 : ℤ))|

end

end A010019.P3243958765859657616

namespace A010019

/-- `abs(3*n²+round(3/acot(3*n)²)-n²)` -/
def P3243958765859657616.Spec : Prop :=
  ∀ n, P3243958765859657616.a n = A010019 n

end A010019

/-! ## A010019.P8190451037519876388

`18*n²+n²+round((2*n*10*n-1)/2)+2`
-/

namespace A010019.P8190451037519876388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (18 * n ^ 2 : ℤ) + ((n ^ 2 : ℤ) + (SequenceMachineLib.roundAway (((2 * n * (10 * n) : ℤ) - 1 : ℚ) / 2) + 2))

end

end A010019.P8190451037519876388

namespace A010019

/-- `18*n²+n²+round((2*n*10*n-1)/2)+2` -/
def P8190451037519876388.Spec : Prop :=
  ∀ n, P8190451037519876388.a n = A010019 n

end A010019

/-! ## A010019.P9819048599383931740

`abs(3*n²-A010021(n))`
-/

namespace A010019.P9819048599383931740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n ^ 2 : ℤ) - A010021 n|

end

end A010019.P9819048599383931740

namespace A010019

/-- `abs(3*n²-A010021(n))` -/
def P9819048599383931740.Spec : Prop :=
  ∀ n, P9819048599383931740.a n = A010019 n

end A010019

/-! ## A010019.P7835958299011073511

`xor(A040000(n), A244635(n))`
-/

namespace A010019.P7835958299011073511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A040000 n) (A244635 n)

end

end A010019.P7835958299011073511

namespace A010019

/-- `xor(A040000(n), A244635(n))` -/
def P7835958299011073511.Spec : Prop :=
  ∀ n, P7835958299011073511.a n = A010019 n

end A010019

/-! ## A010019.P15477640746752227111

`(A010020(n)+A010017(n))/2`
-/

namespace A010019.P15477640746752227111
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010020 n + A010017 n : ℚ) / 2

end

end A010019.P15477640746752227111

namespace A010019

/-- `(A010020(n)+A010017(n))/2` -/
def P15477640746752227111.Spec : Prop :=
  ∀ n, P15477640746752227111.a n = (A010019 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P15477640746752227111.correct : P15477640746752227111.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010019, Nat.add_sub_cancel, A010019.P15477640746752227111.a, A010019.P6032382299626974240.a, A010017, A010017.P4279936489675537084.a, A010020, A010020.P6500050128257890655.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 28, 28, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 30, 30, 1] [1, -3, 3, -1] [1] [1, -3, 3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010019

/-!
# A010020: a(0) = 1, a(n) = 31*n^2 + 2 for n>0.

The programs for A010020, the canonical program `A010020.P6500050128257890655` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010020 has offset 0).

The definition of A010020 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010020.P6500050128257890655

`ogf((1+30x+30x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010020

/-- `ogf((1+30x+30x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P6500050128257890655.Spec : Prop :=
  ∀ n, P6500050128257890655.a n = A010020 n

theorem P6500050128257890655.correct : P6500050128257890655.Spec := by
  intro n
  simp only [A010020]

end A010020

/-! ## A010020.P14103844632964927194

`Δ[C(abs(1-4*n), 3)]-n²`
-/

namespace A010020.P14103844632964927194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - (4 * n : ℤ)|.toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - (n ^ 2 : ℤ)

end

end A010020.P14103844632964927194

namespace A010020

/-- `Δ[C(abs(1-4*n), 3)]-n²` -/
def P14103844632964927194.Spec : Prop :=
  ∀ n, P14103844632964927194.a n = A010020 n

end A010020

/-! ## A010020.P7419447087947922891

`6*n²+Δ[floor((2*n)²/(2*n+1))^3]+n²`
-/

namespace A010020.P7419447087947922891
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (6 * n ^ 2 : ℤ) + (f1 (n + 1) - f1 n + (n ^ 2 : ℤ))

end

end A010020.P7419447087947922891

namespace A010020

/-- `6*n²+Δ[floor((2*n)²/(2*n+1))^3]+n²` -/
def P7419447087947922891.Spec : Prop :=
  ∀ n, P7419447087947922891.a n = A010020 n

end A010020

/-! ## A010020.P14767034292326155957

`abs(record[(round((2*n*10*n-1)/2)+2)*and(1, n+1)]-(3*n)²)`
-/

namespace A010020.P14767034292326155957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (((2 * n * (10 * n) : ℤ) - 1 : ℚ) / 2) + 2) * (Nat.land 1 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - ((3 * n) ^ 2 : ℤ)|

end

end A010020.P14767034292326155957

namespace A010020

/-- `abs(record[(round((2*n*10*n-1)/2)+2)*and(1, n+1)]-(3*n)²)` -/
def P14767034292326155957.Spec : Prop :=
  ∀ n, P14767034292326155957.a n = A010020 n

end A010020

/-! ## A010020.P7557972308105118346

`abs(10*n²-A206399(n))`
-/

namespace A010020.P7557972308105118346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(10 * n ^ 2 : ℤ) - A206399 n|

end

end A010020.P7557972308105118346

namespace A010020

/-- `abs(10*n²-A206399(n))` -/
def P7557972308105118346.Spec : Prop :=
  ∀ n, P7557972308105118346.a n = A010020 n

end A010020

/-! ## A010020.P14654185550720966914

`A299287(2*n)`
-/

namespace A010020.P14654185550720966914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299287 (2 * n)

end

end A010020.P14654185550720966914

namespace A010020

/-- `A299287(2*n)` -/
def P14654185550720966914.Spec : Prop :=
  ∀ n, P14654185550720966914.a n = A010020 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14654185550720966914.correct : P14654185550720966914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010020] [A010020.P14654185550720966914.a, A010020.P6500050128257890655.a] [A299287, A299287.P17321010801797877609.a]

end A010020

/-! ## A010020.P16071443832142184150

`record[A299287(n-A051176(n))]`
-/

namespace A010020.P16071443832142184150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299287 ((n : ℤ) - A051176 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010020.P16071443832142184150

namespace A010020

/-- `record[A299287(n-A051176(n))]` -/
def P16071443832142184150.Spec : Prop :=
  ∀ n, P16071443832142184150.a n = A010020 n

end A010020

/-!
# A010021: a(0) = 1, a(n) = 32*n^2 + 2 for n > 0.

The programs for A010021, the canonical program `A010021.P18321663100364544978` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010021 has offset 0).

The definition of A010021 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010021.P8186217821238540488

`ogf((1+31x+31x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A010021.P8186217821238540488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 31, 31, 1] [1, -3, 3, -1] n

end

end A010021.P8186217821238540488

namespace A010021

/-- `ogf((1+31x+31x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P8186217821238540488.Spec : Prop :=
  ∀ n, P8186217821238540488.a n = A010021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8186217821238540488.correct : P8186217821238540488.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010021] [A010021.P8186217821238540488.a, A010021.P18321663100364544978.a] [A008527, A008527.P465163722049944829.a]

end A010021

/-! ## A010021.P18321663100364544978

`A008527(2*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010021

/-- `A008527(2*n)` -/
def P18321663100364544978.Spec : Prop :=
  ∀ n, P18321663100364544978.a n = A010021 n

theorem P18321663100364544978.correct : P18321663100364544978.Spec := by
  intro n
  simp only [A010021]

end A010021

/-! ## A010021.P12435522904033375601

`A005893(4*n)`
-/

namespace A010021.P12435522904033375601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005893 (4 * n)

end

end A010021.P12435522904033375601

namespace A010021

/-- `A005893(4*n)` -/
def P12435522904033375601.Spec : Prop :=
  ∀ n, P12435522904033375601.a n = A010021 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12435522904033375601.correct : P12435522904033375601.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010021] [A010021.P12435522904033375601.a, A010021.P18321663100364544978.a] [A005893, A005893.P12560717778126936227.a, A008527, A008527.P465163722049944829.a]

end A010021

/-! ## A010021.P34681523597240345

`Δ[C(abs(1-4*n), 3)]`
-/

namespace A010021.P34681523597240345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose |1 - (4 * n : ℤ)|.toNat 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A010021.P34681523597240345

namespace A010021

/-- `Δ[C(abs(1-4*n), 3)]` -/
def P34681523597240345.Spec : Prop :=
  ∀ n, P34681523597240345.a n = A010021 n

end A010021

/-! ## A010021.P14305084135792213159

`11*n²+Δ[floor((2*n)²/(2*n+1))^3]+n²-(2*n)²`
-/

namespace A010021.P14305084135792213159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (11 * n ^ 2 : ℤ) + (f1 (n + 1) - f1 n + (n ^ 2 : ℤ) - ((2 * n) ^ 2 : ℤ))

end

end A010021.P14305084135792213159

namespace A010021

/-- `11*n²+Δ[floor((2*n)²/(2*n+1))^3]+n²-(2*n)²` -/
def P14305084135792213159.Spec : Prop :=
  ∀ n, P14305084135792213159.a n = A010021 n

end A010021

/-! ## A010021.P8639874253397241056

`abs((3*n)²-A206399(n))`
-/

namespace A010021.P8639874253397241056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((3 * n) ^ 2 : ℤ) - A206399 n|

end

end A010021.P8639874253397241056

namespace A010021

/-- `abs((3*n)²-A206399(n))` -/
def P8639874253397241056.Spec : Prop :=
  ∀ n, P8639874253397241056.a n = A010021 n

end A010021

/-! ## A010021.P3665957486803010194

`lcm((4*n)²+1, A157532(n+1)-1)`
-/

namespace A010021.P3665957486803010194
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((4 * n) ^ 2 + 1 : ℤ) (A157532 (n + 1) - 1)

end

end A010021.P3665957486803010194

namespace A010021

/-- `lcm((4*n)²+1, A157532(n+1)-1)` -/
def P3665957486803010194.Spec : Prop :=
  ∀ n, (P3665957486803010194.a n : ℤ) = A010021 n

end A010021

/-! ## A010021.P15944411503103234010

`xor(A040000(n), A244082(n))`
-/

namespace A010021.P15944411503103234010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A040000 n) (A244082 n)

end

end A010021.P15944411503103234010

namespace A010021

/-- `xor(A040000(n), A244082(n))` -/
def P15944411503103234010.Spec : Prop :=
  ∀ n, P15944411503103234010.a n = A010021 n

end A010021

/-! ## A010021.P4446947611297749577

`Δ[A000447(A004273(n))]`
-/

namespace A010021.P4446947611297749577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000447 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010021.P4446947611297749577

namespace A010021

/-- `Δ[A000447(A004273(n))]` -/
def P4446947611297749577.Spec : Prop :=
  ∀ n, P4446947611297749577.a n = A010021 n

end A010021

/-! ## A010021.P6951864723619176775

`A117216(2*n)/A022144(n)`
-/

namespace A010021.P6951864723619176775
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A117216 (2 * n) : ℚ) / (A022144 n : ℚ)

end

end A010021.P6951864723619176775

namespace A010021

/-- `A117216(2*n)/A022144(n)` -/
def P6951864723619176775.Spec : Prop :=
  ∀ n, P6951864723619176775.a n = (A010021 n : ℚ)

end A010021

/-! ## A010021.P865063984103540659

`A049486(3*n+n+1)`
-/

namespace A010021.P865063984103540659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049486 (3 * n + (n + 1))

end

end A010021.P865063984103540659

namespace A010021

/-- `A049486(3*n+n+1)` -/
def P865063984103540659.Spec : Prop :=
  ∀ n, P865063984103540659.a n = A010021 n

end A010021

/-! ## A010021.P9367190654881126936

`A105343(8*n)`
-/

namespace A010021.P9367190654881126936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105343 (8 * n)

end

end A010021.P9367190654881126936

namespace A010021

/-- `A105343(8*n)` -/
def P9367190654881126936.Spec : Prop :=
  ∀ n, P9367190654881126936.a n = A010021 n

end A010021

/-! ## A010021.P7955834286009788212

`A236283(A022144(n))`
-/

namespace A010021.P7955834286009788212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236283 (A022144 n).toNat

end

end A010021.P7955834286009788212

namespace A010021

/-- `A236283(A022144(n))` -/
def P7955834286009788212.Spec : Prop :=
  ∀ n, P7955834286009788212.a n = A010021 n

end A010021

/-! ## A010021.P5858650704397065210

`A092534(A017077(n))`
-/

namespace A010021.P5858650704397065210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092534 (A017077 n).toNat

end

end A010021.P5858650704397065210

namespace A010021

/-- `A092534(A017077(n))` -/
def P5858650704397065210.Spec : Prop :=
  ∀ n, P5858650704397065210.a n = A010021 n

end A010021

/-!
# A010022: a(0) = 1, a(n) = 40*n^2 + 2 for n>0.

The programs for A010022, the canonical program `A010022.P6815587963491131346` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010022 has offset 0).

The definition of A010022 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010022.P10167223269076902761

`ogf((1+39x+39x^2+x^3)/(1-3x+3x^2-x^3))`
-/

namespace A010022.P10167223269076902761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 39, 39, 1] [1, -3, 3, -1] n

end

end A010022.P10167223269076902761

namespace A010022

/-- `ogf((1+39x+39x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P10167223269076902761.Spec : Prop :=
  ∀ n, P10167223269076902761.a n = A010022 n

end A010022

/-! ## A010022.P6815587963491131346

`A008253(4*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010022

/-- `A008253(4*n)` -/
def P6815587963491131346.Spec : Prop :=
  ∀ n, P6815587963491131346.a n = A010022 n

theorem P6815587963491131346.correct : P6815587963491131346.Spec := by
  intro n
  simp only [A010022]

end A010022

/-! ## A010022.P7412182526866364344

`∑[a(n-1)+40]+xor(1, ∑[40*n])` with `a(0)=0, a(1)=1, a(2)=40`
-/

namespace A010022.P7412182526866364344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 40] fun n f1 =>
  f1 (n - 1) + 40

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  40 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.xor 1 (∑ j ∈ Finset.range (n + 1), f2 j)

end

end A010022.P7412182526866364344

namespace A010022

/-- `∑[a(n-1)+40]+xor(1, ∑[40*n])` -/
def P7412182526866364344.Spec : Prop :=
  ∀ n, (P7412182526866364344.a n : ℤ) = A010022 n

end A010022

/-! ## A010022.P13007322511354116172

`record[(round((2*n*10*n-1)/2)+2)*and(1, n+1)]`
-/

namespace A010022.P13007322511354116172
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (((2 * n * (10 * n) : ℤ) - 1 : ℚ) / 2) + 2) * (Nat.land 1 (n + 1) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010022.P13007322511354116172

namespace A010022

/-- `record[(round((2*n*10*n-1)/2)+2)*and(1, n+1)]` -/
def P13007322511354116172.Spec : Prop :=
  ∀ n, P13007322511354116172.a n = A010022 n

end A010022

/-! ## A010022.P6681684649239047385

`A206399(n)-n²`
-/

namespace A010022.P6681684649239047385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206399 n - (n ^ 2 : ℤ)

end

end A010022.P6681684649239047385

namespace A010022

/-- `A206399(n)-n²` -/
def P6681684649239047385.Spec : Prop :=
  ∀ n, P6681684649239047385.a n = A010022 n

end A010022

/-! ## A010022.P1233637005811114455

`A010020(n)+(3*n)²`
-/

namespace A010022.P1233637005811114455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010020 n + ((3 * n) ^ 2 : ℤ)

end

end A010022.P1233637005811114455

namespace A010022

/-- `A010020(n)+(3*n)²` -/
def P1233637005811114455.Spec : Prop :=
  ∀ n, P1233637005811114455.a n = A010022 n

end A010022

/-! ## A010022.P16774141830151866804

`A010023(n)-2*n²`
-/

namespace A010022.P16774141830151866804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010023 n - (2 * n ^ 2 : ℤ)

end

end A010022.P16774141830151866804

namespace A010022

/-- `A010023(n)-2*n²` -/
def P16774141830151866804.Spec : Prop :=
  ∀ n, P16774141830151866804.a n = A010022 n

end A010022

/-! ## A010022.P7936802689876907237

`A010014(n)+(4*n)²`
-/

namespace A010022.P7936802689876907237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010014 n + ((4 * n) ^ 2 : ℤ)

end

end A010022.P7936802689876907237

namespace A010022

/-- `A010014(n)+(4*n)²` -/
def P7936802689876907237.Spec : Prop :=
  ∀ n, P7936802689876907237.a n = A010022 n

end A010022

/-! ## A010022.P6568017654374634054

`A010021(n)+8*n²`
-/

namespace A010022.P6568017654374634054
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010021 n + (8 * n ^ 2 : ℤ)

end

end A010022.P6568017654374634054

namespace A010022

/-- `A010021(n)+8*n²` -/
def P6568017654374634054.Spec : Prop :=
  ∀ n, P6568017654374634054.a n = A010022 n

end A010022

/-! ## A010022.P2063451586076858030

`ceil(sqrt(A158602(n)²+n))`
-/

namespace A010022.P2063451586076858030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A158602 n ^ 2 + (n : ℤ) : ℝ)⌉

end

end A010022.P2063451586076858030

namespace A010022

/-- `ceil(sqrt(A158602(n)²+n))` -/
def P2063451586076858030.Spec : Prop :=
  ∀ n, P2063451586076858030.a n = A010022 n

end A010022

/-! ## A010022.P2196083865449610968

`A016910(n)+A005899(n)`
-/

namespace A010022.P2196083865449610968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016910 n + A005899 n

end

end A010022.P2196083865449610968

namespace A010022

/-- `A016910(n)+A005899(n)` -/
def P2196083865449610968.Spec : Prop :=
  ∀ n, P2196083865449610968.a n = A010022 n

end A010022

/-! ## A010022.P8660135971758944988

`A016766(n)+A010020(n)`
-/

namespace A010022.P8660135971758944988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016766 n + A010020 n

end

end A010022.P8660135971758944988

namespace A010022

/-- `A016766(n)+A010020(n)` -/
def P8660135971758944988.Spec : Prop :=
  ∀ n, P8660135971758944988.a n = A010022 n

end A010022

/-! ## A010022.P12993217870063753925

`A016802(n)+A010014(n)`
-/

namespace A010022.P12993217870063753925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016802 n + A010014 n

end

end A010022.P12993217870063753925

namespace A010022

/-- `A016802(n)+A010014(n)` -/
def P12993217870063753925.Spec : Prop :=
  ∀ n, P12993217870063753925.a n = A010022 n

end A010022

/-! ## A010022.P3213908430465573835

`A016850(n)+A010005(n)`
-/

namespace A010022.P3213908430465573835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016850 n + A010005 n

end

end A010022.P3213908430465573835

namespace A010022

/-- `A016850(n)+A010005(n)` -/
def P3213908430465573835.Spec : Prop :=
  ∀ n, P3213908430465573835.a n = A010022 n

end A010022

/-! ## A010022.P14244788693163423119

`A033583(n)+A005903(n)`
-/

namespace A010022.P14244788693163423119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033583 n + A005903 n

end

end A010022.P14244788693163423119

namespace A010022

/-- `A033583(n)+A005903(n)` -/
def P14244788693163423119.Spec : Prop :=
  ∀ n, P14244788693163423119.a n = A010022 n

end A010022

/-! ## A010022.P6532190789887130163

`A033584(n)+A010019(n)`
-/

namespace A010022.P6532190789887130163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033584 n + A010019 n

end

end A010022.P6532190789887130163

namespace A010022

/-- `A033584(n)+A010019(n)` -/
def P6532190789887130163.Spec : Prop :=
  ∀ n, P6532190789887130163.a n = A010022 n

end A010022

/-! ## A010022.P5460870580758757877

`A064763(n)+A005914(n)`
-/

namespace A010022.P5460870580758757877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064763 n + A005914 n

end

end A010022.P5460870580758757877

namespace A010022

/-- `A064763(n)+A005914(n)` -/
def P5460870580758757877.Spec : Prop :=
  ∀ n, P5460870580758757877.a n = A010022 n

end A010022

/-! ## A010022.P9403078334708033080

`A064762(n)+A010009(n)`
-/

namespace A010022.P9403078334708033080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064762 n + A010009 n

end

end A010022.P9403078334708033080

namespace A010022

/-- `A064762(n)+A010009(n)` -/
def P9403078334708033080.Spec : Prop :=
  ∀ n, P9403078334708033080.a n = A010022 n

end A010022

/-! ## A010022.P18307248382626546225

`A064761(n)+A010015(n)`
-/

namespace A010022.P18307248382626546225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064761 n + A010015 n

end

end A010022.P18307248382626546225

namespace A010022

/-- `A064761(n)+A010015(n)` -/
def P18307248382626546225.Spec : Prop :=
  ∀ n, P18307248382626546225.a n = A010022 n

end A010022

/-! ## A010022.P14762878021320352342

`A135453(n)+A010018(n)`
-/

namespace A010022.P14762878021320352342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135453 n + A010018 n

end

end A010022.P14762878021320352342

namespace A010022

/-- `A135453(n)+A010018(n)` -/
def P14762878021320352342.Spec : Prop :=
  ∀ n, P14762878021320352342.a n = A010022 n

end A010022

/-!
# A010023: a(0) = 1, a(n) = 42*n^2 + 2 for n>0.

The programs for A010023, the canonical program `A010023.P7601445546392197100` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010023 has offset 0).

The definition of A010023 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010023.P7601445546392197100

`ogf((1+41x+41x^2+x^3)/(1-3x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010023

/-- `ogf((1+41x+41x^2+x^3)/(1-3x+3x^2-x^3))` -/
def P7601445546392197100.Spec : Prop :=
  ∀ n, P7601445546392197100.a n = A010023 n

theorem P7601445546392197100.correct : P7601445546392197100.Spec := by
  intro n
  simp only [A010023]

end A010023

/-! ## A010023.P4783785796878819577

`n²+(4*n)²+Δ[floor((2*n)²/(2*n+1))^3]+n²`
-/

namespace A010023.P4783785796878819577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((2 * n) ^ 2 : ℚ) / (2 * n + 1 : ℚ)⌋ ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (((4 * n) ^ 2 : ℤ) + (f1 (n + 1) - f1 n + (n ^ 2 : ℤ)))

end

end A010023.P4783785796878819577

namespace A010023

/-- `n²+(4*n)²+Δ[floor((2*n)²/(2*n+1))^3]+n²` -/
def P4783785796878819577.Spec : Prop :=
  ∀ n, P4783785796878819577.a n = A010023 n

end A010023

/-! ## A010023.P18232723411082171613

`(A064762(n)+1)*A040000(n)`
-/

namespace A010023.P18232723411082171613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A064762 n + 1) * A040000 n

end

end A010023.P18232723411082171613

namespace A010023

/-- `(A064762(n)+1)*A040000(n)` -/
def P18232723411082171613.Spec : Prop :=
  ∀ n, P18232723411082171613.a n = A010023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18232723411082171613.correct : P18232723411082171613.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010023] [A010023.P18232723411082171613.a, A010023.P7601445546392197100.a] [A040000, A040000.P13981935369101830614.a, A064762, A064762.P18116716922960969571.a]

end A010023

/-! ## A010023.P16963594913139137933

`A007899(2*n)`
-/

namespace A010023.P16963594913139137933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007899 (2 * n)

end

end A010023.P16963594913139137933

namespace A010023

/-- `A007899(2*n)` -/
def P16963594913139137933.Spec : Prop :=
  ∀ n, P16963594913139137933.a n = A010023 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16963594913139137933.correct : P16963594913139137933.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010023] [A010023.P16963594913139137933.a, A010023.P7601445546392197100.a] [A007899, A007899.P12298734640380958462.a]

end A010023

/-! ## A010023.P15601584840246047740

`record[A007899(and(n+1, n))]`
-/

namespace A010023.P15601584840246047740
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007899 (Nat.land (n + 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010023.P15601584840246047740

namespace A010023

/-- `record[A007899(and(n+1, n))]` -/
def P15601584840246047740.Spec : Prop :=
  ∀ n, P15601584840246047740.a n = A010023 n

end A010023

/-! ## A010023.P8154930704828885351

`ceil((A010011(2*n)+1)/2)`
-/

namespace A010023.P8154930704828885351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A010011 (2 * n) + 1 : ℚ) / 2⌉

end

end A010023.P8154930704828885351

namespace A010023

/-- `ceil((A010011(2*n)+1)/2)` -/
def P8154930704828885351.Spec : Prop :=
  ∀ n, P8154930704828885351.a n = A010023 n

end A010023

/-! ## A010023.P5268590358941407718

`record[A007899(n)^((n+1)%2)]`
-/

namespace A010023.P5268590358941407718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007899 n ^ ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010023.P5268590358941407718

namespace A010023

/-- `record[A007899(n)^((n+1)%2)]` -/
def P5268590358941407718.Spec : Prop :=
  ∀ n, P5268590358941407718.a n = A010023 n

end A010023

/-! ## A010023.P14327677813907874987

`A008264(4*n)`
-/

namespace A010023.P14327677813907874987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008264 (4 * n)

end

end A010023.P14327677813907874987

namespace A010023

/-- `A008264(4*n)` -/
def P14327677813907874987.Spec : Prop :=
  ∀ n, P14327677813907874987.a n = A010023 n

end A010023

/-!
# A010024: Coordination sequence for squashed {D_5}* lattice, perhaps the smallest example of a "non-superficial" lattice.

The programs for A010024, the canonical program `A010024.P11799905446374012052` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010024 has offset 0).

The definition of A010024 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010024.P11799905446374012052

`ogf((1+7x+22x^2+42x^3+7x^4+x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010024

/-- `ogf((1+7x+22x^2+42x^3+7x^4+x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P11799905446374012052.Spec : Prop :=
  ∀ n, P11799905446374012052.a n = A010024 n

theorem P11799905446374012052.correct : P11799905446374012052.Spec := by
  intro n
  simp only [A010024]

end A010024

/-!
# A010025: Crystal ball sequence for squashed {D_5}^* lattice, perhaps the smallest example of a "non-superficial" lattice.

The programs for A010025, the canonical program `A010025.P16591265211794771217` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010025 has offset 0).

The definition of A010025 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010025.P16591265211794771217

`ogf((1+7x+22x^2+42x^3+7x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010025

/-- `ogf((1+7x+22x^2+42x^3+7x^4+x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P16591265211794771217.Spec : Prop :=
  ∀ n, P16591265211794771217.a n = A010025 n

theorem P16591265211794771217.correct : P16591265211794771217.Spec := by
  intro n
  simp only [A010025]

end A010025

/-! ## A010025.P18095770870607995152

`n*(n*(n*(n*(8*n+15)+30)+45)+46)/12+1`
-/

namespace A010025.P18095770870607995152
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (n * (n * (n * (8 * n + 15) + 30) + 45) + 46) : ℚ) / 12 + 1

end

end A010025.P18095770870607995152

namespace A010025

/-- `n*(n*(n*(n*(8*n+15)+30)+45)+46)/12+1` -/
def P18095770870607995152.Spec : Prop :=
  ∀ n, P18095770870607995152.a n = (A010025 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P18095770870607995152.correct : P18095770870607995152.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010025, Nat.add_sub_cancel, A010025.P18095770870607995152.a, A010025.P16591265211794771217.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A010025

/-! ## A010025.P16299810594178579692

`∑[A010024(n)]`
-/

namespace A010025.P16299810594178579692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010024 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010025.P16299810594178579692

namespace A010025

/-- `∑[A010024(n)]` -/
def P16299810594178579692.Spec : Prop :=
  ∀ n, P16299810594178579692.a n = A010025 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16299810594178579692.correct : P16299810594178579692.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010025, Nat.add_sub_cancel, A010025.P16299810594178579692.f1, A010025.P16299810594178579692.a, A010025.P16591265211794771217.a, A010024, A010024.P11799905446374012052.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 7, 22, 42, 7, 1] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 7, 22, 42, 7, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010025

/-!
# A010026: Triangle read by rows: number of permutations of 1..n by length of longest run.

The programs for A010026, there is no canonical definition to state claims against.
-/

/-! ## A010026.P715050809380972953

`A211318(A038722(comp[∑[n]]))`
-/

namespace A010026.P715050809380972953
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211318 (A038722 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)).toNat

end

end A010026.P715050809380972953

/-! ## A010026.P12730459178973584816

`A121998(A091515(3*(n+1))-A056115(n))`
-/

namespace A010026.P12730459178973584816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121998 (A091515 (3 * (n + 1)) - A056115 n).toNat

end

end A010026.P12730459178973584816

/-!
# A010027: Triangle read by rows: T(n,k) is the number of permutations of [n] having k consecutive ascending pairs (0 <= k <= n-1).

The programs for A010027, the canonical program `A010027.P2698919876476170280` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010027 has offset 1).

The definition of A010027 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2551 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010027.P12454004003377325502

`A000255(col(n))*A007318(n)`
-/

namespace A010027.P12454004003377325502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000255 (SequenceMachineLib.triCol n) * A007318 n

end

end A010027.P12454004003377325502

namespace A010027

/-- `A000255(col(n))*A007318(n)` -/
def P12454004003377325502.Spec : Prop :=
  ∀ n, P12454004003377325502.a n = A010027 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12454004003377325502.correct : P12454004003377325502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010027] [A010027.P12454004003377325502.a, A010027.P2698919876476170280.a] [A000255, A000255.P10443310413278371170.a, A002262, A002262.P17823619022233514403.a, A007318, A007318.P11755526479805562006.a]

end A010027

/-! ## A010027.P2698919876476170280

`A000255(A002262(n))*A007318(n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010027

/-- `A000255(A002262(n))*A007318(n)` -/
def P2698919876476170280.Spec : Prop :=
  ∀ n, P2698919876476170280.a n = A010027 (n + 1)

theorem P2698919876476170280.correct : P2698919876476170280.Spec := by
  intro n
  simp only [A010027, Nat.add_sub_cancel]

end A010027

/-! ## A010027.P7136882413622433473

`A123513(A038722(n+1))`
-/

namespace A010027.P7136882413622433473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123513 (A038722 (n + 1)).toNat

end

end A010027.P7136882413622433473

namespace A010027

/-- `A123513(A038722(n+1))` -/
def P7136882413622433473.Spec : Prop :=
  ∀ n, P7136882413622433473.a n = A010027 (n + 1)

end A010027

/-!
# A010028: Triangle read by rows: T(n,k) is one-half the number of permutations of length n with exactly n-k rising or falling successions, for n >= 1, 1 <= k <= n. T(1,1) = 1 by convention.

The programs for A010028, there is no canonical definition to state claims against.
-/

/-! ## A010028.P13450593543117070206

`A086856(A038722(n+1))`
-/

namespace A010028.P13450593543117070206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086856 (A038722 (n + 1)).toNat

end

end A010028.P13450593543117070206

/-! ## A010028.P17446019653674179260

`A001100(A038722(n+1))/A040000(n)`
-/

namespace A010028.P17446019653674179260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001100 (A038722 (n + 1)).toNat : ℚ) / (A040000 n : ℚ)

end

end A010028.P17446019653674179260

/-!
# A010033: The one-sided one-lie Rényi-Ulam game: a(n) is the maximum size of a set M such that one can determine a chosen element x with at most n questions of the form "Is x in T?" for some set T, when the answer can be a lie once, but only when the true answer is Yes.

The programs for A010033, there is no canonical definition to state claims against.
-/

/-! ## A010033.P11661031258592629008

`A082447(A024175(n))`
-/

namespace A010033.P11661031258592629008
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082447 (A024175 n).toNat

end

end A010033.P11661031258592629008

/-! ## A010033.P2812026236886099888

`A055086(A148242(n))`
-/

namespace A010033.P2812026236886099888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055086 (A148242 n).toNat

end

end A010033.P2812026236886099888

/-! ## A010033.P16845661095324866175

`A276581(A151442(n))`
-/

namespace A010033.P16845661095324866175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A151442 n).toNat

end

end A010033.P16845661095324866175

/-! ## A010033.P17675658390465276930

`A103128(A002712(n+1))`
-/

namespace A010033.P17675658390465276930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103128 (A002712 (n + 1)).toNat

end

end A010033.P17675658390465276930

/-! ## A010033.P4185861446970640832

`A232746(A202135(n+1))`
-/

namespace A010033.P4185861446970640832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232746 (A202135 (n + 1)).toNat

end

end A010033.P4185861446970640832

/-!
# A010035: a(n) = 2*3^(2*n)-3^n.

The programs for A010035, the canonical program `A010035.P14596443823200811789` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010035 has offset 0).

The definition of A010035 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*3^(2*n)-3^n` (program `A010035.P14596443823200811789`, by `A010035.P14596443823200811789.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010035.P4392169653048046049

`ogf((1+3x)/(1-12x+27x^2))`
-/

namespace A010035.P4392169653048046049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -12, 27] n

end

end A010035.P4392169653048046049

namespace A010035

/-- `ogf((1+3x)/(1-12x+27x^2))` -/
def P4392169653048046049.Spec : Prop :=
  ∀ n, P4392169653048046049.a n = A010035 n

/-- Found by the tactic `generating_function`. -/
theorem P4392169653048046049.correct : P4392169653048046049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010035, Nat.add_sub_cancel, A010035.P4392169653048046049.a, A010035.P14596443823200811789.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A010035

/-! ## A010035.P14596443823200811789

`2*3^(2*n)-3^n`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010035

/-- `2*3^(2*n)-3^n` -/
def P14596443823200811789.Spec : Prop :=
  ∀ n, P14596443823200811789.a n = A010035 n

theorem P14596443823200811789.correct : P14596443823200811789.Spec := by
  intro n
  simp only [A010035]

end A010035

/-! ## A010035.P13255581966048511856

`12*a(n-1)-27*a(n-2)` with `a(0)=1, a(1)=15`
-/

namespace A010035.P13255581966048511856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  12 * a (n - 1) - 27 * a (n - 2)

end

end A010035.P13255581966048511856

namespace A010035

/-- `12*a(n-1)-27*a(n-2)` -/
def P13255581966048511856.Spec : Prop :=
  ∀ n, P13255581966048511856.a n = A010035 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13255581966048511856.correct : P13255581966048511856.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A010035, Nat.add_sub_cancel, A010035.P13255581966048511856.a, A010035.P14596443823200811789.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A010035, Nat.add_sub_cancel, A010035.P13255581966048511856.a, A010035.P14596443823200811789.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A010035

/-! ## A010035.P6230459798882918762

`Δ[(xor(1, 3^n)/2)²]`
-/

namespace A010035.P6230459798882918762
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.xor 1 (3 ^ n) : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P6230459798882918762

namespace A010035

/-- `Δ[(xor(1, 3^n)/2)²]` -/
def P6230459798882918762.Spec : Prop :=
  ∀ n, P6230459798882918762.a n = (A010035 n : ℚ)

end A010035

/-! ## A010035.P14280343562142647970

`lcm(1-Δ[3^n], 3^n)`
-/

namespace A010035.P14280343562142647970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))) (3 ^ n : ℤ)

end

end A010035.P14280343562142647970

namespace A010035

/-- `lcm(1-Δ[3^n], 3^n)` -/
def P14280343562142647970.Spec : Prop :=
  ∀ n, (P14280343562142647970.a n : ℤ) = A010035 n

end A010035

/-! ## A010035.P12810515243889063638

`Δ[∑[3*a(n-1)]²]` with `a(0)=0, a(1)=1`
-/

namespace A010035.P12810515243889063638
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f2 =>
  3 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A010035.P12810515243889063638

namespace A010035

/-- `Δ[∑[3*a(n-1)]²]` -/
def P12810515243889063638.Spec : Prop :=
  ∀ n, P12810515243889063638.a n = A010035 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12810515243889063638.correct : P12810515243889063638.Spec := by
  sequence_tactic Tactics.keepers_merged [A010035] [A010035.P12810515243889063638.f2, A010035.P12810515243889063638.f1, A010035.P12810515243889063638.a, A010035.P14596443823200811789.a] []

end A010035

/-! ## A010035.P15116701316300486798

`Δ[round(∑[3^((n-1)%(n+2))])²]`
-/

namespace A010035.P15116701316300486798
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (Int.tmod ((n : ℤ) - 1) (n + 2 : ℤ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P15116701316300486798

namespace A010035

/-- `Δ[round(∑[3^((n-1)%(n+2))])²]` -/
def P15116701316300486798.Spec : Prop :=
  ∀ n, P15116701316300486798.a n = A010035 n

end A010035

/-! ## A010035.P1446528287316340432

`A255442(2*n)`
-/

namespace A010035.P1446528287316340432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255442 (2 * n)

end

end A010035.P1446528287316340432

namespace A010035

/-- `A255442(2*n)` -/
def P1446528287316340432.Spec : Prop :=
  ∀ n, P1446528287316340432.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1446528287316340432.correct : P1446528287316340432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P1446528287316340432.a, A010035.P14596443823200811789.a] [A255442, A255442.P2349189798211441979.a]

end A010035

/-! ## A010035.P10069926946150363403

`Δ[A003462(n)²]`
-/

namespace A010035.P10069926946150363403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P10069926946150363403

namespace A010035

/-- `Δ[A003462(n)²]` -/
def P10069926946150363403.Spec : Prop :=
  ∀ n, P10069926946150363403.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10069926946150363403.correct : P10069926946150363403.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P10069926946150363403.f1, A010035.P10069926946150363403.a, A010035.P14596443823200811789.a] [A003462, A003462.P13985754852886705544.a]

end A010035

/-! ## A010035.P4151741700632504674

`Δ[A076040(n)²]`
-/

namespace A010035.P4151741700632504674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076040 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P4151741700632504674

namespace A010035

/-- `Δ[A076040(n)²]` -/
def P4151741700632504674.Spec : Prop :=
  ∀ n, P4151741700632504674.a n = A010035 n

end A010035

/-! ## A010035.P16581815521054820539

`Δ[A238976(n+1)]`
-/

namespace A010035.P16581815521054820539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238976 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P16581815521054820539

namespace A010035

/-- `Δ[A238976(n+1)]` -/
def P16581815521054820539.Spec : Prop :=
  ∀ n, P16581815521054820539.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16581815521054820539.correct : P16581815521054820539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P16581815521054820539.f1, A010035.P16581815521054820539.a, A010035.P14596443823200811789.a] [A238976, A238976.P9331913633270408167.a]

end A010035

/-! ## A010035.P5029831651028971517

`3^n*A048473(n)`
-/

namespace A010035.P5029831651028971517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A048473 n

end

end A010035.P5029831651028971517

namespace A010035

/-- `3^n*A048473(n)` -/
def P5029831651028971517.Spec : Prop :=
  ∀ n, P5029831651028971517.a n = A010035 n

/-- Found by the tactic `unfold_references`. -/
theorem P5029831651028971517.correct : P5029831651028971517.Spec := by
  intro n
  simp only [A010035, Nat.add_sub_cancel, A010035.P5029831651028971517.a, A010035.P14596443823200811789.a, A048473, A048473.P18137977496735268190.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A010035

/-! ## A010035.P17034640341497600533

`Δ[(1-A007051(n))²]`
-/

namespace A010035.P17034640341497600533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A007051 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P17034640341497600533

namespace A010035

/-- `Δ[(1-A007051(n))²]` -/
def P17034640341497600533.Spec : Prop :=
  ∀ n, P17034640341497600533.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17034640341497600533.correct : P17034640341497600533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P17034640341497600533.f1, A010035.P17034640341497600533.a, A010035.P14596443823200811789.a] [A007051, A007051.P7538091996316338365.a]

end A010035

/-! ## A010035.P11408178561715739604

`Δ[(2-A115098(n))²]`
-/

namespace A010035.P11408178561715739604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A115098 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P11408178561715739604

namespace A010035

/-- `Δ[(2-A115098(n))²]` -/
def P11408178561715739604.Spec : Prop :=
  ∀ n, P11408178561715739604.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11408178561715739604.correct : P11408178561715739604.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P11408178561715739604.f1, A010035.P11408178561715739604.a, A010035.P14596443823200811789.a] [A115098, A115098.P17482726207794591744.a]

end A010035

/-! ## A010035.P9653893306459365299

`Δ[A232801(2*n)²]`
-/

namespace A010035.P9653893306459365299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232801 (2 * n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P9653893306459365299

namespace A010035

/-- `Δ[A232801(2*n)²]` -/
def P9653893306459365299.Spec : Prop :=
  ∀ n, P9653893306459365299.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9653893306459365299.correct : P9653893306459365299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P9653893306459365299.f1, A010035.P9653893306459365299.a, A010035.P14596443823200811789.a] [A232801, A232801.P430984354447071122.a]

end A010035

/-! ## A010035.P1475310390889655895

`Δ[(A024023(n)/2)²]`
-/

namespace A010035.P1475310390889655895
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A024023 n : ℚ) / 2) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P1475310390889655895

namespace A010035

/-- `Δ[(A024023(n)/2)²]` -/
def P1475310390889655895.Spec : Prop :=
  ∀ n, P1475310390889655895.a n = (A010035 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1475310390889655895.correct : P1475310390889655895.Spec := by
  intro n
  simp only [A010035, Nat.add_sub_cancel, A010035.P1475310390889655895.f1, A010035.P1475310390889655895.a, A010035.P14596443823200811789.a, A024023, A024023.P3457506902639293536.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A010035

/-! ## A010035.P4109736636953412555

`3^n*∑[A003946(n)]`
-/

namespace A010035.P4109736636953412555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A010035.P4109736636953412555

namespace A010035

/-- `3^n*∑[A003946(n)]` -/
def P4109736636953412555.Spec : Prop :=
  ∀ n, P4109736636953412555.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4109736636953412555.correct : P4109736636953412555.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P4109736636953412555.f1, A010035.P4109736636953412555.a, A010035.P14596443823200811789.a] [A003946, A003946.P16906267465822723131.a]

end A010035

/-! ## A010035.P12935381599351640770

`3^n*A154992(n+2)`
-/

namespace A010035.P12935381599351640770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ n : ℤ) * A154992 (n + 2)

end

end A010035.P12935381599351640770

namespace A010035

/-- `3^n*A154992(n+2)` -/
def P12935381599351640770.Spec : Prop :=
  ∀ n, P12935381599351640770.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12935381599351640770.correct : P12935381599351640770.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P12935381599351640770.a, A010035.P14596443823200811789.a] [A154992, A154992.P16188601840061605728.a]

end A010035

/-! ## A010035.P10906566279786761533

`Δ[(1-A124302(n+1))²]`
-/

namespace A010035.P10906566279786761533
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A124302 (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P10906566279786761533

namespace A010035

/-- `Δ[(1-A124302(n+1))²]` -/
def P10906566279786761533.Spec : Prop :=
  ∀ n, P10906566279786761533.a n = A010035 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10906566279786761533.correct : P10906566279786761533.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P10906566279786761533.f1, A010035.P10906566279786761533.a, A010035.P14596443823200811789.a] [A124302, A124302.P7197067930557024172.a]

end A010035

/-! ## A010035.P1740276914388469911

`Δ[(A029858(n+1)/3)²]`
-/

namespace A010035.P1740276914388469911
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A029858 (n + 1) : ℚ) / 3) ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010035.P1740276914388469911

namespace A010035

/-- `Δ[(A029858(n+1)/3)²]` -/
def P1740276914388469911.Spec : Prop :=
  ∀ n, P1740276914388469911.a n = (A010035 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1740276914388469911.correct : P1740276914388469911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010035] [A010035.P1740276914388469911.f1, A010035.P1740276914388469911.a, A010035.P14596443823200811789.a] [A029858, A029858.P4049020238019730915.a]

end A010035

/-!
# A010036: Sum of 2^n, ..., 2^(n+1) - 1.

The programs for A010036, the canonical program `A010036.P12538248890259366078` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010036 has offset 0).

The definition of A010036 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010036.P12538248890259366078

`ogf((1-x)/(1-6x+8x^2))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010036

/-- `ogf((1-x)/(1-6x+8x^2))` -/
def P12538248890259366078.Spec : Prop :=
  ∀ n, P12538248890259366078.a n = A010036 n

theorem P12538248890259366078.correct : P12538248890259366078.Spec := by
  intro n
  simp only [A010036]

end A010036

/-! ## A010036.P12471279002526875859

`3*2^(2*n-1)-2^(n-1)`
-/

namespace A010036.P12471279002526875859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 * (2 : ℚ) ^ ((2 * n : ℤ) - 1 : ℤ) - (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A010036.P12471279002526875859

namespace A010036

/-- `3*2^(2*n-1)-2^(n-1)` -/
def P12471279002526875859.Spec : Prop :=
  ∀ n, P12471279002526875859.a n = (A010036 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12471279002526875859.correct : P12471279002526875859.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P12471279002526875859.a, A010036.P12538248890259366078.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A010036

/-! ## A010036.P17163158867619954185

`6*a(n-1)-8*a(n-2)` with `a(0)=1, a(1)=5`
-/

namespace A010036.P17163158867619954185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  6 * a (n - 1) - 8 * a (n - 2)

end

end A010036.P17163158867619954185

namespace A010036

/-- `6*a(n-1)-8*a(n-2)` -/
def P17163158867619954185.Spec : Prop :=
  ∀ n, P17163158867619954185.a n = A010036 n

/-- Found by the tactic `generating_function`. -/
theorem P17163158867619954185.correct : P17163158867619954185.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P17163158867619954185.a, A010036.P12538248890259366078.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A010036

/-! ## A010036.P1121981778980413412

`C(2^n, 2)+4^n`
-/

namespace A010036.P1121981778980413412
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 ^ n) 2 + 4 ^ n

end

end A010036.P1121981778980413412

namespace A010036

/-- `C(2^n, 2)+4^n` -/
def P1121981778980413412.Spec : Prop :=
  ∀ n, (P1121981778980413412.a n : ℤ) = A010036 n

/-- Found by the tactic `generating_function`. -/
theorem P1121981778980413412.correct : P1121981778980413412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P1121981778980413412.a, A010036.P12538248890259366078.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A010036

/-! ## A010036.P4825915347816237173

`or(C(2^n, 2), 4^n)`
-/

namespace A010036.P4825915347816237173
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (Nat.choose (2 ^ n) 2) (4 ^ n)

end

end A010036.P4825915347816237173

namespace A010036

/-- `or(C(2^n, 2), 4^n)` -/
def P4825915347816237173.Spec : Prop :=
  ∀ n, (P4825915347816237173.a n : ℤ) = A010036 n

end A010036

/-! ## A010036.P4466856333807847224

`xor(4^n, C(2^n, 2))`
-/

namespace A010036.P4466856333807847224
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (4 ^ n) (Nat.choose (2 ^ n) 2)

end

end A010036.P4466856333807847224

namespace A010036

/-- `xor(4^n, C(2^n, 2))` -/
def P4466856333807847224.Spec : Prop :=
  ∀ n, (P4466856333807847224.a n : ℤ) = A010036 n

end A010036

/-! ## A010036.P2734121982024526527

`Δ[∑{#}[n-1, 2^(n-1+#)]]`
-/

namespace A010036.P2734121982024526527
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1).toNat, (2 : ℚ) ^ ((n : ℤ) - 1 + (k : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P2734121982024526527

namespace A010036

/-- `Δ[∑{#}[n-1, 2^(n-1+#)]]` -/
def P2734121982024526527.Spec : Prop :=
  ∀ n, P2734121982024526527.a n = (A010036 n : ℚ)

end A010036

/-! ## A010036.P17518257514998418892

`(lcm(3, 2^n)-1)*2^(n-1)`
-/

namespace A010036.P17518257514998418892
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((Nat.lcm 3 (2 ^ n) : ℤ) - 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A010036.P17518257514998418892

namespace A010036

/-- `(lcm(3, 2^n)-1)*2^(n-1)` -/
def P17518257514998418892.Spec : Prop :=
  ∀ n, P17518257514998418892.a n = (A010036 n : ℚ)

end A010036

/-! ## A010036.P12631346418945528380

`2^(n-1)+4*a(n-1)` with `a(0)=1`
-/

namespace A010036.P12631346418945528380
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + 4 * a (n - 1)

end

end A010036.P12631346418945528380

namespace A010036

/-- `2^(n-1)+4*a(n-1)` -/
def P12631346418945528380.Spec : Prop :=
  ∀ n, P12631346418945528380.a n = (A010036 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P12631346418945528380.correct : P12631346418945528380.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P12631346418945528380.a, A010036.P12538248890259366078.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A010036

/-! ## A010036.P7402592729377211870

`or(4*a(n-1), 2^(n-1))` with `a(0)=1`
-/

namespace A010036.P7402592729377211870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (4 * a (n - 1)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A010036.P7402592729377211870

namespace A010036

/-- `or(4*a(n-1), 2^(n-1))` -/
def P7402592729377211870.Spec : Prop :=
  ∀ n, P7402592729377211870.a n = A010036 n

end A010036

/-! ## A010036.P15910155779691708842

`xor(4*a(n-1), 2^(n-1))` with `a(0)=1`
-/

namespace A010036.P15910155779691708842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.xor (4 * a (n - 1)) (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)))

end

end A010036.P15910155779691708842

namespace A010036

/-- `xor(4*a(n-1), 2^(n-1))` -/
def P15910155779691708842.Spec : Prop :=
  ∀ n, P15910155779691708842.a n = A010036 n

end A010036

/-! ## A010036.P7236627632109758797

`Δ[A006516(n)]`
-/

namespace A010036.P7236627632109758797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006516 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P7236627632109758797

namespace A010036

/-- `Δ[A006516(n)]` -/
def P7236627632109758797.Spec : Prop :=
  ∀ n, P7236627632109758797.a n = A010036 n

end A010036

/-! ## A010036.P16193664218739033329

`Δ[A134169(n)]`
-/

namespace A010036.P16193664218739033329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134169 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P16193664218739033329

namespace A010036

/-- `Δ[A134169(n)]` -/
def P16193664218739033329.Spec : Prop :=
  ∀ n, P16193664218739033329.a n = A010036 n

end A010036

/-! ## A010036.P1845033386994075100

`A136488(Δ[n²])`
-/

namespace A010036.P1845033386994075100
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136488 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A010036.P1845033386994075100

namespace A010036

/-- `A136488(Δ[n²])` -/
def P1845033386994075100.Spec : Prop :=
  ∀ n, P1845033386994075100.a n = A010036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1845033386994075100.correct : P1845033386994075100.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010036] [A010036.P1845033386994075100.f1, A010036.P1845033386994075100.a, A010036.P12538248890259366078.a] [A136488, A136488.P11682664836483764161.a, A005418, A005418.P8346751238457652040.a]

end A010036

/-! ## A010036.P5513832484383920135

`Δ[Δ[A006095(n)]]`
-/

namespace A010036.P5513832484383920135
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006095 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P5513832484383920135

namespace A010036

/-- `Δ[Δ[A006095(n)]]` -/
def P5513832484383920135.Spec : Prop :=
  ∀ n, P5513832484383920135.a n = A010036 n

end A010036

/-! ## A010036.P5799919975875296581

`Δ[A007179(2*n)]`
-/

namespace A010036.P5799919975875296581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007179 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P5799919975875296581

namespace A010036

/-- `Δ[A007179(2*n)]` -/
def P5799919975875296581.Spec : Prop :=
  ∀ n, P5799919975875296581.a n = A010036 n

end A010036

/-! ## A010036.P612702770182349277

`Δ[A137173(2*n)]`
-/

namespace A010036.P612702770182349277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137173 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P612702770182349277

namespace A010036

/-- `Δ[A137173(2*n)]` -/
def P612702770182349277.Spec : Prop :=
  ∀ n, P612702770182349277.a n = A010036 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P612702770182349277.correct : P612702770182349277.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010036] [A010036.P612702770182349277.f1, A010036.P612702770182349277.a, A010036.P12538248890259366078.a] [A137173, A137173.P8431653594042647780.a]

end A010036

/-! ## A010036.P10516537480673231268

`Δ[A020515(n)/2]`
-/

namespace A010036.P10516537480673231268
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020515 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P10516537480673231268

namespace A010036

/-- `Δ[A020515(n)/2]` -/
def P10516537480673231268.Spec : Prop :=
  ∀ n, P10516537480673231268.a n = (A010036 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10516537480673231268.correct : P10516537480673231268.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P10516537480673231268.f1, A010036.P10516537480673231268.a, A010036.P12538248890259366078.a, A020515, A020515.P9986950794544563724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -6, 8] [1] [1, -6, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010036

/-! ## A010036.P564173502443736686

`Δ[A020522(n)/2]`
-/

namespace A010036.P564173502443736686
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A020522 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P564173502443736686

namespace A010036

/-- `Δ[A020522(n)/2]` -/
def P564173502443736686.Spec : Prop :=
  ∀ n, P564173502443736686.a n = (A010036 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P564173502443736686.correct : P564173502443736686.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P564173502443736686.f1, A010036.P564173502443736686.a, A010036.P12538248890259366078.a, A020522, A020522.P10227953348410881457.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -6, 8] [1] [1, -6, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010036

/-! ## A010036.P16399511745876206022

`Δ[A156589(n)/2]`
-/

namespace A010036.P16399511745876206022
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A156589 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A010036.P16399511745876206022

namespace A010036

/-- `Δ[A156589(n)/2]` -/
def P16399511745876206022.Spec : Prop :=
  ∀ n, P16399511745876206022.a n = (A010036 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P16399511745876206022.correct : P16399511745876206022.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A010036, Nat.add_sub_cancel, A010036.P16399511745876206022.f1, A010036.P16399511745876206022.a, A010036.P12538248890259366078.a, A156589, A156589.P6108127963412924824.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 2 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 2) [1, -1] [1, -6, 8] [1] [1, -6, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A010036

/-!
# A010039: High-temperature expansion of Ising model susceptibility chi_2 for square lattice.

The programs for A010039, there is no canonical definition to state claims against.
-/

/-! ## A010039.P10272888454769117275

`A008574(A124212(n)-A011782(n))`
-/

namespace A010039.P10272888454769117275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A124212 n - A011782 n).toNat

end

end A010039.P10272888454769117275

/-!
# A010040: High-temperature expansion of Ising model susceptibility chi_2 for cubic lattice.

The programs for A010040, there is no canonical definition to state claims against.
-/

/-! ## A010040.P6803036905302469327

`A008458(A229558(n)-A324328(n))`
-/

namespace A010040.P6803036905302469327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 (A229558 n - A324328 n).toNat

end

end A010040.P6803036905302469327

/-!
# A010042: High-temperature expansion of Ising model susceptibility mu_2 for square lattice.

The programs for A010042, there is no canonical definition to state claims against.
-/

/-! ## A010042.P2377678788483867800

`4*A228087(A092391(n^(n+2)))`
-/

namespace A010042.P2377678788483867800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A228087 (A092391 (n ^ (n + 2))).toNat

end

end A010042.P2377678788483867800

/-!
# A010048: Triangle of Fibonomial coefficients, read by rows.

The programs for A010048, there is no canonical definition to state claims against.
-/

/-! ## A010048.P4509337357632413689

`abs(A055870(n))`
-/

namespace A010048.P4509337357632413689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A055870 n|

end

end A010048.P4509337357632413689

/-! ## A010048.P12177162393611563883

`gcd(A000038(n), A055870(n))`
-/

namespace A010048.P12177162393611563883
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A055870 n)

end

end A010048.P12177162393611563883

/-! ## A010048.P14435438842896558284

`lcm(A020985(n), A055870(n))`
-/

namespace A010048.P14435438842896558284
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A055870 n)

end

end A010048.P14435438842896558284

/-! ## A010048.P1786892443946792745

`A055870(n)*A087960(A002262(n))`
-/

namespace A010048.P1786892443946792745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055870 n * A087960 (A002262 n).toNat

end

end A010048.P1786892443946792745

/-! ## A010048.P45718695220661779

`A055870(n)*A057077(A002260(n+1))`
-/

namespace A010048.P45718695220661779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055870 n * A057077 (A002260 (n + 1)).toNat

end

end A010048.P45718695220661779

/-! ## A010048.P6054052431591383835

`gcd(A010816(n)-A055870(n), A010816(n))`
-/

namespace A010048.P6054052431591383835
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010816 n - A055870 n) (A010816 n)

end

end A010048.P6054052431591383835

/-! ## A010048.P14975554093624419771

`sqrt(A055870(n)^(2%A007448(n)))`
-/

namespace A010048.P14975554093624419771
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((A055870 n : ℚ) ^ (Int.tmod 2 (A007448 n) : ℤ) : ℝ)

end

end A010048.P14975554093624419771

/-! ## A010048.P7660515103524334117

`∑{d}[A055870(n), A000010(#)]`
-/

namespace A010048.P7660515103524334117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055870 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A010048.P7660515103524334117

/-! ## A010048.P18124646370024908052

`A385626(n)/A007318(n)`
-/

namespace A010048.P18124646370024908052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A385626 n : ℚ) / (A007318 n : ℚ)

end

end A010048.P18124646370024908052

/-! ## A010048.P6131705382722290087

`A055870(n)*A099927(n)/A383715(n)`
-/

namespace A010048.P6131705382722290087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055870 n * A099927 n : ℚ) / (A383715 n : ℚ)

end

end A010048.P6131705382722290087

/-!
# A010049: Second-order Fibonacci numbers.

The programs for A010049, the canonical program `A010049.P2470396957428042949` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010049 has offset 0).

The definition of A010049 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010049.P3794886689571184061

`ogf((x-x^2)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A010049.P3794886689571184061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -1] [1, -2, -1, 2, 1] n

end

end A010049.P3794886689571184061

namespace A010049

/-- `ogf((x-x^2)/(1-2x-x^2+2x^3+x^4))` -/
def P3794886689571184061.Spec : Prop :=
  ∀ n, P3794886689571184061.a n = A010049 n

end A010049

/-! ## A010049.P9530727180209821731

`a(n-1)+a(n-2)+A000045(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A010049.P9530727180209821731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  a (n - 1) + a (n - 2) + A000045 (n - 2)

end

end A010049.P9530727180209821731

namespace A010049

/-- `a(n-1)+a(n-2)+A000045(n-2)` -/
def P9530727180209821731.Spec : Prop :=
  ∀ n, P9530727180209821731.a n = A010049 n

end A010049

/-! ## A010049.P17521659464657169288

`A000045(n)+∑{#}[n-1, A000045(#)*A000045(n-1-#)]`
-/

namespace A010049.P17521659464657169288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + ∑ k ∈ Finset.range (f1 n + 1).toNat, A000045 k * A000045 ((n : ℤ) - 1 - (k : ℤ)).toNat

end

end A010049.P17521659464657169288

namespace A010049

/-- `A000045(n)+∑{#}[n-1, A000045(#)*A000045(n-1-#)]` -/
def P17521659464657169288.Spec : Prop :=
  ∀ n, P17521659464657169288.a n = A010049 n

end A010049

/-! ## A010049.P2470396957428042949

`(3-n)*a(n-1)+n*a(n-2)+n*a(n-3)` with `a(0)=0, a(1)=1, a(2)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010049

/-- `(3-n)*a(n-1)+n*a(n-2)+n*a(n-3)` -/
def P2470396957428042949.Spec : Prop :=
  ∀ n, P2470396957428042949.a n = A010049 n

theorem P2470396957428042949.correct : P2470396957428042949.Spec := by
  intro n
  simp only [A010049]

end A010049

/-! ## A010049.P1509584499626830658

`∑{#}[n-1, (#+1)*C(n-#-1, #)]`
-/

namespace A010049.P1509584499626830658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (k + 1) * Nat.choose ((n : ℤ) - (k : ℤ) - 1).toNat k

end

end A010049.P1509584499626830658

namespace A010049

/-- `∑{#}[n-1, (#+1)*C(n-#-1, #)]` -/
def P1509584499626830658.Spec : Prop :=
  ∀ n, (P1509584499626830658.a n : ℤ) = A010049 n

end A010049

/-! ## A010049.P15075407827117590176

`∑[A006367(abs(1-n))]`
-/

namespace A010049.P15075407827117590176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006367 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010049.P15075407827117590176

namespace A010049

/-- `∑[A006367(abs(1-n))]` -/
def P15075407827117590176.Spec : Prop :=
  ∀ n, P15075407827117590176.a n = A010049 n

end A010049

/-! ## A010049.P10014899557257990793

`A006367(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A010049.P10014899557257990793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A006367 (n - 1) + a (n - 1)

end

end A010049.P10014899557257990793

namespace A010049

/-- `A006367(n-1)+a(n-1)` -/
def P10014899557257990793.Spec : Prop :=
  ∀ n, P10014899557257990793.a n = A010049 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10014899557257990793.correct : P10014899557257990793.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010049] [A010049.P10014899557257990793.a, A010049.P2470396957428042949.a] [A006367, A006367.P14194102360147231418.a]

end A010049

/-! ## A010049.P17551087170831999653

`A208354(n)-A212804(n)`
-/

namespace A010049.P17551087170831999653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208354 n - A212804 n

end

end A010049.P17551087170831999653

namespace A010049

/-- `A208354(n)-A212804(n)` -/
def P17551087170831999653.Spec : Prop :=
  ∀ n, P17551087170831999653.a n = A010049 n

end A010049

/-! ## A010049.P8241412848561268523

`A006367(n+1)-A000045(n)`
-/

namespace A010049.P8241412848561268523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006367 (n + 1) - A000045 n

end

end A010049.P8241412848561268523

namespace A010049

/-- `A006367(n+1)-A000045(n)` -/
def P8241412848561268523.Spec : Prop :=
  ∀ n, P8241412848561268523.a n = A010049 n

end A010049

/-! ## A010049.P18293611908308727199

`A094188(n+2)-A078024(n)`
-/

namespace A010049.P18293611908308727199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094188 (n + 2) - A078024 n

end

end A010049.P18293611908308727199

namespace A010049

/-- `A094188(n+2)-A078024(n)` -/
def P18293611908308727199.Spec : Prop :=
  ∀ n, P18293611908308727199.a n = A010049 n

end A010049

/-! ## A010049.P3487031845084479132

`A006367(n+1)-A212804(n+1)`
-/

namespace A010049.P3487031845084479132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006367 (n + 1) - A212804 (n + 1)

end

end A010049.P3487031845084479132

namespace A010049

/-- `A006367(n+1)-A212804(n+1)` -/
def P3487031845084479132.Spec : Prop :=
  ∀ n, P3487031845084479132.a n = A010049 n

end A010049

/-! ## A010049.P11423074737625726743

`A191830(n+1)-A240847(n+1)`
-/

namespace A010049.P11423074737625726743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191830 (n + 1) - A240847 (n + 1)

end

end A010049.P11423074737625726743

namespace A010049

/-- `A191830(n+1)-A240847(n+1)` -/
def P11423074737625726743.Spec : Prop :=
  ∀ n, P11423074737625726743.a n = A010049 n

end A010049

/-! ## A010049.P13150482651616374806

`A000045(n+1)-A240847(n+2)`
-/

namespace A010049.P13150482651616374806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) - A240847 (n + 2)

end

end A010049.P13150482651616374806

namespace A010049

/-- `A000045(n+1)-A240847(n+2)` -/
def P13150482651616374806.Spec : Prop :=
  ∀ n, P13150482651616374806.a n = A010049 n

end A010049

/-! ## A010049.P10440082662282162448

`A006367(n+1)-A053602(2*n)`
-/

namespace A010049.P10440082662282162448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006367 (n + 1) - A053602 (2 * n)

end

end A010049.P10440082662282162448

namespace A010049

/-- `A006367(n+1)-A053602(2*n)` -/
def P10440082662282162448.Spec : Prop :=
  ∀ n, P10440082662282162448.a n = A010049 n

end A010049

/-! ## A010049.P11373088507368547772

`A006367(n+1)-(A002062(n)-n)`
-/

namespace A010049.P11373088507368547772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006367 (n + 1) - (A002062 n - (n : ℤ))

end

end A010049.P11373088507368547772

namespace A010049

/-- `A006367(n+1)-(A002062(n)-n)` -/
def P11373088507368547772.Spec : Prop :=
  ∀ n, P11373088507368547772.a n = A010049 n

end A010049

/-! ## A010049.P16322227903117753081

`A006367(n+1)-A006355(n+1)/2`
-/

namespace A010049.P16322227903117753081
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006367 (n + 1) : ℚ) - (A006355 (n + 1) : ℚ) / 2

end

end A010049.P16322227903117753081

namespace A010049

/-- `A006367(n+1)-A006355(n+1)/2` -/
def P16322227903117753081.Spec : Prop :=
  ∀ n, P16322227903117753081.a n = (A010049 n : ℚ)

end A010049

/-! ## A010049.P5520514671414658867

`A006367(n+1)-A118658(n+1)/2`
-/

namespace A010049.P5520514671414658867
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006367 (n + 1) : ℚ) - (A118658 (n + 1) : ℚ) / 2

end

end A010049.P5520514671414658867

namespace A010049

/-- `A006367(n+1)-A118658(n+1)/2` -/
def P5520514671414658867.Spec : Prop :=
  ∀ n, P5520514671414658867.a n = (A010049 n : ℚ)

end A010049

/-! ## A010049.P6237990502854204267

`A000045(n)+A208354(n)-A000045(n+1)`
-/

namespace A010049.P6237990502854204267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n + (A208354 n - A000045 (n + 1))

end

end A010049.P6237990502854204267

namespace A010049

/-- `A000045(n)+A208354(n)-A000045(n+1)` -/
def P6237990502854204267.Spec : Prop :=
  ∀ n, P6237990502854204267.a n = A010049 n

end A010049

/-! ## A010049.P9915452916331838883

`A006355(n+1)-(A240847(n+1)+A240847(n))`
-/

namespace A010049.P9915452916331838883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (n + 1) - (A240847 (n + 1) + A240847 n)

end

end A010049.P9915452916331838883

namespace A010049

/-- `A006355(n+1)-(A240847(n+1)+A240847(n))` -/
def P9915452916331838883.Spec : Prop :=
  ∀ n, P9915452916331838883.a n = A010049 n

end A010049

/-!
# A010050: a(n) = (2n)!.

The programs for A010050, the canonical program `A010050.P16096830225553856271` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010050 has offset 0).

The definition of A010050 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2*n)!` (program `A010050.P16096830225553856271`, by `A010050.P16096830225553856271.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010050.P16096830225553856271

`(2*n)!`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010050

/-- `(2*n)!` -/
def P16096830225553856271.Spec : Prop :=
  ∀ n, (P16096830225553856271.a n : ℤ) = A010050 n

theorem P16096830225553856271.correct : P16096830225553856271.Spec := by
  intro n
  simp only [A010050]

end A010050

/-! ## A010050.P11214335951363263180

`2^n*A000680(n)`
-/

namespace A010050.P11214335951363263180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000680 n

end

end A010050.P11214335951363263180

namespace A010050

/-- `2^n*A000680(n)` -/
def P11214335951363263180.Spec : Prop :=
  ∀ n, P11214335951363263180.a n = A010050 n

end A010050

/-! ## A010050.P9842842903253810499

`record[∏[xor(1, -n)]]`
-/

namespace A010050.P9842842903253810499
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010050.P9842842903253810499

namespace A010050

/-- `record[∏[xor(1, -n)]]` -/
def P9842842903253810499.Spec : Prop :=
  ∀ n, P9842842903253810499.a n = A010050 n

end A010050

/-! ## A010050.P8180817092779196627

`and((n+n)!, -1)`
-/

namespace A010050.P8180817092779196627
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (Nat.factorial (n + n) : ℤ) (-1)

end

end A010050.P8180817092779196627

namespace A010050

/-- `and((n+n)!, -1)` -/
def P8180817092779196627.Spec : Prop :=
  ∀ n, P8180817092779196627.a n = A010050 n

end A010050

/-! ## A010050.P13972946727625059899

`record[and(col(n), -2)!]`
-/

namespace A010050.P13972946727625059899
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.land (SequenceMachineLib.triCol n : ℤ) (-2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010050.P13972946727625059899

namespace A010050

/-- `record[and(col(n), -2)!]` -/
def P13972946727625059899.Spec : Prop :=
  ∀ n, (P13972946727625059899.a n : ℤ) = A010050 n

end A010050

/-!
# A010051: Characteristic function of primes: 1 if n is prime, else 0.

The programs for A010051, the canonical program `A010051.P2964579406648181973` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010051 has offset 1).

The definition of A010051 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A010051.anchor (n : ℕ) (hn : 1 ≤ n) : A010051 n = if n.Prime then 1 else 0` in `Proof.A010.A010051`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010051.P10934379460209467284

`∑{d}[n+1, A008683(#)*A001221((n+1)/#)]`
-/

namespace A010051.P10934379460209467284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A008683 d * A001221 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A010051.P10934379460209467284

namespace A010051

/-- `∑{d}[n+1, A008683(#)*A001221((n+1)/#)]` -/
def P10934379460209467284.Spec : Prop :=
  ∀ n, P10934379460209467284.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P7405246125890730023

`A008683(n+1)*∑{d}[n+1, A008683(#)*A001221(#)]`
-/

namespace A010051.P7405246125890730023
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008683 (n + 1) * (∑ d ∈ Nat.divisors (f1 n), A008683 d * A001221 d)

end

end A010051.P7405246125890730023

namespace A010051

/-- `A008683(n+1)*∑{d}[n+1, A008683(#)*A001221(#)]` -/
def P7405246125890730023.Spec : Prop :=
  ∀ n, P7405246125890730023.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P15078252821583414300

`A100995(n+1)-sqrt(A100995(n+1)*A193056(n+1))`
-/

namespace A010051.P15078252821583414300
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A100995 (n + 1) : ℝ) - Real.sqrt (A100995 (n + 1) * A193056 (n + 1) : ℝ)

end

end A010051.P15078252821583414300

namespace A010051

/-- `A100995(n+1)-sqrt(A100995(n+1)*A193056(n+1))` -/
def P15078252821583414300.Spec : Prop :=
  ∀ n, P15078252821583414300.a n = (A010051 (n + 1) : ℝ)

end A010051

/-! ## A010051.P11046804377853198888

`A014963(n+1)-A072211(n+1)`
-/

namespace A010051.P11046804377853198888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (n + 1) - A072211 (n + 1)

end

end A010051.P11046804377853198888

namespace A010051

/-- `A014963(n+1)-A072211(n+1)` -/
def P11046804377853198888.Spec : Prop :=
  ∀ n, P11046804377853198888.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P15006502364987268373

`(abs(n-1)!%(n+1))%2`
-/

namespace A010051.P15006502364987268373
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial |(n : ℤ) - 1|.toNat % (n + 1) % 2

end

end A010051.P15006502364987268373

namespace A010051

/-- `(abs(n-1)!%(n+1))%2` -/
def P15006502364987268373.Spec : Prop :=
  ∀ n, (P15006502364987268373.a n : ℤ) = A010051 (n + 1)

end A010051

/-! ## A010051.P13522150849840810796

`Δ[fp[p?[comp[n²]]]]`
-/

namespace A010051.P13522150849840810796
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f4 j ≠ x) n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).Prime) n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A010051.P13522150849840810796

namespace A010051

/-- `Δ[fp[p?[comp[n²]]]]` -/
def P13522150849840810796.Spec : Prop :=
  ∀ n, P13522150849840810796.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P8739887427668209959

`C(C(2, ∑{e}[n+1, #]), 2)`
-/

namespace A010051.P8739887427668209959
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.choose 2 (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p)) 2

end

end A010051.P8739887427668209959

namespace A010051

/-- `C(C(2, ∑{e}[n+1, #]), 2)` -/
def P8739887427668209959.Spec : Prop :=
  ∀ n, (P8739887427668209959.a n : ℤ) = A010051 (n + 1)

end A010051

/-! ## A010051.P9154149505774802930

`∑{p}[n+1, val(#, n+1)]`
-/

namespace A010051.P9154149505774802930
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.valuation p (n + 1)

end

end A010051.P9154149505774802930

namespace A010051

/-- `∑{p}[n+1, val(#, n+1)]` -/
def P9154149505774802930.Spec : Prop :=
  ∀ n, (P9154149505774802930.a n : ℤ) = A010051 (n + 1)

end A010051

/-! ## A010051.P2964579406648181973

`∑{p}[n+1, C(#, n+1)]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010051

/-- `∑{p}[n+1, C(#, n+1)]` -/
def P2964579406648181973.Spec : Prop :=
  ∀ n, (P2964579406648181973.a n : ℤ) = A010051 (n + 1)

theorem P2964579406648181973.correct : P2964579406648181973.Spec := by
  intro n
  simp only [A010051, Nat.add_sub_cancel]

end A010051

/-! ## A010051.P12568999714359381964

`C(n, ∏{e}[n+1, n*#])`
-/

namespace A010051.P12568999714359381964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (∏ p ∈ Nat.primeFactors (f1 n), n * Nat.factorization (f1 n) p)

end

end A010051.P12568999714359381964

namespace A010051

/-- `C(n, ∏{e}[n+1, n*#])` -/
def P12568999714359381964.Spec : Prop :=
  ∀ n, (P12568999714359381964.a n : ℤ) = A010051 (n + 1)

end A010051

/-! ## A010051.P4928636940456773008

`∑{p}[n+1, floor(#/(n+1))]`
-/

namespace A010051.P4928636940456773008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), ⌊(p : ℚ) / (n + 1 : ℚ)⌋

end

end A010051.P4928636940456773008

namespace A010051

/-- `∑{p}[n+1, floor(#/(n+1))]` -/
def P4928636940456773008.Spec : Prop :=
  ∀ n, P4928636940456773008.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P17178112988930843511

`floor(n/(∑{d}[n+1, #]-2))`
-/

namespace A010051.P17178112988930843511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) - 2 : ℚ)⌋

end

end A010051.P17178112988930843511

namespace A010051

/-- `floor(n/(∑{d}[n+1, #]-2))` -/
def P17178112988930843511.Spec : Prop :=
  ∀ n, P17178112988930843511.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P14897694917674288065

`∏{p}[n+1, ceil(#/n)]-1`
-/

namespace A010051.P14897694917674288065
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ⌈(p : ℚ) / (n : ℚ)⌉ - 1

end

end A010051.P14897694917674288065

namespace A010051

/-- `∏{p}[n+1, ceil(#/n)]-1` -/
def P14897694917674288065.Spec : Prop :=
  ∀ n, P14897694917674288065.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P3997237819277685567

`floor(n^(1-∑{e}[n+1, #]))`
-/

namespace A010051.P3997237819277685567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) ^ (1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) : ℤ)⌋

end

end A010051.P3997237819277685567

namespace A010051

/-- `floor(n^(1-∑{e}[n+1, #]))` -/
def P3997237819277685567.Spec : Prop :=
  ∀ n, P3997237819277685567.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P13246369242999018090

`round(n^(1-∑{e}[n+1, #]))`
-/

namespace A010051.P13246369242999018090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) ^ (1 - ((∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p : ℕ) : ℤ) : ℤ))

end

end A010051.P13246369242999018090

namespace A010051

/-- `round(n^(1-∑{e}[n+1, #]))` -/
def P13246369242999018090.Spec : Prop :=
  ∀ n, P13246369242999018090.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P10755517785253830527

`floor(∑{p}[n+1, ϕ^(#-n)])`
-/

namespace A010051.P10755517785253830527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ p ∈ Nat.primeFactors (f1 n), Real.goldenRatio ^ ((p : ℤ) - (n : ℤ) : ℤ)⌋

end

end A010051.P10755517785253830527

namespace A010051

/-- `floor(∑{p}[n+1, ϕ^(#-n)])` -/
def P10755517785253830527.Spec : Prop :=
  ∀ n, P10755517785253830527.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P939071939416817371

`floor(n/∏{e}[n+1, n*#])`
-/

namespace A010051.P939071939416817371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), n * Nat.factorization (f1 n) p : ℕ) : ℚ)⌋

end

end A010051.P939071939416817371

namespace A010051

/-- `floor(n/∏{e}[n+1, n*#])` -/
def P939071939416817371.Spec : Prop :=
  ∀ n, P939071939416817371.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P8102989354575644463

`C(n, ∏{e}[n+1, n^#])²`
-/

namespace A010051.P8102989354575644463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (∏ p ∈ Nat.primeFactors (f1 n), n ^ Nat.factorization (f1 n) p) ^ 2

end

end A010051.P8102989354575644463

namespace A010051

/-- `C(n, ∏{e}[n+1, n^#])²` -/
def P8102989354575644463.Spec : Prop :=
  ∀ n, (P8102989354575644463.a n : ℤ) = A010051 (n + 1)

end A010051

/-! ## A010051.P2415734230034996662

`floor(n/n^∑{e}[n+1, #])`
-/

namespace A010051.P2415734230034996662
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (n ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ)⌋

end

end A010051.P2415734230034996662

namespace A010051

/-- `floor(n/n^∑{e}[n+1, #])` -/
def P2415734230034996662.Spec : Prop :=
  ∀ n, P2415734230034996662.a n = A010051 (n + 1)

end A010051

/-! ## A010051.P16690063933065454312

`round(n/n^∑{e}[n+1, #])`
-/

namespace A010051.P16690063933065454312
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) / (n ^ (∑ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p) : ℚ))

end

end A010051.P16690063933065454312

namespace A010051

/-- `round(n/n^∑{e}[n+1, #])` -/
def P16690063933065454312.Spec : Prop :=
  ∀ n, P16690063933065454312.a n = A010051 (n + 1)

end A010051

/-!
# A010052: Characteristic function of squares: a(n) = 1 if n is a square, otherwise 0.

The programs for A010052, the canonical program `A010052.P917763524850441347` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010052 has offset 0).

The definition of A010052 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A010052.anchor (n : ℕ) : A010052 n = if IsSquare n then 1 else 0` in `Proof.A010.A010052`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010052.P917763524850441347

`char[n²]`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010052

/-- `char[n²]` -/
def P917763524850441347.Spec : Prop :=
  ∀ n, (P917763524850441347.a n : ℤ) = A010052 n

theorem P917763524850441347.correct : P917763524850441347.Spec := by
  intro n
  simp only [A010052]

end A010052

/-!
# A010053: a(n) = 4^n*(2*n+1)!*(n!)^2/(n+1).

The programs for A010053, the canonical program `A010053.P9170328253155346133` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010053 has offset 0).

The definition of A010053 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010053.P9170328253155346133

`4^n*(2*n+1)!*n!²/(n+1)`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010053

/-- `4^n*(2*n+1)!*n!²/(n+1)` -/
def P9170328253155346133.Spec : Prop :=
  ∀ n, P9170328253155346133.a n = (A010053 n : ℚ)

end A010053

/-! ## A010053.P5081579045535490380

`A000165(n)*A000165(n)*A110468(n)`
-/

namespace A010053.P5081579045535490380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000165 n * A000165 n * A110468 n

end

end A010053.P5081579045535490380

namespace A010053

/-- `A000165(n)*A000165(n)*A110468(n)` -/
def P5081579045535490380.Spec : Prop :=
  ∀ n, P5081579045535490380.a n = A010053 n

end A010053

/-!
# A010054: a(n) = 1 if n is a triangular number, otherwise 0.

The programs for A010054, the canonical program `A010054.P18347828677204923252` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010054 has offset 0).

The definition of A010054 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010054.P14801828653426752646

`round(sqrt(2*n+1))-round(sqrt(2*n))`
-/

namespace A010054.P14801828653426752646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))

end

end A010054.P14801828653426752646

namespace A010054

/-- `round(sqrt(2*n+1))-round(sqrt(2*n))` -/
def P14801828653426752646.Spec : Prop :=
  ∀ n, P14801828653426752646.a n = A010054 n

end A010054

/-! ## A010054.P8523800989840707599

`floor((1-cos(π*sqrt(8*n+1)))/2)`
-/

namespace A010054.P8523800989840707599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 - Real.cos (Real.pi * Real.sqrt (8 * n + 1 : ℝ))) / 2⌋

end

end A010054.P8523800989840707599

namespace A010054

/-- `floor((1-cos(π*sqrt(8*n+1)))/2)` -/
def P8523800989840707599.Spec : Prop :=
  ∀ n, P8523800989840707599.a n = A010054 n

end A010054

/-! ## A010054.P8293385740731248110

`(-1)^n*A106459(n)`
-/

namespace A010054.P8293385740731248110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A106459 n

end

end A010054.P8293385740731248110

namespace A010054

/-- `(-1)^n*A106459(n)` -/
def P8293385740731248110.Spec : Prop :=
  ∀ n, P8293385740731248110.a n = A010054 n

end A010054

/-! ## A010054.P18347828677204923252

`A005369(2*n)`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010054

/-- `A005369(2*n)` -/
def P18347828677204923252.Spec : Prop :=
  ∀ n, P18347828677204923252.a n = A010054 n

theorem P18347828677204923252.correct : P18347828677204923252.Spec := by
  intro n
  simp only [A010054]

end A010054

/-! ## A010054.P1788951764046504699

`A010052(1+8*n)`
-/

namespace A010054.P1788951764046504699
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (1 + 8 * n)

end

end A010054.P1788951764046504699

namespace A010054

/-- `A010052(1+8*n)` -/
def P1788951764046504699.Spec : Prop :=
  ∀ n, P1788951764046504699.a n = A010054 n

end A010054

/-! ## A010054.P16514970378408102048

`T(n-1,k)` with `a(0)=1`
-/

namespace A010054.P16514970378408102048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp a n

end

end A010054.P16514970378408102048

namespace A010054

/-- `T(n-1,k)` -/
def P16514970378408102048.Spec : Prop :=
  ∀ n, (P16514970378408102048.a n : ℤ) = A010054 n

end A010054

/-! ## A010054.P7135971088390687741

`T(n-2,k)` with `a(0)=1, a(1)=1`
-/

namespace A010054.P7135971088390687741
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp2 a n

end

end A010054.P7135971088390687741

namespace A010054

/-- `T(n-2,k)` -/
def P7135971088390687741.Spec : Prop :=
  ∀ n, (P7135971088390687741.a n : ℤ) = A010054 n

end A010054

/-! ## A010054.P16557340635384509770

`T(T(n-1,k+1), col(n))` with `a(0)=1`
-/

namespace A010054.P16557340635384509770
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (SequenceMachineLib.triCol n : ℤ)

end

end A010054.P16557340635384509770

namespace A010054

/-- `T(T(n-1,k+1), col(n))` -/
def P16557340635384509770.Spec : Prop :=
  ∀ n, (P16557340635384509770.a n : ℤ) = A010054 n

end A010054

/-! ## A010054.P17165829510977034640

`and(1, char[C(n, 2)])`
-/

namespace A010054.P17165829510977034640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A010054.P17165829510977034640

namespace A010054

/-- `and(1, char[C(n, 2)])` -/
def P17165829510977034640.Spec : Prop :=
  ∀ n, (P17165829510977034640.a n : ℤ) = A010054 n

end A010054

/-! ## A010054.P5180413561029425857

`ceil(sin(char[C(n, 2)]))`
-/

namespace A010054.P5180413561029425857
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A010054.P5180413561029425857

namespace A010054

/-- `ceil(sin(char[C(n, 2)]))` -/
def P5180413561029425857.Spec : Prop :=
  ∀ n, P5180413561029425857.a n = A010054 n

end A010054

/-! ## A010054.P15255188772132206323

`floor(tan(char[C(n, 2)]))`
-/

namespace A010054.P15255188772132206323
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A010054.P15255188772132206323

namespace A010054

/-- `floor(tan(char[C(n, 2)]))` -/
def P15255188772132206323.Spec : Prop :=
  ∀ n, P15255188772132206323.a n = A010054 n

end A010054

/-! ## A010054.P17850415358969783045

`round(sin(char[C(n, 2)]))`
-/

namespace A010054.P17850415358969783045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A010054.P17850415358969783045

namespace A010054

/-- `round(sin(char[C(n, 2)]))` -/
def P17850415358969783045.Spec : Prop :=
  ∀ n, P17850415358969783045.a n = A010054 n

end A010054

/-! ## A010054.P275968281525563180

`floor(asin(char[C(n, 2)]))`
-/

namespace A010054.P275968281525563180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arcsin ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A010054.P275968281525563180

namespace A010054

/-- `floor(asin(char[C(n, 2)]))` -/
def P275968281525563180.Spec : Prop :=
  ∀ n, P275968281525563180.a n = A010054 n

end A010054

/-! ## A010054.P5738332365229110581

`Δ[fp[∑[n]+1]]`
-/

namespace A010054.P5738332365229110581
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A010054.P5738332365229110581

namespace A010054

/-- `Δ[fp[∑[n]+1]]` -/
def P5738332365229110581.Spec : Prop :=
  ∀ n, P5738332365229110581.a n = A010054 n

end A010054

/-! ## A010054.P15077444992901243916

`ceil(atan(char[C(n, 2)]))`
-/

namespace A010054.P15077444992901243916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A010054.P15077444992901243916

namespace A010054

/-- `ceil(atan(char[C(n, 2)]))` -/
def P15077444992901243916.Spec : Prop :=
  ∀ n, P15077444992901243916.a n = A010054 n

end A010054

/-! ## A010054.P10294265064516878550

`round(atan(char[C(n, 2)]))`
-/

namespace A010054.P10294265064516878550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.arctan ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A010054.P10294265064516878550

namespace A010054

/-- `round(atan(char[C(n, 2)]))` -/
def P10294265064516878550.Spec : Prop :=
  ∀ n, P10294265064516878550.a n = A010054 n

end A010054

/-! ## A010054.P8452943630399870677

`floor(sinh(char[C(n, 2)]))`
-/

namespace A010054.P8452943630399870677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sinh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌋

end

end A010054.P8452943630399870677

namespace A010054

/-- `floor(sinh(char[C(n, 2)]))` -/
def P8452943630399870677.Spec : Prop :=
  ∀ n, P8452943630399870677.a n = A010054 n

end A010054

/-! ## A010054.P18233086452966347336

`round(sinh(char[C(n, 2)]))`
-/

namespace A010054.P18233086452966347336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sinh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A010054.P18233086452966347336

namespace A010054

/-- `round(sinh(char[C(n, 2)]))` -/
def P18233086452966347336.Spec : Prop :=
  ∀ n, P18233086452966347336.a n = A010054 n

end A010054

/-! ## A010054.P12019324743893135737

`ceil(tanh(char[C(n, 2)]))`
-/

namespace A010054.P12019324743893135737
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ)⌉

end

end A010054.P12019324743893135737

namespace A010054

/-- `ceil(tanh(char[C(n, 2)]))` -/
def P12019324743893135737.Spec : Prop :=
  ∀ n, P12019324743893135737.a n = A010054 n

end A010054

/-! ## A010054.P10431919103020295067

`round(tanh(char[C(n, 2)]))`
-/

namespace A010054.P10431919103020295067
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.tanh ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℝ))

end

end A010054.P10431919103020295067

namespace A010054

/-- `round(tanh(char[C(n, 2)]))` -/
def P10431919103020295067.Spec : Prop :=
  ∀ n, P10431919103020295067.a n = A010054 n

end A010054

/-!
# A010055: 1 if n is a prime power p^k (k >= 0), otherwise 0.

The programs for A010055, the canonical program `A010055.P13257247064813316035` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010055 has offset 1).

The definition of A010055 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010055.P5630930897367647872

`round(∏{p}[n+1, acot(atan(#))])`
-/

namespace A010055.P5630930897367647872
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∏ p ∈ Nat.primeFactors (f1 n), SequenceMachineLib.acot (Real.arctan (p : ℝ)))

end

end A010055.P5630930897367647872

namespace A010055

/-- `round(∏{p}[n+1, acot(atan(#))])` -/
def P5630930897367647872.Spec : Prop :=
  ∀ n, P5630930897367647872.a n = A010055 (n + 1)

end A010055

/-! ## A010055.P13257247064813316035

`∑{p}[n+1, gcd(n, #)]!%2`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010055

/-- `∑{p}[n+1, gcd(n, #)]!%2` -/
def P13257247064813316035.Spec : Prop :=
  ∀ n, (P13257247064813316035.a n : ℤ) = A010055 (n + 1)

theorem P13257247064813316035.correct : P13257247064813316035.Spec := by
  intro n
  simp only [A010055, Nat.add_sub_cancel]

end A010055

/-! ## A010055.P1068703404171539192

`round((n+1)/∏{p}[n+1, #+n])`
-/

namespace A010055.P1068703404171539192
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), (p + n) : ℕ) : ℚ))

end

end A010055.P1068703404171539192

namespace A010055

/-- `round((n+1)/∏{p}[n+1, #+n])` -/
def P1068703404171539192.Spec : Prop :=
  ∀ n, P1068703404171539192.a n = A010055 (n + 1)

end A010055

/-! ## A010055.P11562603920191548227

`floor((2*n+1)/∏{p}[n+1, #+n])`
-/

namespace A010055.P11562603920191548227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 * n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), (p + n) : ℕ) : ℚ)⌋

end

end A010055.P11562603920191548227

namespace A010055

/-- `floor((2*n+1)/∏{p}[n+1, #+n])` -/
def P11562603920191548227.Spec : Prop :=
  ∀ n, P11562603920191548227.a n = A010055 (n + 1)

end A010055

/-! ## A010055.P330471943662447986

`floor((n+1)/∏{e}[n+1, n+2-#])`
-/

namespace A010055.P330471943662447986
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), ((n + 2 : ℤ) - (Nat.factorization (f1 n) p : ℤ)) : ℤ) : ℚ)⌋

end

end A010055.P330471943662447986

namespace A010055

/-- `floor((n+1)/∏{e}[n+1, n+2-#])` -/
def P330471943662447986.Spec : Prop :=
  ∀ n, P330471943662447986.a n = A010055 (n + 1)

end A010055

/-! ## A010055.P10308922466201391318

`char[A181062(n+1)]`
-/

namespace A010055.P10308922466201391318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181062 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010055.P10308922466201391318

namespace A010055

/-- `char[A181062(n+1)]` -/
def P10308922466201391318.Spec : Prop :=
  ∀ n, (P10308922466201391318.a n : ℤ) = A010055 (n + 1)

end A010055

/-! ## A010055.P15339572202403739285

`1-A143731(n+1)`
-/

namespace A010055.P15339572202403739285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A143731 (n + 1)

end

end A010055.P15339572202403739285

namespace A010055

/-- `1-A143731(n+1)` -/
def P15339572202403739285.Spec : Prop :=
  ∀ n, P15339572202403739285.a n = A010055 (n + 1)

end A010055

/-! ## A010055.P4292780252650018947

`A354924(2*(n+1))`
-/

namespace A010055.P4292780252650018947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354924 (2 * (n + 1))

end

end A010055.P4292780252650018947

namespace A010055

/-- `A354924(2*(n+1))` -/
def P4292780252650018947.Spec : Prop :=
  ∀ n, P4292780252650018947.a n = A010055 (n + 1)

end A010055

/-!
# A010056: Characteristic function of Fibonacci numbers: a(n) = 1 if n is a Fibonacci number, otherwise 0.

The programs for A010056, the canonical program `A010056.P4215187913350317449` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010056 has offset 0).

The definition of A010056 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010056.P5013289900900989926

`char[T(n-1,k)+T(n-2,k)]` with `a(0)=1`
-/

namespace A010056.P5013289900900989926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n + SequenceMachineLib.triUp2 f1 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010056.P5013289900900989926

namespace A010056

/-- `char[T(n-1,k)+T(n-2,k)]` -/
def P5013289900900989926.Spec : Prop :=
  ∀ n, (P5013289900900989926.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P15518499554490705046

`char[ogf(x/(1-x-x^2))]`
-/

namespace A010056.P15518499554490705046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -1, -1] n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P15518499554490705046

namespace A010056

/-- `char[ogf(x/(1-x-x^2))]` -/
def P15518499554490705046.Spec : Prop :=
  ∀ n, (P15518499554490705046.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P4215187913350317449

`char[round(ϕ*a(n-1))]` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010056

/-- `char[round(ϕ*a(n-1))]` -/
def P4215187913350317449.Spec : Prop :=
  ∀ n, (P4215187913350317449.a n : ℤ) = A010056 n

theorem P4215187913350317449.correct : P4215187913350317449.Spec := by
  intro n
  simp only [A010056]

end A010056

/-! ## A010056.P9103882266530276371

`char[a(n-1)+a(n-2)]` with `a(0)=0, a(1)=1`
-/

namespace A010056.P9103882266530276371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010056.P9103882266530276371

namespace A010056

/-- `char[a(n-1)+a(n-2)]` -/
def P9103882266530276371.Spec : Prop :=
  ∀ n, (P9103882266530276371.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P17259781233767101918

`char[Δ[floor(ϕ²*a(n-2))]]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=4`
-/

namespace A010056.P17259781233767101918
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2, 4] fun n f2 =>
  ⌊Real.goldenRatio ^ 2 * (f2 (n - 2) : ℝ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P17259781233767101918

namespace A010056

/-- `char[Δ[floor(ϕ²*a(n-2))]]` -/
def P17259781233767101918.Spec : Prop :=
  ∀ n, (P17259781233767101918.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P18073635628511959652

`char[a(n-1)-floor(-a(n-2))]` with `a(0)=0, a(1)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A010056.P18073635628511959652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P18073635628511959652

namespace A010056

/-- `char[a(n-1)-floor(-a(n-2))]` -/
def P18073635628511959652.Spec : Prop :=
  ∀ n, (P18073635628511959652.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P13295416409296551402

`char[a(n-1)-ceil(-a(n-2))]` with `a(0)=0, a(1)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A010056.P13295416409296551402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P13295416409296551402

namespace A010056

/-- `char[a(n-1)-ceil(-a(n-2))]` -/
def P13295416409296551402.Spec : Prop :=
  ∀ n, (P13295416409296551402.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P8199187655582467325

`char[a(n-1)-round(-a(n-2))]` with `a(0)=0, a(1)=1`

`round` is left out, it is the identity on integers.
-/

namespace A010056.P8199187655582467325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n f1 =>
  f1 (n - 1) - (-f1 (n - 2))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P8199187655582467325

namespace A010056

/-- `char[a(n-1)-round(-a(n-2))]` -/
def P8199187655582467325.Spec : Prop :=
  ∀ n, (P8199187655582467325.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P3345428888367679240

`char[Δ[a(n-4)-a(n-2)]]` with `a(0)=1, a(1)=1, a(2)=0, a(3)=1`
-/

namespace A010056.P3345428888367679240
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 0, 1] fun n f2 =>
  f2 (n - 4) - f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P3345428888367679240

namespace A010056

/-- `char[Δ[a(n-4)-a(n-2)]]` -/
def P3345428888367679240.Spec : Prop :=
  ∀ n, (P3345428888367679240.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P17147647039743105483

`char[A000045(n)]`
-/

namespace A010056.P17147647039743105483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P17147647039743105483

namespace A010056

/-- `char[A000045(n)]` -/
def P17147647039743105483.Spec : Prop :=
  ∀ n, (P17147647039743105483.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P5326041742120819502

`char[A020345(n)]`
-/

namespace A010056.P5326041742120819502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020345 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P5326041742120819502

namespace A010056

/-- `char[A020345(n)]` -/
def P5326041742120819502.Spec : Prop :=
  ∀ n, (P5326041742120819502.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P3276217070744819527

`char[A053602(n)]`
-/

namespace A010056.P3276217070744819527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P3276217070744819527

namespace A010056

/-- `char[A053602(n)]` -/
def P3276217070744819527.Spec : Prop :=
  ∀ n, (P3276217070744819527.a n : ℤ) = A010056 n

end A010056

/-! ## A010056.P10732753222347379684

`char[A079977(n)]`
-/

namespace A010056.P10732753222347379684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010056.P10732753222347379684

namespace A010056

/-- `char[A079977(n)]` -/
def P10732753222347379684.Spec : Prop :=
  ∀ n, (P10732753222347379684.a n : ℤ) = A010056 n

end A010056

/-!
# A010057: a(n) = 1 if n is a cube, else 0.

The programs for A010057, the canonical program `A010057.P3441922768549040012` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010057 has offset 0).

The definition of A010057 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010057.P3441922768549040012

`1+floor(n^(1/3))-ceil(n^(1/3))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010057

/-- `1+floor(n^(1/3))-ceil(n^(1/3))` -/
def P3441922768549040012.Spec : Prop :=
  ∀ n, P3441922768549040012.a n = A010057 n

theorem P3441922768549040012.correct : P3441922768549040012.Spec := by
  intro n
  simp only [A010057]

end A010057

/-! ## A010057.P1427493442540786824

`char[col(n)^3]`
-/

namespace A010057.P1427493442540786824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n ^ 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010057.P1427493442540786824

namespace A010057

/-- `char[col(n)^3]` -/
def P1427493442540786824.Spec : Prop :=
  ∀ n, (P1427493442540786824.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P175397080366191945

`char[row(n)^3]`
-/

namespace A010057.P175397080366191945
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n ^ 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010057.P175397080366191945

namespace A010057

/-- `char[row(n)^3]` -/
def P175397080366191945.Spec : Prop :=
  ∀ n, (P175397080366191945.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P16865482775388461309

`and(1, char[n^3])`
-/

namespace A010057.P16865482775388461309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A010057.P16865482775388461309

namespace A010057

/-- `and(1, char[n^3])` -/
def P16865482775388461309.Spec : Prop :=
  ∀ n, (P16865482775388461309.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P592672175514160440

`char[xor(1, n)^3]`
-/

namespace A010057.P592672175514160440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n ^ 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010057.P592672175514160440

namespace A010057

/-- `char[xor(1, n)^3]` -/
def P592672175514160440.Spec : Prop :=
  ∀ n, (P592672175514160440.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P18299759522512893186

`char[Δ[C(n, 2)²]]`
-/

namespace A010057.P18299759522512893186
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n 2 ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010057.P18299759522512893186

namespace A010057

/-- `char[Δ[C(n, 2)²]]` -/
def P18299759522512893186.Spec : Prop :=
  ∀ n, (P18299759522512893186.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P12172745481423210712

`char[∑{digits}[n, #]^3]`
-/

namespace A010057.P12172745481423210712
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum ^ 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010057.P12172745481423210712

namespace A010057

/-- `char[∑{digits}[n, #]^3]` -/
def P12172745481423210712.Spec : Prop :=
  ∀ n, (P12172745481423210712.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P642024336293239102

`Δ[fp[n^3+1]]`
-/

namespace A010057.P642024336293239102
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3 + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A010057.P642024336293239102

namespace A010057

/-- `Δ[fp[n^3+1]]` -/
def P642024336293239102.Spec : Prop :=
  ∀ n, P642024336293239102.a n = A010057 n

end A010057

/-! ## A010057.P12369162745699587680

`char[col(n)²*col(n)]`
-/

namespace A010057.P12369162745699587680
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n ^ 2 * SequenceMachineLib.triCol n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010057.P12369162745699587680

namespace A010057

/-- `char[col(n)²*col(n)]` -/
def P12369162745699587680.Spec : Prop :=
  ∀ n, (P12369162745699587680.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P4909726327344014724

`char[row(n)²*row(n)]`
-/

namespace A010057.P4909726327344014724
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n ^ 2 * SequenceMachineLib.triRow n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010057.P4909726327344014724

namespace A010057

/-- `char[row(n)²*row(n)]` -/
def P4909726327344014724.Spec : Prop :=
  ∀ n, (P4909726327344014724.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P4701545251216502230

`∏{e}[n, 1-#²%3]`
-/

namespace A010057.P4701545251216502230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), (1 - ((Nat.factorization (f1 n) p ^ 2 % 3 : ℕ) : ℤ))

end

end A010057.P4701545251216502230

namespace A010057

/-- `∏{e}[n, 1-#²%3]` -/
def P4701545251216502230.Spec : Prop :=
  ∀ n, P4701545251216502230.a n = A010057 n

end A010057

/-! ## A010057.P5825118351427690031

`or(char[1], char[n*n²])`
-/

namespace A010057.P5825118351427690031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (if ∃ j, f1 j = n then 1 else 0) (if ∃ j, f2 j = n then 1 else 0)

end

end A010057.P5825118351427690031

namespace A010057

/-- `or(char[1], char[n*n²])` -/
def P5825118351427690031.Spec : Prop :=
  ∀ n, (P5825118351427690031.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P7457274286886002277

`4%(char[n*n²]+2)`
-/

namespace A010057.P7457274286886002277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 % ((if ∃ j, f1 j = n then 1 else 0) + 2)

end

end A010057.P7457274286886002277

namespace A010057

/-- `4%(char[n*n²]+2)` -/
def P7457274286886002277.Spec : Prop :=
  ∀ n, (P7457274286886002277.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P15696551057043151029

`C(fp[(n+1)^3]^3, n)`
-/

namespace A010057.P15696551057043151029
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 3) n

end

end A010057.P15696551057043151029

namespace A010057

/-- `C(fp[(n+1)^3]^3, n)` -/
def P15696551057043151029.Spec : Prop :=
  ∀ n, (P15696551057043151029.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P13481250500430456002

`C(n, A018797(n))`
-/

namespace A010057.P13481250500430456002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A018797 n).toNat

end

end A010057.P13481250500430456002

namespace A010057

/-- `C(n, A018797(n))` -/
def P13481250500430456002.Spec : Prop :=
  ∀ n, (P13481250500430456002.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P10012655629207796861

`C(A048762(n), n)`
-/

namespace A010057.P10012655629207796861
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A048762 n).toNat n

end

end A010057.P10012655629207796861

namespace A010057

/-- `C(A048762(n), n)` -/
def P10012655629207796861.Spec : Prop :=
  ∀ n, (P10012655629207796861.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P9800006396262980012

`C(n, A048763(n))`
-/

namespace A010057.P9800006396262980012
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A048763 n).toNat

end

end A010057.P9800006396262980012

namespace A010057

/-- `C(n, A048763(n))` -/
def P9800006396262980012.Spec : Prop :=
  ∀ n, (P9800006396262980012.a n : ℤ) = A010057 n

end A010057

/-! ## A010057.P17741468974064319659

`∏{e}[n, A057078(#²)]`
-/

namespace A010057.P17741468974064319659
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), A057078 (Nat.factorization (f1 n) p ^ 2)

end

end A010057.P17741468974064319659

namespace A010057

/-- `∏{e}[n, A057078(#²)]` -/
def P17741468974064319659.Spec : Prop :=
  ∀ n, P17741468974064319659.a n = A010057 n

end A010057

/-! ## A010057.P2283448593300312917

`char[n*n²]/(char[A319307(n)+1]+1)`
-/

namespace A010057.P2283448593300312917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319307 n + 1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) / (((if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1 : ℕ) : ℚ)

end

end A010057.P2283448593300312917

namespace A010057

/-- `char[n*n²]/(char[A319307(n)+1]+1)` -/
def P2283448593300312917.Spec : Prop :=
  ∀ n, P2283448593300312917.a n = (A010057 n : ℚ)

end A010057

/-! ## A010057.P609232656784296333

`A000007(A055400(n))`
-/

namespace A010057.P609232656784296333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A055400 n).toNat

end

end A010057.P609232656784296333

namespace A010057

/-- `A000007(A055400(n))` -/
def P609232656784296333.Spec : Prop :=
  ∀ n, P609232656784296333.a n = A010057 n

end A010057

/-!
# A010058: 1 if n is a Catalan number else 0.

The programs for A010058, the canonical program `A010058.P9795488456409401604` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010058 has offset 0).

The definition of A010058 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010058.P15602131371082556536

`char[floor(C(n+n, n)/(n+1))]`
-/

namespace A010058.P15602131371082556536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.choose (n + n) n : ℚ) / (n + 1 : ℚ)⌋

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P15602131371082556536

namespace A010058

/-- `char[floor(C(n+n, n)/(n+1))]` -/
def P15602131371082556536.Spec : Prop :=
  ∀ n, (P15602131371082556536.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P9795488456409401604

`char[A000108(n)]`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010058

/-- `char[A000108(n)]` -/
def P9795488456409401604.Spec : Prop :=
  ∀ n, (P9795488456409401604.a n : ℤ) = A010058 n

theorem P9795488456409401604.correct : P9795488456409401604.Spec := by
  intro n
  simp only [A010058]

end A010058

/-! ## A010058.P1934855659685772482

`char[A099363(n)]`
-/

namespace A010058.P1934855659685772482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099363 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P1934855659685772482

namespace A010058

/-- `char[A099363(n)]` -/
def P1934855659685772482.Spec : Prop :=
  ∀ n, (P1934855659685772482.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P3078230703391313303

`char[A099364(n)]`
-/

namespace A010058.P3078230703391313303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099364 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P3078230703391313303

namespace A010058

/-- `char[A099364(n)]` -/
def P3078230703391313303.Spec : Prop :=
  ∀ n, (P3078230703391313303.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P8433311427411186183

`char[A120588(n)]`
-/

namespace A010058.P8433311427411186183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120588 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P8433311427411186183

namespace A010058

/-- `char[A120588(n)]` -/
def P8433311427411186183.Spec : Prop :=
  ∀ n, (P8433311427411186183.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P8810815689233848498

`char[A208355(n)]`
-/

namespace A010058.P8810815689233848498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208355 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P8810815689233848498

namespace A010058

/-- `char[A208355(n)]` -/
def P8810815689233848498.Spec : Prop :=
  ∀ n, (P8810815689233848498.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P8646644538389852814

`char[A211216(n)]`
-/

namespace A010058.P8646644538389852814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211216 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P8646644538389852814

namespace A010058

/-- `char[A211216(n)]` -/
def P8646644538389852814.Spec : Prop :=
  ∀ n, (P8646644538389852814.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P9110950661616973875

`char[-A106270(n)]`
-/

namespace A010058.P9110950661616973875
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A106270 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P9110950661616973875

namespace A010058

/-- `char[-A106270(n)]` -/
def P9110950661616973875.Spec : Prop :=
  ∀ n, (P9110950661616973875.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P18176516021424147091

`char[A008313(n²)]`
-/

namespace A010058.P18176516021424147091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008313 (n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P18176516021424147091

namespace A010058

/-- `char[A008313(n²)]` -/
def P18176516021424147091.Spec : Prop :=
  ∀ n, (P18176516021424147091.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P17694337914796688976

`char[A091894(n²)]`
-/

namespace A010058.P17694337914796688976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091894 (n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P17694337914796688976

namespace A010058

/-- `char[A091894(n²)]` -/
def P17694337914796688976.Spec : Prop :=
  ∀ n, (P17694337914796688976.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P12268434524192970409

`char[A296666(n²)]`
-/

namespace A010058.P12268434524192970409
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A296666 (n ^ 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P12268434524192970409

namespace A010058

/-- `char[A296666(n²)]` -/
def P12268434524192970409.Spec : Prop :=
  ∀ n, (P12268434524192970409.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P17288692445379526164

`char[A028364(∑[n])]`
-/

namespace A010058.P17288692445379526164
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028364 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P17288692445379526164

namespace A010058

/-- `char[A028364(∑[n])]` -/
def P17288692445379526164.Spec : Prop :=
  ∀ n, (P17288692445379526164.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P12497200590307917735

`char[A039599(∑[n])]`
-/

namespace A010058.P12497200590307917735
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039599 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P12497200590307917735

namespace A010058

/-- `char[A039599(∑[n])]` -/
def P12497200590307917735.Spec : Prop :=
  ∀ n, (P12497200590307917735.a n : ℤ) = A010058 n

end A010058

/-! ## A010058.P14604535498191183435

`char[A078391(∑[n])]`
-/

namespace A010058.P14604535498191183435
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078391 (∑ j ∈ Finset.range (n + 1), f2 j)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A010058.P14604535498191183435

namespace A010058

/-- `char[A078391(∑[n])]` -/
def P14604535498191183435.Spec : Prop :=
  ∀ n, (P14604535498191183435.a n : ℤ) = A010058 n

end A010058

/-!
# A010059: Another version of the Thue-Morse sequence: let A_k denote the first 2^k terms; then A_0 = 1 and for k >= 0, A_{k+1} = A_k B_k, where B_k is obtained from A_k by interchanging 0's and 1's.

The programs for A010059, the canonical program `A010059.P6338678923093357896` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010059 has offset 0).

The definition of A010059 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010059.P6338678923093357896

`1-A010060(n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010059

/-- `1-A010060(n)` -/
def P6338678923093357896.Spec : Prop :=
  ∀ n, P6338678923093357896.a n = A010059 n

theorem P6338678923093357896.correct : P6338678923093357896.Spec := by
  intro n
  simp only [A010059]

end A010059

/-! ## A010059.P12169402453102992244

`A143579(n)%2`
-/

namespace A010059.P12169402453102992244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143579 n) 2

end

end A010059.P12169402453102992244

namespace A010059

/-- `A143579(n)%2` -/
def P12169402453102992244.Spec : Prop :=
  ∀ n, P12169402453102992244.a n = A010059 n

end A010059

/-! ## A010059.P1550237649700356194

`(A106400(n)+1)/2`
-/

namespace A010059.P1550237649700356194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A106400 n + 1 : ℚ) / 2

end

end A010059.P1550237649700356194

namespace A010059

/-- `(A106400(n)+1)/2` -/
def P1550237649700356194.Spec : Prop :=
  ∀ n, P1550237649700356194.a n = (A010059 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1550237649700356194.correct : P1550237649700356194.Spec := by
  intro n
  simp only [A010059, Nat.add_sub_cancel, A010059.P1550237649700356194.a, A010059.P6338678923093357896.a, A010060, A010060.P3080921269106500717.a, A106400, A106400.P11201390576172776043.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010059

/-! ## A010059.P17263537930812794178

`(1+(-1)^A000120(n))/2`
-/

namespace A010059.P17263537930812794178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + (-1 : ℚ) ^ (A000120 n : ℤ)) / 2

end

end A010059.P17263537930812794178

namespace A010059

/-- `(1+(-1)^A000120(n))/2` -/
def P17263537930812794178.Spec : Prop :=
  ∀ n, P17263537930812794178.a n = (A010059 n : ℚ)

end A010059

/-! ## A010059.P15296582650866903846

`A059448(A054429(n+1)+1)`
-/

namespace A010059.P15296582650866903846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059448 (A054429 (n + 1) + 1).toNat

end

end A010059.P15296582650866903846

namespace A010059

/-- `A059448(A054429(n+1)+1)` -/
def P15296582650866903846.Spec : Prop :=
  ∀ n, P15296582650866903846.a n = A010059 n

end A010059

/-! ## A010059.P3751200777034507472

`(1+A008836(A005940(1+n)))/2`
-/

namespace A010059.P3751200777034507472
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + A008836 (A005940 (1 + n)).toNat : ℚ) / 2

end

end A010059.P3751200777034507472

namespace A010059

/-- `(1+A008836(A005940(1+n)))/2` -/
def P3751200777034507472.Spec : Prop :=
  ∀ n, P3751200777034507472.a n = (A010059 n : ℚ)

end A010059

/-! ## A010059.P9345851811342853227

`char[xor(n, 2*n)]`
-/

namespace A010059.P9345851811342853227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010059.P9345851811342853227

namespace A010059

/-- `char[xor(n, 2*n)]` -/
def P9345851811342853227.Spec : Prop :=
  ∀ n, (P9345851811342853227.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P16797835584553253200

`comp[xor(n, 2*n)]%2`
-/

namespace A010059.P16797835584553253200
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2

end

end A010059.P16797835584553253200

namespace A010059

/-- `comp[xor(n, 2*n)]%2` -/
def P16797835584553253200.Spec : Prop :=
  ∀ n, (P16797835584553253200.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P3490121385914216173

`and(1, comp[xor(n, 2*n)])`
-/

namespace A010059.P3490121385914216173
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A010059.P3490121385914216173

namespace A010059

/-- `and(1, comp[xor(n, 2*n)])` -/
def P3490121385914216173.Spec : Prop :=
  ∀ n, (P3490121385914216173.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P8187950994671726975

`1-a(and(n, n-1))` with `a(0)=1`
-/

namespace A010059.P8187950994671726975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 - a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

end

end A010059.P8187950994671726975

namespace A010059

/-- `1-a(and(n, n-1))` -/
def P8187950994671726975.Spec : Prop :=
  ∀ n, P8187950994671726975.a n = A010059 n

end A010059

/-! ## A010059.P129925612784478807

`∑[∏{e}[xor(n, -n), #]]%2`
-/

namespace A010059.P129925612784478807
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 2

end

end A010059.P129925612784478807

namespace A010059

/-- `∑[∏{e}[xor(n, -n), #]]%2` -/
def P129925612784478807.Spec : Prop :=
  ∀ n, (P129925612784478807.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P8754231552761963814

`and(1, ∑[∏{e}[xor(n, -n), #]])`
-/

namespace A010059.P8754231552761963814
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A010059.P8754231552761963814

namespace A010059

/-- `and(1, ∑[∏{e}[xor(n, -n), #]])` -/
def P8754231552761963814.Spec : Prop :=
  ∀ n, (P8754231552761963814.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P13683850002581218078

`(a(floor(n/2))+n)%2` with `a(0)=1`
-/

namespace A010059.P13683850002581218078
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (a ⌊(n : ℚ) / 2⌋.toNat + n) % 2

end

end A010059.P13683850002581218078

namespace A010059

/-- `(a(floor(n/2))+n)%2` -/
def P13683850002581218078.Spec : Prop :=
  ∀ n, (P13683850002581218078.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P7350760468444398661

`(n-a(floor(n/2)))%2` with `a(0)=1`
-/

namespace A010059.P7350760468444398661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod ((n : ℤ) - a ⌊(n : ℚ) / 2⌋.toNat) 2

end

end A010059.P7350760468444398661

namespace A010059

/-- `(n-a(floor(n/2)))%2` -/
def P7350760468444398661.Spec : Prop :=
  ∀ n, P7350760468444398661.a n = A010059 n

end A010059

/-! ## A010059.P5672255644699181087

`1-char[xor(n, n+1+n)]`
-/

namespace A010059.P5672255644699181087
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A010059.P5672255644699181087

namespace A010059

/-- `1-char[xor(n, n+1+n)]` -/
def P5672255644699181087.Spec : Prop :=
  ∀ n, P5672255644699181087.a n = A010059 n

end A010059

/-! ## A010059.P8756360613877995839

`comp[xor(n, 2*n)]-2*n`
-/

namespace A010059.P8756360613877995839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (2 * n : ℤ)

end

end A010059.P8756360613877995839

namespace A010059

/-- `comp[xor(n, 2*n)]-2*n` -/
def P8756360613877995839.Spec : Prop :=
  ∀ n, P8756360613877995839.a n = A010059 n

end A010059

/-! ## A010059.P4500204916496161589

`xor(1, char[xor(n, n+1+n)])`
-/

namespace A010059.P4500204916496161589
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A010059.P4500204916496161589

namespace A010059

/-- `xor(1, char[xor(n, n+1+n)])` -/
def P4500204916496161589.Spec : Prop :=
  ∀ n, (P4500204916496161589.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P6429776256472647428

`xor(2*n, comp[xor(n, 2*n)])`
-/

namespace A010059.P6429776256472647428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (2 * n) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A010059.P6429776256472647428

namespace A010059

/-- `xor(2*n, comp[xor(n, 2*n)])` -/
def P6429776256472647428.Spec : Prop :=
  ∀ n, (P6429776256472647428.a n : ℤ) = A010059 n

end A010059

/-! ## A010059.P16991561639495306505

`∑[1-∑{e}[or(n, -n), #]]%2`
-/

namespace A010059.P16991561639495306505
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) 2

end

end A010059.P16991561639495306505

namespace A010059

/-- `∑[1-∑{e}[or(n, -n), #]]%2` -/
def P16991561639495306505.Spec : Prop :=
  ∀ n, P16991561639495306505.a n = A010059 n

end A010059

/-!
# A010060: Thue-Morse sequence: let A_k denote the first 2^k terms; then A_0 = 0 and for k >= 0, A_{k+1} = A_k B_k, where B_k is obtained from A_k by interchanging 0's and 1's.

The programs for A010060, the canonical program `A010060.P3080921269106500717` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010060 has offset 0).

The definition of A010060 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A010060.anchor (n : ℕ) : A010060 n = (((Nat.digits 2 n).sum % 2 : ℕ) : ℤ)` in `Proof.A010.A010060`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010060.P1603343780905605031

`(n+a(floor(n/2)))%2` with `a(0)=0, a(1)=1, a(2)=1, a(3)=0`
-/

namespace A010060.P1603343780905605031
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 1, 0] fun n a =>
  (n + a ⌊(n : ℚ) / 2⌋.toNat) % 2

end

end A010060.P1603343780905605031

namespace A010060

/-- `(n+a(floor(n/2)))%2` -/
def P1603343780905605031.Spec : Prop :=
  ∀ n, (P1603343780905605031.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P1837886045034778280

`A001285(n)-1`
-/

namespace A010060.P1837886045034778280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n - 1

end

end A010060.P1837886045034778280

namespace A010060

/-- `A001285(n)-1` -/
def P1837886045034778280.Spec : Prop :=
  ∀ n, P1837886045034778280.a n = A010060 n

/-- Found by the tactic `unfold_references`. -/
theorem P1837886045034778280.correct : P1837886045034778280.Spec := by
  intro n
  simp only [A010060, Nat.add_sub_cancel, A010060.P1837886045034778280.a, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A001285, A001285.P11616636227895161122.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010060

/-! ## A010060.P17014653467983254048

`1-A010059(n)`
-/

namespace A010060.P17014653467983254048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A010059 n

end

end A010060.P17014653467983254048

namespace A010060

/-- `1-A010059(n)` -/
def P17014653467983254048.Spec : Prop :=
  ∀ n, P17014653467983254048.a n = A010060 n

/-- Found by the tactic `unfold_references`. -/
theorem P17014653467983254048.correct : P17014653467983254048.Spec := by
  intro n
  simp only [A010060, Nat.add_sub_cancel, A010060.P17014653467983254048.a, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A010059, A010059.P6338678923093357896.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010060

/-! ## A010060.P9706562211538314399

`A000120(n)%2`
-/

namespace A010060.P9706562211538314399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000120 n) 2

end

end A010060.P9706562211538314399

namespace A010060

/-- `A000120(n)%2` -/
def P9706562211538314399.Spec : Prop :=
  ∀ n, P9706562211538314399.a n = A010060 n

end A010060

/-! ## A010060.P3312726502291887049

`A001969(n+1)-2*n`
-/

namespace A010060.P3312726502291887049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 1) - (2 * n : ℤ)

end

end A010060.P3312726502291887049

namespace A010060

/-- `A001969(n+1)-2*n` -/
def P3312726502291887049.Spec : Prop :=
  ∀ n, P3312726502291887049.a n = A010060 n

/-- Found by the tactic `unfold_references`. -/
theorem P3312726502291887049.correct : P3312726502291887049.Spec := by
  intro n
  simp only [A010060, Nat.add_sub_cancel, A010060.P3312726502291887049.a, A010060.P3080921269106500717.a, A000035, A000035.P2023072528413494694.a, A000120, A000120.P2816527436160941581.a, A001969, A001969.P9139304774861292784.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010060

/-! ## A010060.P3080921269106500717

`A000035(A000120(n))`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A010060

/-- `A000035(A000120(n))` -/
def P3080921269106500717.Spec : Prop :=
  ∀ n, P3080921269106500717.a n = A010060 n

theorem P3080921269106500717.correct : P3080921269106500717.Spec := by
  intro n
  simp only [A010060]

end A010060

/-! ## A010060.P3474851809658851365

`A000035(A193231(n))`
-/

namespace A010060.P3474851809658851365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A193231 n).toNat

end

end A010060.P3474851809658851365

namespace A010060

/-- `A000035(A193231(n))` -/
def P3474851809658851365.Spec : Prop :=
  ∀ n, P3474851809658851365.a n = A010060 n

end A010060

/-! ## A010060.P3646386742662196649

`char[comp[xor(n, 2*n)]]`
-/

namespace A010060.P3646386742662196649
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010060.P3646386742662196649

namespace A010060

/-- `char[comp[xor(n, 2*n)]]` -/
def P3646386742662196649.Spec : Prop :=
  ∀ n, (P3646386742662196649.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P16910929638088916000

`char[xor(n, 2*n+1)]`
-/

namespace A010060.P16910929638088916000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010060.P16910929638088916000

namespace A010060

/-- `char[xor(n, 2*n+1)]` -/
def P16910929638088916000.Spec : Prop :=
  ∀ n, (P16910929638088916000.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P3239222264593001330

`1-char[xor(n, 2*n)]`
-/

namespace A010060.P3239222264593001330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A010060.P3239222264593001330

namespace A010060

/-- `1-char[xor(n, 2*n)]` -/
def P3239222264593001330.Spec : Prop :=
  ∀ n, P3239222264593001330.a n = A010060 n

end A010060

/-! ## A010060.P7505822753786428840

`xor(1, char[xor(n, 2*n)])`
-/

namespace A010060.P7505822753786428840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (if ∃ j, f1 j = n then 1 else 0)

end

end A010060.P7505822753786428840

namespace A010060

/-- `xor(1, char[xor(n, 2*n)])` -/
def P7505822753786428840.Spec : Prop :=
  ∀ n, (P7505822753786428840.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P1353889857531653871

`1-a(and(n, n-1))` with `a(0)=0`
-/

namespace A010060.P1353889857531653871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  1 - a (Int.land (n : ℤ) ((n : ℤ) - 1)).toNat

end

end A010060.P1353889857531653871

namespace A010060

/-- `1-a(and(n, n-1))` -/
def P1353889857531653871.Spec : Prop :=
  ∀ n, P1353889857531653871.a n = A010060 n

end A010060

/-! ## A010060.P8807156368106347991

`comp[xor(n, 2*n+1)]%2`
-/

namespace A010060.P8807156368106347991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2

end

end A010060.P8807156368106347991

namespace A010060

/-- `comp[xor(n, 2*n+1)]%2` -/
def P8807156368106347991.Spec : Prop :=
  ∀ n, (P8807156368106347991.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P3176856160927981513

`and(1, comp[xor(n, 2*n+1)])`
-/

namespace A010060.P3176856160927981513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land 1 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A010060.P3176856160927981513

namespace A010060

/-- `and(1, comp[xor(n, 2*n+1)])` -/
def P3176856160927981513.Spec : Prop :=
  ∀ n, (P3176856160927981513.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P17393006718494609571

`C(2*n, comp[xor(n, 2*n)])`
-/

namespace A010060.P17393006718494609571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n) (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A010060.P17393006718494609571

namespace A010060

/-- `C(2*n, comp[xor(n, 2*n)])` -/
def P17393006718494609571.Spec : Prop :=
  ∀ n, (P17393006718494609571.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P12086589181214490722

`∑[a(∑[n]%n)+1]%2` with `a(0)=2`
-/

namespace A010060.P12086589181214490722
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 ((∑ j ∈ Finset.range (n + 1), f2 j) % n) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % 2

end

end A010060.P12086589181214490722

namespace A010060

/-- `∑[a(∑[n]%n)+1]%2` -/
def P12086589181214490722.Spec : Prop :=
  ∀ n, (P12086589181214490722.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P7940494819178261908

`2-gcd(2, a(floor(n/2))+n)` with `a(0)=0`
-/

namespace A010060.P7940494819178261908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  2 - (Int.gcd 2 (a ⌊(n : ℚ) / 2⌋.toNat + (n : ℤ)) : ℤ)

end

end A010060.P7940494819178261908

namespace A010060

/-- `2-gcd(2, a(floor(n/2))+n)` -/
def P7940494819178261908.Spec : Prop :=
  ∀ n, P7940494819178261908.a n = A010060 n

end A010060

/-! ## A010060.P1461572042010671373

`char[xor(n+1, n+1+n)+1]`
-/

namespace A010060.P1461572042010671373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (n + 1 + n) + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = n then 1 else 0

end

end A010060.P1461572042010671373

namespace A010060

/-- `char[xor(n+1, n+1+n)+1]` -/
def P1461572042010671373.Spec : Prop :=
  ∀ n, (P1461572042010671373.a n : ℤ) = A010060 n

end A010060

/-! ## A010060.P6424848467647783078

`2*n+1-comp[xor(n, 2*n)]`
-/

namespace A010060.P6424848467647783078
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) - (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ)

end

end A010060.P6424848467647783078

namespace A010060

/-- `2*n+1-comp[xor(n, 2*n)]` -/
def P6424848467647783078.Spec : Prop :=
  ∀ n, P6424848467647783078.a n = A010060 n

end A010060

/-!
# A010061: Binary self or Colombian numbers: numbers that cannot be expressed as the sum of distinct terms of the form 2^k+1 (k>=0), or equivalently, numbers not of form m + sum of binary digits of m.

The programs for A010061, the canonical program `A010061.P16238513590265639295` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010061 has offset 1).

The definition of A010061 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010061.P16238513590265639295

`comp[2+a(n-1)-val(n, 2)]` with `a(0)=0`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010061

/-- `comp[2+a(n-1)-val(n, 2)]` -/
def P16238513590265639295.Spec : Prop :=
  ∀ n, (P16238513590265639295.a n : ℤ) = A010061 (n + 1)

theorem P16238513590265639295.correct : P16238513590265639295.Spec := by
  intro n
  simp only [A010061, Nat.add_sub_cancel]

end A010061

/-! ## A010061.P12185028845668704059

`A230301(1+n)-1`
-/

namespace A010061.P12185028845668704059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230301 (1 + n) - 1

end

end A010061.P12185028845668704059

namespace A010061

/-- `A230301(1+n)-1` -/
def P12185028845668704059.Spec : Prop :=
  ∀ n, P12185028845668704059.a n = A010061 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12185028845668704059.correct : P12185028845668704059.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010061] [A010061.P12185028845668704059.a, A010061.P16238513590265639295.f1, A010061.P16238513590265639295.a] [A230301, A230301.P11949614508306179088.a]

end A010061

/-! ## A010061.P2541855690749545370

`comp[A228082(1+n)]`
-/

namespace A010061.P2541855690749545370
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228082 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010061.P2541855690749545370

namespace A010061

/-- `comp[A228082(1+n)]` -/
def P2541855690749545370.Spec : Prop :=
  ∀ n, (P2541855690749545370.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P12477870337104199489

`record[(A228082(n+1)+1)%A228082(n+2)]`
-/

namespace A010061.P12477870337104199489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A228082 (n + 1) + 1) (A228082 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010061.P12477870337104199489

namespace A010061

/-- `record[(A228082(n+1)+1)%A228082(n+2)]` -/
def P12477870337104199489.Spec : Prop :=
  ∀ n, P12477870337104199489.a n = A010061 (n + 1)

end A010061

/-! ## A010061.P5095800943140500785

`eq[1, A227643(n+1)]+1`
-/

namespace A010061.P5095800943140500785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A010061.P5095800943140500785

namespace A010061

/-- `eq[1, A227643(n+1)]+1` -/
def P5095800943140500785.Spec : Prop :=
  ∀ n, (P5095800943140500785.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P3621684634138984768

`A023443(A230301(n+1))`
-/

namespace A010061.P3621684634138984768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A230301 (n + 1)).toNat

end

end A010061.P3621684634138984768

namespace A010061

/-- `A023443(A230301(n+1))` -/
def P3621684634138984768.Spec : Prop :=
  ∀ n, P3621684634138984768.a n = A010061 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3621684634138984768.correct : P3621684634138984768.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A010061] [A010061.P3621684634138984768.a, A010061.P16238513590265639295.f1, A010061.P16238513590265639295.a] [A023443, A023443.P2966051066474347068.a, A230301, A230301.P11949614508306179088.a]

end A010061

/-! ## A010061.P6669341722733002399

`eq[A054977(n), A227643(n)]`
-/

namespace A010061.P6669341722733002399
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054977 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P6669341722733002399

namespace A010061

/-- `eq[A054977(n), A227643(n)]` -/
def P6669341722733002399.Spec : Prop :=
  ∀ n, (P6669341722733002399.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P9305985292100656123

`eq[A057427(n), A227643(n)]`
-/

namespace A010061.P9305985292100656123
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P9305985292100656123

namespace A010061

/-- `eq[A057427(n), A227643(n)]` -/
def P9305985292100656123.Spec : Prop :=
  ∀ n, (P9305985292100656123.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P1559765435762851734

`eq[A158388(n), A227643(n)]`
-/

namespace A010061.P1559765435762851734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158388 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P1559765435762851734

namespace A010061

/-- `eq[A158388(n), A227643(n)]` -/
def P1559765435762851734.Spec : Prop :=
  ∀ n, (P1559765435762851734.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P18433805155922765513

`eq[A164349(n), A227643(n)]`
-/

namespace A010061.P18433805155922765513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164349 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P18433805155922765513

namespace A010061

/-- `eq[A164349(n), A227643(n)]` -/
def P18433805155922765513.Spec : Prop :=
  ∀ n, (P18433805155922765513.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P17493205070235670331

`eq[A227643(n), A334820(n)]`
-/

namespace A010061.P17493205070235670331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334820 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P17493205070235670331

namespace A010061

/-- `eq[A227643(n), A334820(n)]` -/
def P17493205070235670331.Spec : Prop :=
  ∀ n, (P17493205070235670331.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P4717086340463712060

`eq[A132126(n+1), A227643(n)]`
-/

namespace A010061.P4717086340463712060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P4717086340463712060

namespace A010061

/-- `eq[A132126(n+1), A227643(n)]` -/
def P4717086340463712060.Spec : Prop :=
  ∀ n, (P4717086340463712060.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P3890508325380468498

`eq[A227643(n), A267084(n+1)]`
-/

namespace A010061.P3890508325380468498
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227643 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267084 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P3890508325380468498

namespace A010061

/-- `eq[A227643(n), A267084(n+1)]` -/
def P3890508325380468498.Spec : Prop :=
  ∀ n, (P3890508325380468498.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P16600654923222331458

`eq[0, A228085(n)]`
-/

namespace A010061.P16600654923222331458
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228085 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010061.P16600654923222331458

namespace A010061

/-- `eq[0, A228085(n)]` -/
def P16600654923222331458.Spec : Prop :=
  ∀ n, (P16600654923222331458.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P12205123885406408489

`lt[2*A228086(n), n]`
-/

namespace A010061.P12205123885406408489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A228086 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A010061.P12205123885406408489

namespace A010061

/-- `lt[2*A228086(n), n]` -/
def P12205123885406408489.Spec : Prop :=
  ∀ n, (P12205123885406408489.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P15130408289205313403

`eq[A000007(n), A228086(n)]`
-/

namespace A010061.P15130408289205313403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228086 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P15130408289205313403

namespace A010061

/-- `eq[A000007(n), A228086(n)]` -/
def P15130408289205313403.Spec : Prop :=
  ∀ n, (P15130408289205313403.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P7147720856327972243

`eq[A000007(n), A228087(n)]`
-/

namespace A010061.P7147720856327972243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228087 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P7147720856327972243

namespace A010061

/-- `eq[A000007(n), A228087(n)]` -/
def P7147720856327972243.Spec : Prop :=
  ∀ n, (P7147720856327972243.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P14239078778265441019

`eq[A000038(n), A228086(n)]`
-/

namespace A010061.P14239078778265441019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228086 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P14239078778265441019

namespace A010061

/-- `eq[A000038(n), A228086(n)]` -/
def P14239078778265441019.Spec : Prop :=
  ∀ n, (P14239078778265441019.a n : ℤ) = A010061 (n + 1)

end A010061

/-! ## A010061.P3826420518264757439

`eq[A000038(n), A228087(n)]`
-/

namespace A010061.P3826420518264757439
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228087 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010061.P3826420518264757439

namespace A010061

/-- `eq[A000038(n), A228087(n)]` -/
def P3826420518264757439.Spec : Prop :=
  ∀ n, (P3826420518264757439.a n : ℤ) = A010061 (n + 1)

end A010061

/-!
# A010062: a(0)=1; thereafter a(n+1) = a(n) + number of 1's in binary representation of a(n).

The programs for A010062, the canonical program `A010062.P7536324860148748214` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010062 has offset 0).

The definition of A010062 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6753 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010062.P16599651010426930396

`∑[A309674(1+n)]`
-/

namespace A010062.P16599651010426930396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309674 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010062.P16599651010426930396

namespace A010062

/-- `∑[A309674(1+n)]` -/
def P16599651010426930396.Spec : Prop :=
  ∀ n, P16599651010426930396.a n = A010062 n

end A010062

/-! ## A010062.P3451517974193140283

`∑[∑{digits}[A157845(n), #]]`
-/

namespace A010062.P3451517974193140283
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157845 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010062.P3451517974193140283

namespace A010062

/-- `∑[∑{digits}[A157845(n), #]]` -/
def P3451517974193140283.Spec : Prop :=
  ∀ n, (P3451517974193140283.a n : ℤ) = A010062 n

end A010062

/-! ## A010062.P4358965249423021057

`A230088(n+1)-(A309674(n+2)+A230088(n))`
-/

namespace A010062.P4358965249423021057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230088 (n + 1) - (A309674 (n + 2) + A230088 n)

end

end A010062.P4358965249423021057

namespace A010062

/-- `A230088(n+1)-(A309674(n+2)+A230088(n))` -/
def P4358965249423021057.Spec : Prop :=
  ∀ n, P4358965249423021057.a n = A010062 n

end A010062

/-! ## A010062.P7536324860148748214

`log2(A001316(a(n-1)))+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010062

/-- `log2(A001316(a(n-1)))+a(n-1)` -/
def P7536324860148748214.Spec : Prop :=
  ∀ n, P7536324860148748214.a n = (A010062 n : ℝ)

end A010062

/-! ## A010062.P9939119652168443544

`3*a(n-1)-A005187(a(n-1))` with `a(0)=1`
-/

namespace A010062.P9939119652168443544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * a (n - 1) - A005187 (a (n - 1)).toNat

end

end A010062.P9939119652168443544

namespace A010062

/-- `3*a(n-1)-A005187(a(n-1))` -/
def P9939119652168443544.Spec : Prop :=
  ∀ n, P9939119652168443544.a n = A010062 n

end A010062

/-! ## A010062.P7137191443442919722

`A092391(a(n-1))` with `a(0)=1`
-/

namespace A010062.P7137191443442919722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A092391 (a (n - 1)).toNat

end

end A010062.P7137191443442919722

namespace A010062

/-- `A092391(a(n-1))` -/
def P7137191443442919722.Spec : Prop :=
  ∀ n, P7137191443442919722.a n = A010062 n

end A010062

/-! ## A010062.P15075442290886419053

`a(n-1)+A000120(a(n-1))` with `a(0)=1`
-/

namespace A010062.P15075442290886419053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A000120 (a (n - 1)).toNat

end

end A010062.P15075442290886419053

namespace A010062

/-- `a(n-1)+A000120(a(n-1))` -/
def P15075442290886419053.Spec : Prop :=
  ∀ n, P15075442290886419053.a n = A010062 n

end A010062

/-! ## A010062.P15096942691123953191

`a(n-1)+a(n-1)-A011371(a(n-1))` with `a(0)=1`
-/

namespace A010062.P15096942691123953191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (a (n - 1) - A011371 (a (n - 1)).toNat)

end

end A010062.P15096942691123953191

namespace A010062

/-- `a(n-1)+a(n-1)-A011371(a(n-1))` -/
def P15096942691123953191.Spec : Prop :=
  ∀ n, P15096942691123953191.a n = A010062 n

end A010062

/-! ## A010062.P8536955092939278926

`eq[0, A096303(n+1)]+1`
-/

namespace A010062.P8536955092939278926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096303 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A010062.P8536955092939278926

namespace A010062

/-- `eq[0, A096303(n+1)]+1` -/
def P8536955092939278926.Spec : Prop :=
  ∀ n, (P8536955092939278926.a n : ℤ) = A010062 n

end A010062

/-! ## A010062.P13799703256360802249

`A048881(a(n-1)+a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A010062.P13799703256360802249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A048881 (a (n - 1) + a (n - 1)).toNat + a (n - 1)

end

end A010062.P13799703256360802249

namespace A010062

/-- `A048881(a(n-1)+a(n-1))+a(n-1)` -/
def P13799703256360802249.Spec : Prop :=
  ∀ n, P13799703256360802249.a n = A010062 n

end A010062

/-! ## A010062.P5083974441047202524

`A227361(a(n-1)+a(n-1))-a(n-1)` with `a(0)=1`
-/

namespace A010062.P5083974441047202524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A227361 (a (n - 1) + a (n - 1)).toNat - a (n - 1)

end

end A010062.P5083974441047202524

namespace A010062

/-- `A227361(a(n-1)+a(n-1))-a(n-1)` -/
def P5083974441047202524.Spec : Prop :=
  ∀ n, P5083974441047202524.a n = A010062 n

end A010062

/-! ## A010062.P12952866792766928489

`A228083(∑[n]+1)`
-/

namespace A010062.P12952866792766928489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228083 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A010062.P12952866792766928489

namespace A010062

/-- `A228083(∑[n]+1)` -/
def P12952866792766928489.Spec : Prop :=
  ∀ n, P12952866792766928489.a n = A010062 n

end A010062

/-!
# A010063: a(n+1) = a(n) + sum of digits in base 3 representation of a(n), with a(0) = 1.

The programs for A010063, the canonical program `A010063.P7006521606686204256` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010063 has offset 0).

The definition of A010063 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1274 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010063.P7006521606686204256

`A230641(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010063

/-- `A230641(a(n-1))` -/
def P7006521606686204256.Spec : Prop :=
  ∀ n, P7006521606686204256.a n = A010063 n

theorem P7006521606686204256.correct : P7006521606686204256.Spec := by
  intro n
  simp only [A010063]

end A010063

/-! ## A010063.P9805425856909328380

`2*A089792(a(n-1))` with `a(0)=1`
-/

namespace A010063.P9805425856909328380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A089792 (a (n - 1)).toNat

end

end A010063.P9805425856909328380

namespace A010063

/-- `2*A089792(a(n-1))` -/
def P9805425856909328380.Spec : Prop :=
  ∀ n, P9805425856909328380.a n = A010063 n

/-- Found by the tactic `unfold_references`. -/
theorem P9805425856909328380.correct : P9805425856909328380.Spec := by
  intro n
  simp only [A010063, Nat.add_sub_cancel, A010063.P9805425856909328380.a, A010063.P7006521606686204256.a, A089792, A089792.P9464686631977204043.a, A230641, A230641.P12572480448472300178.a, A053735, A053735.P3640341592284089632.a, A054861, A054861.P6137810495506521191.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A010063

/-! ## A010063.P252705019151111682

`A053735(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A010063.P252705019151111682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053735 (a (n - 1)).toNat + a (n - 1)

end

end A010063.P252705019151111682

namespace A010063

/-- `A053735(a(n-1))+a(n-1)` -/
def P252705019151111682.Spec : Prop :=
  ∀ n, P252705019151111682.a n = A010063 n

end A010063

/-! ## A010063.P17555734359049921154

`2*(a(n-1)-A054861(a(n-1)))` with `a(0)=1`
-/

namespace A010063.P17555734359049921154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * (a (n - 1) - A054861 (a (n - 1)).toNat)

end

end A010063.P17555734359049921154

namespace A010063

/-- `2*(a(n-1)-A054861(a(n-1)))` -/
def P17555734359049921154.Spec : Prop :=
  ∀ n, P17555734359049921154.a n = A010063 n

end A010063

/-! ## A010063.P17001100990432815952

`A005843(A089792(a(n-1)))` with `a(0)=1`
-/

namespace A010063.P17001100990432815952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A005843 (A089792 (a (n - 1)).toNat).toNat

end

end A010063.P17001100990432815952

namespace A010063

/-- `A005843(A089792(a(n-1)))` -/
def P17001100990432815952.Spec : Prop :=
  ∀ n, P17001100990432815952.a n = A010063 n

end A010063

/-!
# A010064: Base 4 self or Colombian numbers (not of form k + sum of base 4 digits of k).

The programs for A010064, there is no canonical definition to state claims against.
-/

/-! ## A010064.P7581717995961080941

`comp[A349829(1+n)]`
-/

namespace A010064.P7581717995961080941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349829 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010064.P7581717995961080941

/-! ## A010064.P7809220258100288744

`record[gcd(n, A230632(n))]`
-/

namespace A010064.P7809220258100288744
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A230632 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010064.P7809220258100288744

/-! ## A010064.P1902641711532933658

`eq[0, A007318(n)*A230632(n)]`
-/

namespace A010064.P1902641711532933658
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A230632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010064.P1902641711532933658

/-! ## A010064.P4991828060829939214

`record[A028310(n)-n*A230632(n)]`
-/

namespace A010064.P4991828060829939214
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - (n : ℤ) * A230632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010064.P4991828060829939214

/-! ## A010064.P4175179130489575713

`record[n-A158463(n)*A230632(n)]`
-/

namespace A010064.P4175179130489575713
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A158463 n * A230632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010064.P4175179130489575713

/-! ## A010064.P16072418373474359555

`lt[A228082(n+1)*A230632(n), n]`
-/

namespace A010064.P16072418373474359555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228082 (n + 1) * A230632 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A010064.P16072418373474359555

/-! ## A010064.P16353307557146475031

`eq[2, A151800(A151800(n)*A230632(n))]`
-/

namespace A010064.P16353307557146475031
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (A151800 n * A230632 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010064.P16353307557146475031

/-! ## A010064.P445570329640993415

`eq[A082285(n)*A230632(n), A230632(n)]`
-/

namespace A010064.P445570329640993415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082285 n * A230632 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010064.P445570329640993415

/-! ## A010064.P8352926787719126892

`comp[A230631(n)]`
-/

namespace A010064.P8352926787719126892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230631 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010064.P8352926787719126892

/-! ## A010064.P11734308015686887371

`comp[A053737(n)+n]`
-/

namespace A010064.P11734308015686887371
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053737 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010064.P11734308015686887371

/-! ## A010064.P6056752992230661031

`comp[A139352(n)+A092391(n)]`
-/

namespace A010064.P6056752992230661031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 n + A092391 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010064.P6056752992230661031

/-! ## A010064.P17638737944681603993

`eq[A018876(n*A230632(n)), A230632(n)]`
-/

namespace A010064.P17638737944681603993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018876 ((n : ℤ) * A230632 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230632 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010064.P17638737944681603993

/-! ## A010064.P18251593670575485740

`eq[1, A005408(A005408(n)*A230632(n))]`
-/

namespace A010064.P18251593670575485740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A005408 n * A230632 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010064.P18251593670575485740

/-! ## A010064.P6154624326553865114

`eq[1, A008574(A008574(n)*A230632(n))]`
-/

namespace A010064.P6154624326553865114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A008574 n * A230632 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010064.P6154624326553865114

/-!
# A010065: a(n+1) = a(n) + sum of digits in base 4 representation of a(n), with a(0) = 1.

The programs for A010065, the canonical program `A010065.P1949019084322697027` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010065 has offset 0).

The definition of A010065 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1147 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010065.P1949019084322697027

`A230631(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010065

/-- `A230631(a(n-1))` -/
def P1949019084322697027.Spec : Prop :=
  ∀ n, P1949019084322697027.a n = A010065 n

theorem P1949019084322697027.correct : P1949019084322697027.Spec := by
  intro n
  simp only [A010065]

end A010065

/-! ## A010065.P16876065183288556509

`A053737(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A010065.P16876065183288556509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053737 (a (n - 1)).toNat + a (n - 1)

end

end A010065.P16876065183288556509

namespace A010065

/-- `A053737(a(n-1))+a(n-1)` -/
def P16876065183288556509.Spec : Prop :=
  ∀ n, P16876065183288556509.a n = A010065 n

end A010065

/-! ## A010065.P1285297051859886091

`record[A230631(a(A064989(n)))]` with `a(0)=1, a(1)=1`
-/

namespace A010065.P1285297051859886091
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  A230631 (f1 (A064989 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010065.P1285297051859886091

namespace A010065

/-- `record[A230631(a(A064989(n)))]` -/
def P1285297051859886091.Spec : Prop :=
  ∀ n, P1285297051859886091.a n = A010065 n

end A010065

/-! ## A010065.P1661921519264857305

`a(n-1)+A139352(a(n-1))+A000120(a(n-1))` with `a(0)=1`
-/

namespace A010065.P1661921519264857305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (A139352 (a (n - 1)).toNat + A000120 (a (n - 1)).toNat)

end

end A010065.P1661921519264857305

namespace A010065

/-- `a(n-1)+A139352(a(n-1))+A000120(a(n-1))` -/
def P1661921519264857305.Spec : Prop :=
  ∀ n, P1661921519264857305.a n = A010065 n

end A010065

/-! ## A010065.P5485243205070017918

`record[A230631(T(n-1,k))]` with `a(0)=1`
-/

namespace A010065.P5485243205070017918
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A230631 (SequenceMachineLib.triUp f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010065.P5485243205070017918

namespace A010065

/-- `record[A230631(T(n-1,k))]` -/
def P5485243205070017918.Spec : Prop :=
  ∀ n, P5485243205070017918.a n = A010065 n

end A010065

/-!
# A010066: a(n+1) = a(n) + sum of digits in base 5 representation of a(n).

The programs for A010066, the canonical program `A010066.P7325660255468530179` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010066 has offset 0).

The definition of A010066 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 970 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010066.P7325660255468530179

`A230865(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010066

/-- `A230865(a(n-1))` -/
def P7325660255468530179.Spec : Prop :=
  ∀ n, P7325660255468530179.a n = A010066 n

theorem P7325660255468530179.correct : P7325660255468530179.Spec := by
  intro n
  simp only [A010066]

end A010066

/-! ## A010066.P12166091456294714150

`A053824(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A010066.P12166091456294714150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053824 (a (n - 1)).toNat + a (n - 1)

end

end A010066.P12166091456294714150

namespace A010066

/-- `A053824(a(n-1))+a(n-1)` -/
def P12166091456294714150.Spec : Prop :=
  ∀ n, P12166091456294714150.a n = A010066 n

end A010066

/-! ## A010066.P3253162982646562368

`record[A171462(A212120(n+1)+1)]`
-/

namespace A010066.P3253162982646562368
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171462 (A212120 (n + 1) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010066.P3253162982646562368

namespace A010066

/-- `record[A171462(A212120(n+1)+1)]` -/
def P3253162982646562368.Spec : Prop :=
  ∀ n, P3253162982646562368.a n = A010066 n

end A010066

/-!
# A010067: Base 6 self or Colombian numbers (not of form k + sum of base 6 digits of k).

The programs for A010067, the canonical program `A010067.P2197668765657089128` is in `Seq.B004.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010067 has offset 1).

The definition of A010067 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 783 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010067.P5168484989022469320

`comp[A053827(n)+n]`
-/

namespace A010067.P5168484989022469320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010067.P5168484989022469320

namespace A010067

/-- `comp[A053827(n)+n]` -/
def P5168484989022469320.Spec : Prop :=
  ∀ n, (P5168484989022469320.a n : ℤ) = A010067 (n + 1)

end A010067

/-! ## A010067.P14427305279874454253

`comp[A173526(n+1)-1+n]`
-/

namespace A010067.P14427305279874454253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173526 (n + 1) - 1 + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010067.P14427305279874454253

namespace A010067

/-- `comp[A173526(n+1)-1+n]` -/
def P14427305279874454253.Spec : Prop :=
  ∀ n, (P14427305279874454253.a n : ℤ) = A010067 (n + 1)

end A010067

/-! ## A010067.P2197668765657089128

`lt[char[A053827(n)+n], 1/A055151(n)]`

The canonical program, it is in `Seq.B004.C000`.
-/

namespace A010067

/-- `lt[char[A053827(n)+n], 1/A055151(n)]` -/
def P2197668765657089128.Spec : Prop :=
  ∀ n, (P2197668765657089128.a n : ℤ) = A010067 (n + 1)

theorem P2197668765657089128.correct : P2197668765657089128.Spec := by
  intro n
  simp only [A010067, Nat.add_sub_cancel]

end A010067

/-! ## A010067.P10292062813021704445

`lt[char[A053827(n)+n]*A096962(n+1), n]`
-/

namespace A010067.P10292062813021704445
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053827 n + (n : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A096962 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A010067.P10292062813021704445

namespace A010067

/-- `lt[char[A053827(n)+n]*A096962(n+1), n]` -/
def P10292062813021704445.Spec : Prop :=
  ∀ n, (P10292062813021704445.a n : ℤ) = A010067 (n + 1)

end A010067

/-! ## A010067.P11914630039779140907

`comp[A053828(A020657(n+1))+n]`
-/

namespace A010067.P11914630039779140907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053828 (A020657 (n + 1)).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010067.P11914630039779140907

namespace A010067

/-- `comp[A053828(A020657(n+1))+n]` -/
def P11914630039779140907.Spec : Prop :=
  ∀ n, (P11914630039779140907.a n : ℤ) = A010067 (n + 1)

end A010067

/-! ## A010067.P10412158808350885524

`comp[A007953(A007092(n))+n]`
-/

namespace A010067.P10412158808350885524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007092 n).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010067.P10412158808350885524

namespace A010067

/-- `comp[A007953(A007092(n))+n]` -/
def P10412158808350885524.Spec : Prop :=
  ∀ n, (P10412158808350885524.a n : ℤ) = A010067 (n + 1)

end A010067

/-!
# A010068: a(n+1) = a(n) + sum of digits in base 6 representation of a(n).

The programs for A010068, the canonical program `A010068.P5749664514502212165` is in `Seq.B002.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010068 has offset 0).

The definition of A010068 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 862 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010068.P5749664514502212165

`A053827(a(n-1))+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C000`.
-/

namespace A010068

/-- `A053827(a(n-1))+a(n-1)` -/
def P5749664514502212165.Spec : Prop :=
  ∀ n, P5749664514502212165.a n = A010068 n

theorem P5749664514502212165.correct : P5749664514502212165.Spec := by
  intro n
  simp only [A010068]

end A010068

/-! ## A010068.P15784102197706168724

`a(n-1)-(1-A173526(a(n-1)+1))` with `a(0)=1`
-/

namespace A010068.P15784102197706168724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - (1 - A173526 (a (n - 1) + 1).toNat)

end

end A010068.P15784102197706168724

namespace A010068

/-- `a(n-1)-(1-A173526(a(n-1)+1))` -/
def P15784102197706168724.Spec : Prop :=
  ∀ n, P15784102197706168724.a n = A010068 n

end A010068

/-! ## A010068.P13712498051317653957

`A072175(A365532(n+1))+A000217(n)`
-/

namespace A010068.P13712498051317653957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072175 (A365532 (n + 1)).toNat + A000217 n

end

end A010068.P13712498051317653957

namespace A010068

/-- `A072175(A365532(n+1))+A000217(n)` -/
def P13712498051317653957.Spec : Prop :=
  ∀ n, P13712498051317653957.a n = A010068 n

end A010068

/-!
# A010069: a(n+1) = a(n) + sum of digits in base 7 representation of a(n).

The programs for A010069, the canonical program `A010069.P133090985606594522` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010069 has offset 0).

The definition of A010069 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 756 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010069.P133090985606594522

`A053828(a(n-1))+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010069

/-- `A053828(a(n-1))+a(n-1)` -/
def P133090985606594522.Spec : Prop :=
  ∀ n, P133090985606594522.a n = A010069 n

theorem P133090985606594522.correct : P133090985606594522.Spec := by
  intro n
  simp only [A010069]

end A010069

/-! ## A010069.P9963419591966896958

`eq[A172359(A035115(n+1)), A291763(n)]`
-/

namespace A010069.P9963419591966896958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172359 (A035115 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291763 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010069.P9963419591966896958

namespace A010069

/-- `eq[A172359(A035115(n+1)), A291763(n)]` -/
def P9963419591966896958.Spec : Prop :=
  ∀ n, (P9963419591966896958.a n : ℤ) = A010069 n

end A010069

/-! ## A010069.P15130763920301826433

`eq[A187715(A214956(n+1)), A291763(n)]`
-/

namespace A010069.P15130763920301826433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187715 (A214956 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291763 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010069.P15130763920301826433

namespace A010069

/-- `eq[A187715(A214956(n+1)), A291763(n)]` -/
def P15130763920301826433.Spec : Prop :=
  ∀ n, (P15130763920301826433.a n : ℤ) = A010069 n

end A010069

/-! ## A010069.P11527437689971149721

`record[gcd(n+1, A074612(3*n))]`
-/

namespace A010069.P11527437689971149721
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A074612 (3 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010069.P11527437689971149721

namespace A010069

/-- `record[gcd(n+1, A074612(3*n))]` -/
def P11527437689971149721.Spec : Prop :=
  ∀ n, (P11527437689971149721.a n : ℤ) = A010069 n

end A010069

/-! ## A010069.P1570837757452829877

`record[A002652(A037462(n))]`
-/

namespace A010069.P1570837757452829877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002652 (A037462 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010069.P1570837757452829877

namespace A010069

/-- `record[A002652(A037462(n))]` -/
def P1570837757452829877.Spec : Prop :=
  ∀ n, P1570837757452829877.a n = A010069 n

end A010069

/-!
# A010070: Base 8 self or Colombian numbers (not of form k + sum of base 8 digits of k).

The programs for A010070, the canonical program `A010070.P9415386238020052903` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010070 has offset 1).

The definition of A010070 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 608 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010070.P15885608952423901132

`comp[A053829(n)+n]`
-/

namespace A010070.P15885608952423901132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053829 n + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010070.P15885608952423901132

namespace A010070

/-- `comp[A053829(n)+n]` -/
def P15885608952423901132.Spec : Prop :=
  ∀ n, (P15885608952423901132.a n : ℤ) = A010070 (n + 1)

end A010070

/-! ## A010070.P9415386238020052903

`comp[A173528(n+1)+n-1]`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010070

/-- `comp[A173528(n+1)+n-1]` -/
def P9415386238020052903.Spec : Prop :=
  ∀ n, (P9415386238020052903.a n : ℤ) = A010070 (n + 1)

theorem P9415386238020052903.correct : P9415386238020052903.Spec := by
  intro n
  simp only [A010070, Nat.add_sub_cancel]

end A010070

/-! ## A010070.P13774723170154341420

`comp[2*n-7*A054897(n)]`
-/

namespace A010070.P13774723170154341420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - 7 * A054897 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010070.P13774723170154341420

namespace A010070

/-- `comp[2*n-7*A054897(n)]` -/
def P13774723170154341420.Spec : Prop :=
  ∀ n, (P13774723170154341420.a n : ℤ) = A010070 (n + 1)

end A010070

/-! ## A010070.P18024404432432226566

`comp[A007953(A007094(n))+n]`
-/

namespace A010070.P18024404432432226566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A007094 n).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A010070.P18024404432432226566

namespace A010070

/-- `comp[A007953(A007094(n))+n]` -/
def P18024404432432226566.Spec : Prop :=
  ∀ n, (P18024404432432226566.a n : ℤ) = A010070 (n + 1)

end A010070

/-! ## A010070.P9063589602324663661

`∑[∑[A213358(∏{d}[n+1, #])]]`
-/

namespace A010070.P9063589602324663661
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213358 (∏ d ∈ Nat.divisors (f3 n), d)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010070.P9063589602324663661

namespace A010070

/-- `∑[∑[A213358(∏{d}[n+1, #])]]` -/
def P9063589602324663661.Spec : Prop :=
  ∀ n, P9063589602324663661.a n = A010070 (n + 1)

end A010070

/-!
# A010071: a(n+1) = a(n) + sum of digits in base 8 representation of a(n).

The programs for A010071, the canonical program `A010071.P8562185197263536109` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010071 has offset 0).

The definition of A010071 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 735 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010071.P16193057405610766638

`A053829(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A010071.P16193057405610766638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053829 (a (n - 1)).toNat + a (n - 1)

end

end A010071.P16193057405610766638

namespace A010071

/-- `A053829(a(n-1))+a(n-1)` -/
def P16193057405610766638.Spec : Prop :=
  ∀ n, P16193057405610766638.a n = A010071 n

end A010071

/-! ## A010071.P8562185197263536109

`a(n-1)+A173528(a(n-1)+1)-1` with `a(0)=1`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010071

/-- `a(n-1)+A173528(a(n-1)+1)-1` -/
def P8562185197263536109.Spec : Prop :=
  ∀ n, P8562185197263536109.a n = A010071 n

theorem P8562185197263536109.correct : P8562185197263536109.Spec := by
  intro n
  simp only [A010071]

end A010071

/-! ## A010071.P3047036393657901097

`A084824(A259201(2*(n+2)))`
-/

namespace A010071.P3047036393657901097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084824 (A259201 (2 * (n + 2) + 20)).toNat

end

end A010071.P3047036393657901097

namespace A010071

/-- `A084824(A259201(2*(n+2)))` -/
def P3047036393657901097.Spec : Prop :=
  ∀ n, P3047036393657901097.a n = A010071 n

end A010071

/-! ## A010071.P14117217661373833996

`record[A120752(n+1)-A223012(n+1)]`
-/

namespace A010071.P14117217661373833996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120752 (n + 1) - A223012 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010071.P14117217661373833996

namespace A010071

/-- `record[A120752(n+1)-A223012(n+1)]` -/
def P14117217661373833996.Spec : Prop :=
  ∀ n, P14117217661373833996.a n = A010071 n

end A010071

/-! ## A010071.P2814150524078790975

`eq[A337535(A000041(n)), A363654(n+2)]`
-/

namespace A010071.P2814150524078790975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337535 (A000041 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363654 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010071.P2814150524078790975

namespace A010071

/-- `eq[A337535(A000041(n)), A363654(n+2)]` -/
def P2814150524078790975.Spec : Prop :=
  ∀ n, (P2814150524078790975.a n : ℤ) = A010071 n

end A010071

/-!
# A010072: a(n+1) = a(n) + sum of digits in base 9 representation of a(n).

The programs for A010072, the canonical program `A010072.P10490192665339776689` is in `Seq.B001.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010072 has offset 0).

The definition of A010072 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3189 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010072.P10490192665339776689

`A053830(a(n-1))+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C000`.
-/

namespace A010072

/-- `A053830(a(n-1))+a(n-1)` -/
def P10490192665339776689.Spec : Prop :=
  ∀ n, P10490192665339776689.a n = A010072 n

theorem P10490192665339776689.correct : P10490192665339776689.Spec := by
  intro n
  simp only [A010072]

end A010072

/-! ## A010072.P6098001465226422162

`A053830(a(n-1))-A001489(a(n-1))` with `a(0)=1`
-/

namespace A010072.P6098001465226422162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A053830 (a (n - 1)).toNat - A001489 (a (n - 1)).toNat

end

end A010072.P6098001465226422162

namespace A010072

/-- `A053830(a(n-1))-A001489(a(n-1))` -/
def P6098001465226422162.Spec : Prop :=
  ∀ n, P6098001465226422162.a n = A010072 n

end A010072

/-! ## A010072.P4195738701495014213

`lt[A259363(n), A006519(n+1)]+1`
-/

namespace A010072.P4195738701495014213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259363 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A010072.P4195738701495014213

namespace A010072

/-- `lt[A259363(n), A006519(n+1)]+1` -/
def P4195738701495014213.Spec : Prop :=
  ∀ n, (P4195738701495014213.a n : ℤ) = A010072 n

end A010072

/-! ## A010072.P12653314583651849526

`record[and(A008458(n), A096603(n+1))]`
-/

namespace A010072.P12653314583651849526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A008458 n) (A096603 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010072.P12653314583651849526

namespace A010072

/-- `record[and(A008458(n), A096603(n+1))]` -/
def P12653314583651849526.Spec : Prop :=
  ∀ n, P12653314583651849526.a n = A010072 n

end A010072

/-! ## A010072.P13551152655894900061

`∑[gcd(A011782(n), A272598(2*n+1))]`
-/

namespace A010072.P13551152655894900061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A011782 n) (A272598 (2 * n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A010072.P13551152655894900061

namespace A010072

/-- `∑[gcd(A011782(n), A272598(2*n+1))]` -/
def P13551152655894900061.Spec : Prop :=
  ∀ n, (P13551152655894900061.a n : ℤ) = A010072 n

end A010072

/-!
# A010073: a(n) = sum of base-6 digits of a(n-1) + sum of base-6 digits of a(n-2); a(0)=0, a(1)=1.

The programs for A010073, the canonical program `A010073.P17104728851019224169` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010073 has offset 0).

The definition of A010073 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010073.P17104728851019224169

`a(n-1)+a(n-2)-5*(floor(a(n-1)/6)+floor(a(n-2)/6))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010073

/-- `a(n-1)+a(n-2)-5*(floor(a(n-1)/6)+floor(a(n-2)/6))` -/
def P17104728851019224169.Spec : Prop :=
  ∀ n, P17104728851019224169.a n = A010073 n

theorem P17104728851019224169.correct : P17104728851019224169.Spec := by
  intro n
  simp only [A010073]

end A010073

/-!
# A010074: a(n) = sum of base-7 digits of a(n-1) + sum of base-7 digits of a(n-2).

The programs for A010074, the canonical program `A010074.P6839260468520047240` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010074 has offset 0).

The definition of A010074 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010074.P6839260468520047240

`a(n-1)+a(n-2)-6*(floor(a(n-1)/7)+floor(a(n-2)/7))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010074

/-- `a(n-1)+a(n-2)-6*(floor(a(n-1)/7)+floor(a(n-2)/7))` -/
def P6839260468520047240.Spec : Prop :=
  ∀ n, P6839260468520047240.a n = A010074 n

theorem P6839260468520047240.correct : P6839260468520047240.Spec := by
  intro n
  simp only [A010074]

end A010074

/-!
# A010075: a(n) = sum of base-8 digits of a(n-1) + sum of base-8 digits of a(n-2).

The programs for A010075, the canonical program `A010075.P3459006349990461590` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010075 has offset 0).

The definition of A010075 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010075.P3459006349990461590

`a(n-1)+a(n-2)-7*(floor(a(n-1)/8)+floor(a(n-2)/8))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010075

/-- `a(n-1)+a(n-2)-7*(floor(a(n-1)/8)+floor(a(n-2)/8))` -/
def P3459006349990461590.Spec : Prop :=
  ∀ n, P3459006349990461590.a n = A010075 n

theorem P3459006349990461590.correct : P3459006349990461590.Spec := by
  intro n
  simp only [A010075]

end A010075

/-!
# A010076: a(n) = sum of base-9 digits of a(n-1) + sum of base-9 digits of a(n-2).

The programs for A010076, the canonical program `A010076.P9138790686699649697` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010076 has offset 0).

The definition of A010076 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010076.P9138790686699649697

`a(n-1)+a(n-2)-8*(floor(a(n-1)/9)+floor(a(n-2)/9))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010076

/-- `a(n-1)+a(n-2)-8*(floor(a(n-1)/9)+floor(a(n-2)/9))` -/
def P9138790686699649697.Spec : Prop :=
  ∀ n, P9138790686699649697.a n = A010076 n

theorem P9138790686699649697.correct : P9138790686699649697.Spec := by
  intro n
  simp only [A010076]

end A010076

/-!
# A010077: a(n) = sum of digits of a(n-1) + sum of digits of a(n-2); a(0) = 0, a(1) = 1.

The programs for A010077, the canonical program `A010077.P15853634980569873792` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010077 has offset 0).

The definition of A010077 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010077.P15853634980569873792

`a(n-1)+a(n-2)-9*(floor(a(n-1)/10)+floor(a(n-2)/10))` with `a(0)=0, a(1)=1`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010077

/-- `a(n-1)+a(n-2)-9*(floor(a(n-1)/10)+floor(a(n-2)/10))` -/
def P15853634980569873792.Spec : Prop :=
  ∀ n, P15853634980569873792.a n = A010077 n

theorem P15853634980569873792.correct : P15853634980569873792.Spec := by
  intro n
  simp only [A010077]

end A010077

/-!
# A010078: Shortest representation of -n in 2's-complement format.

The programs for A010078, the canonical program `A010078.P5123323664585189692` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010078 has offset 1).

The definition of A010078 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010078.P2072697682528958074

`∑{d}[2^ceil(log2(n+1)), #]-n`
-/

namespace A010078.P2072697682528958074
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d : ℕ) : ℤ) - (n : ℤ)

end

end A010078.P2072697682528958074

namespace A010078

/-- `∑{d}[2^ceil(log2(n+1)), #]-n` -/
def P2072697682528958074.Spec : Prop :=
  ∀ n, P2072697682528958074.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P5123323664585189692

`fp[or(n+1, n-1)/4]-n`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010078

/-- `fp[or(n+1, n-1)/4]-n` -/
def P5123323664585189692.Spec : Prop :=
  ∀ n, P5123323664585189692.a n = A010078 (n + 1)

theorem P5123323664585189692.correct : P5123323664585189692.Spec := by
  intro n
  simp only [A010078, Nat.add_sub_cancel]

end A010078

/-! ## A010078.P3128075379743518518

`fp[xor(n+1, n-1)/4]-n`
-/

namespace A010078.P3128075379743518518
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor (n + 1 : ℤ) ((n : ℤ) - 1) : ℚ) / 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 : ℤ) - (n : ℤ)

end

end A010078.P3128075379743518518

namespace A010078

/-- `fp[xor(n+1, n-1)/4]-n` -/
def P3128075379743518518.Spec : Prop :=
  ∀ n, P3128075379743518518.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P5939666550830967689

`log2(gcd(2, n))+2*a(floor(n/2))` with `a(0)=1`
-/

namespace A010078.P5939666550830967689
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  Real.logb 2 (Nat.gcd 2 n : ℝ) + 2 * a ⌊(n : ℚ) / 2⌋.toNat

end

end A010078.P5939666550830967689

namespace A010078

/-- `log2(gcd(2, n))+2*a(floor(n/2))` -/
def P5939666550830967689.Spec : Prop :=
  ∀ n, P5939666550830967689.a n = (A010078 (n + 1) : ℝ)

end A010078

/-! ## A010078.P14053447473060372845

`2*∑[char[2^n]*n]+1-n`
-/

namespace A010078.P14053447473060372845
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1 : ℕ) : ℤ) - (n : ℤ)

end

end A010078.P14053447473060372845

namespace A010078

/-- `2*∑[char[2^n]*n]+1-n` -/
def P14053447473060372845.Spec : Prop :=
  ∀ n, P14053447473060372845.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P6101507198199144228

`2*a(floor(n/2))+1-n%2` with `a(0)=1`
-/

namespace A010078.P6101507198199144228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a ⌊(n : ℚ) / 2⌋.toNat + 1 - ((n % 2 : ℕ) : ℤ)

end

end A010078.P6101507198199144228

namespace A010078

/-- `2*a(floor(n/2))+1-n%2` -/
def P6101507198199144228.Spec : Prop :=
  ∀ n, P6101507198199144228.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P17557843729973747943

`(a(n-1)+n-1)%(2*n)+n` with `a(0)=1`
-/

namespace A010078.P17557843729973747943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (a (n - 1) + (n : ℤ) - 1) (2 * n : ℤ) + (n : ℤ)

end

end A010078.P17557843729973747943

namespace A010078

/-- `(a(n-1)+n-1)%(2*n)+n` -/
def P17557843729973747943.Spec : Prop :=
  ∀ n, P17557843729973747943.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P18093516119547781191

`or(a(n-1)+n-1, 2*n)-n` with `a(0)=1`
-/

namespace A010078.P18093516119547781191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (a (n - 1) + ((n : ℤ) - 1)) (2 * n : ℤ) - (n : ℤ)

end

end A010078.P18093516119547781191

namespace A010078

/-- `or(a(n-1)+n-1, 2*n)-n` -/
def P18093516119547781191.Spec : Prop :=
  ∀ n, P18093516119547781191.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P6109458757491965265

`or(2*a(floor(n/2)), 2^val(n+1, 2))` with `a(0)=1`
-/

namespace A010078.P6109458757491965265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (2 * a ⌊(n : ℚ) / 2⌋.toNat) (2 ^ SequenceMachineLib.valuation (n + 1) 2)

end

end A010078.P6109458757491965265

namespace A010078

/-- `or(2*a(floor(n/2)), 2^val(n+1, 2))` -/
def P6109458757491965265.Spec : Prop :=
  ∀ n, (P6109458757491965265.a n : ℤ) = A010078 (n + 1)

end A010078

/-! ## A010078.P6102151060139533859

`(2*floor(n/a(n-1))+1)*a(n-1)-1` with `a(0)=1`
-/

namespace A010078.P6102151060139533859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (2 * ⌊(n : ℚ) / (a (n - 1) : ℚ)⌋ + 1) * a (n - 1) - 1

end

end A010078.P6102151060139533859

namespace A010078

/-- `(2*floor(n/a(n-1))+1)*a(n-1)-1` -/
def P6102151060139533859.Spec : Prop :=
  ∀ n, P6102151060139533859.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P16672204402934603855

`or(A035327(n), A062383(n))`
-/

namespace A010078.P16672204402934603855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A035327 n) (A062383 n)

end

end A010078.P16672204402934603855

namespace A010078

/-- `or(A035327(n), A062383(n))` -/
def P16672204402934603855.Spec : Prop :=
  ∀ n, P16672204402934603855.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P10829110817980051024

`A080565(n+1)%A016789(n)`
-/

namespace A010078.P10829110817980051024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080565 (n + 1)) (A016789 n)

end

end A010078.P10829110817980051024

namespace A010078

/-- `A080565(n+1)%A016789(n)` -/
def P10829110817980051024.Spec : Prop :=
  ∀ n, P10829110817980051024.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P5057754717218878679

`xor(A145341(n+1), A175920(n))`
-/

namespace A010078.P5057754717218878679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A145341 (n + 1)) (A175920 n)

end

end A010078.P5057754717218878679

namespace A010078

/-- `xor(A145341(n+1), A175920(n))` -/
def P5057754717218878679.Spec : Prop :=
  ∀ n, P5057754717218878679.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P6900698167321632387

`xor(A092323(n+1), A092754(n+1))`
-/

namespace A010078.P6900698167321632387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A092323 (n + 1)) (A092754 (n + 1))

end

end A010078.P6900698167321632387

namespace A010078

/-- `xor(A092323(n+1), A092754(n+1))` -/
def P6900698167321632387.Spec : Prop :=
  ∀ n, P6900698167321632387.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P6974283876085459141

`A004761(∏[1+char[2^n]+char[1]]-n+1)`
-/

namespace A010078.P6974283876085459141
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + ((if ∃ j, f2 j = n then 1 else 0) + (if ∃ j, f3 j = n then 1 else 0))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004761 (((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ) + 1).toNat

end

end A010078.P6974283876085459141

namespace A010078

/-- `A004761(∏[1+char[2^n]+char[1]]-n+1)` -/
def P6974283876085459141.Spec : Prop :=
  ∀ n, P6974283876085459141.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P3565654031504338499

`A117120(A004761(n+2))`
-/

namespace A010078.P3565654031504338499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117120 (A004761 (n + 2)).toNat

end

end A010078.P3565654031504338499

namespace A010078

/-- `A117120(A004761(n+2))` -/
def P3565654031504338499.Spec : Prop :=
  ∀ n, P3565654031504338499.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P6435872784900548726

`xor(2*n+1, A279645(2*n+1))`
-/

namespace A010078.P6435872784900548726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 * n + 1 : ℤ) (A279645 (2 * n + 1))

end

end A010078.P6435872784900548726

namespace A010078

/-- `xor(2*n+1, A279645(2*n+1))` -/
def P6435872784900548726.Spec : Prop :=
  ∀ n, P6435872784900548726.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P13076161630462680166

`xor(n, A000225(A070939(2*n+1)))`
-/

namespace A010078.P13076161630462680166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A000225 (A070939 (2 * n + 1)).toNat)

end

end A010078.P13076161630462680166

namespace A010078

/-- `xor(n, A000225(A070939(2*n+1)))` -/
def P13076161630462680166.Spec : Prop :=
  ∀ n, P13076161630462680166.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P15277488640526077284

`A059894(A145341(n+1))`
-/

namespace A010078.P15277488640526077284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059894 (A145341 (n + 1)).toNat

end

end A010078.P15277488640526077284

namespace A010078

/-- `A059894(A145341(n+1))` -/
def P15277488640526077284.Spec : Prop :=
  ∀ n, P15277488640526077284.a n = A010078 (n + 1)

end A010078

/-! ## A010078.P11642252801322834935

`A231551(xor(n, 2*n+1))`
-/

namespace A010078.P11642252801322834935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231551 (Nat.xor n (2 * n + 1))

end

end A010078.P11642252801322834935

namespace A010078

/-- `A231551(xor(n, 2*n+1))` -/
def P11642252801322834935.Spec : Prop :=
  ∀ n, P11642252801322834935.a n = A010078 (n + 1)

end A010078

/-!
# A010079: Coordination sequence for net formed by holes in D_4 lattice.

The programs for A010079, the canonical program `A010079.P3693719673228573302` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010079 has offset 0).

The definition of A010079 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A010079.P3693719673228573302

`ogf((1+14x+71x^2+124x^3+63x^4-2x^5+25x^6-8x^7)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010079

/-- `ogf((1+14x+71x^2+124x^3+63x^4-2x^5+25x^6-8x^7)/(1-2x-x^2+4x^3-x^4-2x^5+x^6))` -/
def P3693719673228573302.Spec : Prop :=
  ∀ n, P3693719673228573302.a n = A010079 n

theorem P3693719673228573302.correct : P3693719673228573302.Spec := by
  intro n
  simp only [A010079]

end A010079

/-!
# A010081: Weight distribution of extended Hamming code of length 32 (or 3rd-order Reed-Muller code).

The programs for A010081, there is no canonical definition to state claims against.
-/

/-! ## A010081.P7836684328344252803

`A340312(2*n+36)`
-/

namespace A010081.P7836684328344252803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340312 (2 * n + 36)

end

end A010081.P7836684328344252803

/-! ## A010081.P3798811105852457575

`A010086(2*n)+A010086(A004280(n+1))`
-/

namespace A010081.P3798811105852457575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010086 (2 * n) + A010086 (A004280 (n + 1)).toNat

end

end A010081.P3798811105852457575

/-! ## A010081.P2954077682011828091

`A010091(n)+A010086(A004280(n+1))`
-/

namespace A010081.P2954077682011828091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010091 n + A010086 (A004280 (n + 1)).toNat

end

end A010081.P2954077682011828091

/-!
# A010082: Weight distribution of extended Hamming code of length 64.

The programs for A010082, there is no canonical definition to state claims against.
-/

/-! ## A010082.P14576476804072632706

`A340312(A144396(n+4)+60)`
-/

namespace A010082.P14576476804072632706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340312 (A144396 (n + 4) + 60).toNat

end

end A010082.P14576476804072632706

/-! ## A010082.P10525270366228543836

`A010087(2*n)+A010087(A004280(n+1))`
-/

namespace A010082.P10525270366228543836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010087 (2 * n) + A010087 (A004280 (n + 1)).toNat

end

end A010082.P10525270366228543836

/-! ## A010082.P4408046537043438036

`A010092(n)+A010087(A004280(n+1))`
-/

namespace A010082.P4408046537043438036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010092 n + A010087 (A004280 (n + 1)).toNat

end

end A010082.P4408046537043438036

/-!
# A010084: Weight distribution of extended Hamming code of length 256.

The programs for A010084, there is no canonical definition to state claims against.
-/

/-! ## A010084.P1072584554359504475

`A010095(n)+A010089(A004280(n+1))`
-/

namespace A010084.P1072584554359504475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010095 n + A010089 (A004280 (n + 1)).toNat

end

end A010084.P1072584554359504475

/-!
# A010085: Weight distribution of [15,11,3] Hamming code of length 15 and minimal distance 3.

The programs for A010085, there is no canonical definition to state claims against.
-/

/-! ## A010085.P2941701097565895643

`A340030(A043663(n+1))`
-/

namespace A010085.P2941701097565895643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340030 (A043663 (n + 1)).toNat

end

end A010085.P2941701097565895643

/-!
# A010086: Weight distribution of d=3 Hamming code of length 31.

The programs for A010086, there is no canonical definition to state claims against.
-/

/-! ## A010086.P8359274399648134805

`A340030(A242474(n+1)+30)`
-/

namespace A010086.P8359274399648134805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340030 (A242474 (n + 1) + 30).toNat

end

end A010086.P8359274399648134805

/-! ## A010086.P5924568410934738066

`A340030(A077168(n)+30)`
-/

namespace A010086.P5924568410934738066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340030 (A077168 n + 30).toNat

end

end A010086.P5924568410934738066

/-!
# A010087: Weight distribution of d=3 Hamming code of length 63.

The programs for A010087, there is no canonical definition to state claims against.
-/

/-! ## A010087.P2229422093935824624

`A340030(A077168(n)+62)`
-/

namespace A010087.P2229422093935824624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340030 (A077168 n + 62).toNat

end

end A010087.P2229422093935824624

/-!
# A010088: Weight distribution of d=3 Hamming code of length 127.

The programs for A010088, there is no canonical definition to state claims against.
-/

/-! ## A010088.P16956300331833116016

`A052410(A349007(n+1))*A363881(n)`
-/

namespace A010088.P16956300331833116016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A349007 (n + 1)).toNat * A363881 n

end

end A010088.P16956300331833116016

/-!
# A010091: Weight distribution of d=4 Hamming code of length 31.

The programs for A010091, there is no canonical definition to state claims against.
-/

/-! ## A010091.P10887595936143424023

`A010086(2*n)`
-/

namespace A010091.P10887595936143424023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010086 (2 * n)

end

end A010091.P10887595936143424023

/-! ## A010091.P3277405359289983579

`A340030(2*n+31)`
-/

namespace A010091.P3277405359289983579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340030 (2 * n + 31)

end

end A010091.P3277405359289983579

/-!
# A010092: Weight distribution of d=4 Hamming code of length 63.

The programs for A010092, there is no canonical definition to state claims against.
-/

/-! ## A010092.P7307576600560200103

`A010087(2*n)`
-/

namespace A010092.P7307576600560200103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010087 (2 * n)

end

end A010092.P7307576600560200103

/-! ## A010092.P4433323573089942589

`A340030(A005408(n+31))`
-/

namespace A010092.P4433323573089942589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340030 (A005408 (n + 31)).toNat

end

end A010092.P4433323573089942589

/-! ## A010092.P17163233846032501451

`A010087(A004277(n))+A000007(n)`
-/

namespace A010092.P17163233846032501451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010087 (A004277 n).toNat + A000007 n

end

end A010092.P17163233846032501451

/-!
# A010093: Weight distribution of d=4 Hamming code of length 127.

The programs for A010093, there is no canonical definition to state claims against.
-/

/-! ## A010093.P3253111856345843324

`A010088(2*n)`
-/

namespace A010093.P3253111856345843324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010088 (2 * n)

end

end A010093.P3253111856345843324

/-!
# A010094: Triangle of Euler-Bernoulli or Entringer numbers.

The programs for A010094, the canonical program `A010094.P10692849707894767376` is in `Seq.B003.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010094 has offset 1).

The definition of A010094 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3081 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A010094.P15279735252575859377

`A008282(∑[char[∑[n]]]²-n)`
-/

namespace A010094.P15279735252575859377
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008282 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 - n)

end

end A010094.P15279735252575859377

namespace A010094

/-- `A008282(∑[char[∑[n]]]²-n)` -/
def P15279735252575859377.Spec : Prop :=
  ∀ n, P15279735252575859377.a n = A010094 (n + 1)

end A010094

/-! ## A010094.P4060740700280135786

`A064192(A064578(1+n))`
-/

namespace A010094.P4060740700280135786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064192 (A064578 (1 + n)).toNat

end

end A010094.P4060740700280135786

namespace A010094

/-- `A064192(A064578(1+n))` -/
def P4060740700280135786.Spec : Prop :=
  ∀ n, P4060740700280135786.a n = A010094 (n + 1)

end A010094

/-! ## A010094.P10692849707894767376

`A008281(A099375(n)+1+n)`

The canonical program, it is in `Seq.B003.C000`.
-/

namespace A010094

/-- `A008281(A099375(n)+1+n)` -/
def P10692849707894767376.Spec : Prop :=
  ∀ n, P10692849707894767376.a n = A010094 (n + 1)

theorem P10692849707894767376.correct : P10692849707894767376.Spec := by
  intro n
  simp only [A010094, Nat.add_sub_cancel]

end A010094

/-! ## A010094.P15530427666235735125

`A167383(A143129(n+1))`
-/

namespace A010094.P15530427666235735125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167383 (A143129 (n + 1)).toNat

end

end A010094.P15530427666235735125

namespace A010094

/-- `A167383(A143129(n+1))` -/
def P15530427666235735125.Spec : Prop :=
  ∀ n, P15530427666235735125.a n = A010094 (n + 1)

end A010094

/-!
# A010095: Weight distribution of d=4 Hamming code of length 255.

The programs for A010095, there is no canonical definition to state claims against.
-/

/-! ## A010095.P4571659965924992571

`A010089(2*n)`
-/

namespace A010095.P4571659965924992571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010089 (2 * n)

end

end A010095.P4571659965924992571

/-!
# A010096: log2*(n) (version 1): number of times floor(log_2(x)) is used in floor(log_2(floor(log_2(...(floor(log_2(n)))...)))) = 0.

The programs for A010096, there is no canonical definition to state claims against.
-/

/-! ## A010096.P2050403422989630177

`A001069(n+1)+1`
-/

namespace A010096.P2050403422989630177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001069 (n + 1) + 1

end

end A010096.P2050403422989630177

/-!
# A010097: Prefix (or Levenshtein) codes for natural numbers.

The programs for A010097, there is no canonical definition to state claims against.
-/

/-! ## A010097.P14539258953878409249

`record[A326108(n+1)%A322851(n)]`
-/

namespace A010097.P14539258953878409249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A326108 (n + 1)) (A322851 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A010097.P14539258953878409249

/-! ## A010097.P12827118678244604364

`eq[2, A229895(A103889(3*n+5))]`
-/

namespace A010097.P12827118678244604364
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229895 (A103889 (3 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010097.P12827118678244604364

/-! ## A010097.P6806031850032514554

`eq[2, A229895(A114112(3*n+5))]`
-/

namespace A010097.P6806031850032514554
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229895 (A114112 (3 * n + 5)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A010097.P6806031850032514554

/-! ## A010097.P11014417189976906206

`eq[A131818(A131818(n+1)), A222210(n)]`
-/

namespace A010097.P11014417189976906206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131818 (A131818 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222210 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A010097.P11014417189976906206

/-!
# A010098: a(n) = a(n-1)*a(n-2) with a(0)=1, a(1)=3.

The programs for A010098, the canonical program `A010098.P6725421239295073081` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010098 has offset 0).

The definition of A010098 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(n-2)` (program `A010098.P6725421239295073081`, by `A010098.P6725421239295073081.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010098.P6725421239295073081

`a(n-1)*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010098

/-- `a(n-1)*a(n-2)` -/
def P6725421239295073081.Spec : Prop :=
  ∀ n, (P6725421239295073081.a n : ℤ) = A010098 n

theorem P6725421239295073081.correct : P6725421239295073081.Spec := by
  intro n
  simp only [A010098]

end A010098

/-! ## A010098.P15088876089200633899

`3^A000045(n)`
-/

namespace A010098.P15088876089200633899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (A000045 n : ℤ)

end

end A010098.P15088876089200633899

namespace A010098

/-- `3^A000045(n)` -/
def P15088876089200633899.Spec : Prop :=
  ∀ n, P15088876089200633899.a n = (A010098 n : ℚ)

end A010098

/-!
# A010099: a(n) = a(n-1)*a(n-2) with a(0)=1, a(1)=4.

The programs for A010099, the canonical program `A010099.P14065874260573592647` is in `Seq.B000.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A010099 has offset 0).

The definition of A010099 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(n-2)` (program `A010099.P14065874260573592647`, by `A010099.P14065874260573592647.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A010099.P14065874260573592647

`a(n-1)*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C002`.
-/

namespace A010099

/-- `a(n-1)*a(n-2)` -/
def P14065874260573592647.Spec : Prop :=
  ∀ n, (P14065874260573592647.a n : ℤ) = A010099 n

theorem P14065874260573592647.correct : P14065874260573592647.Spec := by
  intro n
  simp only [A010099]

end A010099

/-! ## A010099.P7667931327129193565

`4^A000045(n)`
-/

namespace A010099.P7667931327129193565
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 : ℚ) ^ (A000045 n : ℤ)

end

end A010099.P7667931327129193565

namespace A010099

/-- `4^A000045(n)` -/
def P7667931327129193565.Spec : Prop :=
  ∀ n, P7667931327129193565.a n = (A010099 n : ℚ)

end A010099

