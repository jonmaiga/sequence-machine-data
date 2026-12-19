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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C052
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C006
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A130503: a(n) = denominator of the sum of reciprocals of those positive integers which are <= n and are not among the first (n-1) terms of A130502.

The programs for A130503, there is no canonical definition to state claims against.
-/

/-! ## A130503.P5443161655081001170

`A002805(n+1)/A072436(A163590(n+1))`
-/

namespace A130503.P5443161655081001170
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002805 (n + 1) : ℚ) / (A072436 (A163590 (n + 1)).toNat : ℚ)

end

end A130503.P5443161655081001170

/-! ## A130503.P6932438645362744146

`A028264(n)*A072438(A002805(n+1)/A028264(n))`
-/

namespace A130503.P6932438645362744146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028264 n * A072438 (SequenceMachineLib.roundAway ((A002805 (n + 1) : ℚ) / (A028264 n : ℚ))).toNat

end

end A130503.P6932438645362744146

/-! ## A130503.P3377366911776297207

`gcd(A000203(∏[4-2/(n+1)]/2), A002805(n+1))`
-/

namespace A130503.P3377366911776297207
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (SequenceMachineLib.roundAway ((∏ j ∈ Finset.range (n + 1), f1 j) / 2)).toNat) (A002805 (n + 1))

end

end A130503.P3377366911776297207

/-! ## A130503.P11718872558646861722

`lcm(A028264(n), A072438(A002805(n+1)))`
-/

namespace A130503.P11718872558646861722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A028264 n) (A072438 (A002805 (n + 1)).toNat)

end

end A130503.P11718872558646861722

/-! ## A130503.P10614103113933602685

`lcm(A131791(n), A284253(A002805(n+1)))`
-/

namespace A130503.P10614103113933602685
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A131791 n) (A284253 (A002805 (n + 1)).toNat)

end

end A130503.P10614103113933602685

/-!
# A130504: Number of k for which T(n) + T(k) is prime, with 0<=k<=n and triangular number T(n)=n(n+1)/2.

The programs for A130504, there is no canonical definition to state claims against.
-/

/-! ## A130504.P17220483994121273892

`A324115(A077168(n)+A000720(n+1))`
-/

namespace A130504.P17220483994121273892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324115 (A077168 n + A000720 (n + 1)).toNat

end

end A130504.P17220483994121273892

/-! ## A130504.P12022799064723657100

`A237593(A224073(n))%A305973(n+1)`
-/

namespace A130504.P12022799064723657100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A237593 (A224073 n).toNat) (A305973 (n + 1))

end

end A130504.P12022799064723657100

/-! ## A130504.P7744284122871501552

`A057554(n+1)+A000035(A002843(n+3))`
-/

namespace A130504.P7744284122871501552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057554 (n + 1) + A000035 (A002843 (n + 3)).toNat

end

end A130504.P7744284122871501552

/-! ## A130504.P6937610144758828611

`A101296(2*n+1)-A335449(A016969(n))`
-/

namespace A130504.P6937610144758828611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101296 (2 * n + 1) - A335449 (A016969 n).toNat

end

end A130504.P6937610144758828611

/-!
# A130505: a(n) = 3*a(n-1) if n is odd, otherwise 6*a(n-1).

The programs for A130505, the canonical program `A130505.P10593945286097140961` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130505 has offset 0).

The definition of A130505 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130505.P15591281892863481106

`ogf((1+3x)/(1-18x^2))`
-/

namespace A130505.P15591281892863481106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, 0, -18] n

end

end A130505.P15591281892863481106

namespace A130505

/-- `ogf((1+3x)/(1-18x^2))` -/
def P15591281892863481106.Spec : Prop :=
  ∀ n, P15591281892863481106.a n = A130505 n

/-- Found by the tactic `generating_function`. -/
theorem P15591281892863481106.correct : P15591281892863481106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130505, Nat.add_sub_cancel, A130505.P15591281892863481106.a, A130505.P10593945286097140961.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130505

/-! ## A130505.P10593945286097140961

`18*a(n-2)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130505

/-- `18*a(n-2)` -/
def P10593945286097140961.Spec : Prop :=
  ∀ n, (P10593945286097140961.a n : ℤ) = A130505 n

theorem P10593945286097140961.correct : P10593945286097140961.Spec := by
  intro n
  simp only [A130505]

end A130505

/-! ## A130505.P6906693783731626827

`∏[gcd(6, floor(3/acot(n)))]`
-/

namespace A130505.P6906693783731626827
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P6906693783731626827

namespace A130505

/-- `∏[gcd(6, floor(3/acot(n)))]` -/
def P6906693783731626827.Spec : Prop :=
  ∀ n, (P6906693783731626827.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P9924801951561607225

`record[6*3*T(n-1,k-1)]` with `a(0)=1, a(1)=3`
-/

namespace A130505.P9924801951561607225
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  6 * (3 * SequenceMachineLib.triUpLeft f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130505.P9924801951561607225

namespace A130505

/-- `record[6*3*T(n-1,k-1)]` -/
def P9924801951561607225.Spec : Prop :=
  ∀ n, (P9924801951561607225.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P18078646750857492080

`∏[9-a(n-1)]` with `a(0)=1, a(1)=3`
-/

namespace A130505.P18078646750857492080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  9 - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P18078646750857492080

namespace A130505

/-- `∏[9-a(n-1)]` -/
def P18078646750857492080.Spec : Prop :=
  ∀ n, P18078646750857492080.a n = A130505 n

end A130505

/-! ## A130505.P1198023862768660302

`record[3*6*T(n-1,k)]` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A130505.P1198023862768660302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3] fun n f1 =>
  3 * (6 * SequenceMachineLib.triUp f1 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130505.P1198023862768660302

namespace A130505

/-- `record[3*6*T(n-1,k)]` -/
def P1198023862768660302.Spec : Prop :=
  ∀ n, (P1198023862768660302.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P6017303187685476280

`2^floor(n/2)*3^n`
-/

namespace A130505.P6017303187685476280
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ) * (3 ^ n : ℚ)

end

end A130505.P6017303187685476280

namespace A130505

/-- `2^floor(n/2)*3^n` -/
def P6017303187685476280.Spec : Prop :=
  ∀ n, P6017303187685476280.a n = (A130505 n : ℚ)

end A130505

/-! ## A130505.P92291517655254278

`lcm(2^floor(n/2), 3^n)`
-/

namespace A130505.P92291517655254278
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))) (3 ^ n : ℤ)

end

end A130505.P92291517655254278

namespace A130505

/-- `lcm(2^floor(n/2), 3^n)` -/
def P92291517655254278.Spec : Prop :=
  ∀ n, (P92291517655254278.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P10250555521812700336

`∏[(∏[n%2+2]/2)%15]`
-/

namespace A130505.P10250555521812700336
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2 + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℚ) / 2)) 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P10250555521812700336

namespace A130505

/-- `∏[(∏[n%2+2]/2)%15]` -/
def P10250555521812700336.Spec : Prop :=
  ∀ n, P10250555521812700336.a n = A130505 n

end A130505

/-! ## A130505.P14573767180044422468

`∏[(∏[4-gcd(2, n)]/2)%15]`
-/

namespace A130505.P14573767180044422468
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - (Nat.gcd 2 n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2)) 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P14573767180044422468

namespace A130505

/-- `∏[(∏[4-gcd(2, n)]/2)%15]` -/
def P14573767180044422468.Spec : Prop :=
  ∀ n, P14573767180044422468.a n = A130505 n

end A130505

/-! ## A130505.P15769778714942657074

`∏[(∏[3-and(1, n-1)]/2)%15]`
-/

namespace A130505.P15769778714942657074
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.land 1 ((n : ℤ) - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (SequenceMachineLib.roundAway (((∏ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2)) 15

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P15769778714942657074

namespace A130505

/-- `∏[(∏[3-and(1, n-1)]/2)%15]` -/
def P15769778714942657074.Spec : Prop :=
  ∀ n, P15769778714942657074.a n = A130505 n

end A130505

/-! ## A130505.P1360248965931535511

`a(n-1)/(1/2-a(n-2)/a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A130505.P1360248965931535511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2 - a (n - 2) / a (n - 1))

end

end A130505.P1360248965931535511

namespace A130505

/-- `a(n-1)/(1/2-a(n-2)/a(n-1))` -/
def P1360248965931535511.Spec : Prop :=
  ∀ n, P1360248965931535511.a n = (A130505 n : ℚ)

end A130505

/-! ## A130505.P9214161578796941265

`∏[dr(A003945(n))]`
-/

namespace A130505.P9214161578796941265
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A003945 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P9214161578796941265

namespace A130505

/-- `∏[dr(A003945(n))]` -/
def P9214161578796941265.Spec : Prop :=
  ∀ n, (P9214161578796941265.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P12444975063765816727

`∏[dr(A261582(n))]`
-/

namespace A130505.P12444975063765816727
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A261582 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P12444975063765816727

namespace A130505

/-- `∏[dr(A261582(n))]` -/
def P12444975063765816727.Spec : Prop :=
  ∀ n, (P12444975063765816727.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P6307924258753037900

`∏[gcd(6, A008486(n))]`
-/

namespace A130505.P6307924258753037900
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A008486 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P6307924258753037900

namespace A130505

/-- `∏[gcd(6, A008486(n))]` -/
def P6307924258753037900.Spec : Prop :=
  ∀ n, (P6307924258753037900.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P17060108354068022467

`∏[dr(A123007(n+1))]`
-/

namespace A130505.P17060108354068022467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A123007 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P17060108354068022467

namespace A130505

/-- `∏[dr(A123007(n+1))]` -/
def P17060108354068022467.Spec : Prop :=
  ∀ n, (P17060108354068022467.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P5902037781171166185

`∏[dr(A024741(n+2))]`
-/

namespace A130505.P5902037781171166185
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A024741 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P5902037781171166185

namespace A130505

/-- `∏[dr(A024741(n+2))]` -/
def P5902037781171166185.Spec : Prop :=
  ∀ n, (P5902037781171166185.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P3221895648607967535

`∏[dr(A024961(n+2))]`
-/

namespace A130505.P3221895648607967535
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A024961 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P3221895648607967535

namespace A130505

/-- `∏[dr(A024961(n+2))]` -/
def P3221895648607967535.Spec : Prop :=
  ∀ n, (P3221895648607967535.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P1026853656186024460

`∏[dr(A122391(n+2))]`
-/

namespace A130505.P1026853656186024460
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A122391 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P1026853656186024460

namespace A130505

/-- `∏[dr(A122391(n+2))]` -/
def P1026853656186024460.Spec : Prop :=
  ∀ n, (P1026853656186024460.a n : ℤ) = A130505 n

end A130505

/-! ## A130505.P8778708041466497832

`∏[dr(A074323(2*n))]`
-/

namespace A130505.P8778708041466497832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A074323 (2 * n))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A130505.P8778708041466497832

namespace A130505

/-- `∏[dr(A074323(2*n))]` -/
def P8778708041466497832.Spec : Prop :=
  ∀ n, (P8778708041466497832.a n : ℤ) = A130505 n

end A130505

/-!
# A130507: First differences of A130845.

The programs for A130507, the canonical program `A130507.P17706666904205426329` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130507 has offset 0).

The definition of A130507 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130507.P17706666904205426329

`ogf((x^2+x^3+x^4+x^5+x^6)/(1+x+x^2+x^3-x^4-x^5-x^6-x^7))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130507

/-- `ogf((x^2+x^3+x^4+x^5+x^6)/(1+x+x^2+x^3-x^4-x^5-x^6-x^7))` -/
def P17706666904205426329.Spec : Prop :=
  ∀ n, P17706666904205426329.a n = A130507 n

theorem P17706666904205426329.correct : P17706666904205426329.Spec := by
  intro n
  simp only [A130507]

end A130507

/-! ## A130507.P7260736347098327518

`Δ[floor(n/gcd(4, gcd(4, n)-n))]`
-/

namespace A130507.P7260736347098327518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (Int.gcd 4 ((Nat.gcd 4 n : ℤ) - (n : ℤ)) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130507.P7260736347098327518

namespace A130507

/-- `Δ[floor(n/gcd(4, gcd(4, n)-n))]` -/
def P7260736347098327518.Spec : Prop :=
  ∀ n, P7260736347098327518.a n = A130507 n

end A130507

/-! ## A130507.P16568283060848205884

`Δ[floor(lcm(n, ∑[n])/lcm(4, n+1))]`
-/

namespace A130507.P16568283060848205884
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lcm n (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ) / (Nat.lcm 4 (n + 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130507.P16568283060848205884

namespace A130507

/-- `Δ[floor(lcm(n, ∑[n])/lcm(4, n+1))]` -/
def P16568283060848205884.Spec : Prop :=
  ∀ n, P16568283060848205884.a n = A130507 n

end A130507

/-! ## A130507.P8511451268128921011

`Δ[floor(Δ[floor(5*n/4)]*n/4)]`
-/

namespace A130507.P8511451268128921011
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊5 * ((n : ℚ) / 4)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f2 (n + 1) - f2 n : ℚ) * ((n : ℚ) / 4)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130507.P8511451268128921011

namespace A130507

/-- `Δ[floor(Δ[floor(5*n/4)]*n/4)]` -/
def P8511451268128921011.Spec : Prop :=
  ∀ n, P8511451268128921011.a n = A130507 n

end A130507

/-! ## A130507.P5000217805204065193

`A130717(n-1)+a(n-1)` with `a(0)=0`
-/

namespace A130507.P5000217805204065193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A130717 (n - 1) + a (n - 1)

end

end A130507.P5000217805204065193

namespace A130507

/-- `A130717(n-1)+a(n-1)` -/
def P5000217805204065193.Spec : Prop :=
  ∀ n, P5000217805204065193.a n = A130507 n

end A130507

/-! ## A130507.P2112855206191931776

`A131358(A057353(n))`
-/

namespace A130507.P2112855206191931776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131358 (A057353 n).toNat

end

end A130507.P2112855206191931776

namespace A130507

/-- `A131358(A057353(n))` -/
def P2112855206191931776.Spec : Prop :=
  ∀ n, P2112855206191931776.a n = A130507 n

end A130507

/-! ## A130507.P128855883556930667

`A131730(n*A021913(n))`
-/

namespace A130507.P128855883556930667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131730 ((n : ℤ) * A021913 n).toNat

end

end A130507.P128855883556930667

namespace A130507

/-- `A131730(n*A021913(n))` -/
def P128855883556930667.Spec : Prop :=
  ∀ n, P128855883556930667.a n = A130507 n

end A130507

/-! ## A130507.P17976453409705833039

`(A004526(n)²-A011848(n))*A021913(n)`
-/

namespace A130507.P17976453409705833039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004526 n ^ 2 - A011848 n) * A021913 n

end

end A130507.P17976453409705833039

namespace A130507

/-- `(A004526(n)²-A011848(n))*A021913(n)` -/
def P17976453409705833039.Spec : Prop :=
  ∀ n, P17976453409705833039.a n = A130507 n

end A130507

/-! ## A130507.P16296429975980310676

`(A008624(n)-A110659(n))*A059169(n+1)`
-/

namespace A130507.P16296429975980310676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A008624 n - A110659 n) * A059169 (n + 1)

end

end A130507.P16296429975980310676

namespace A130507

/-- `(A008624(n)-A110659(n))*A059169(n+1)` -/
def P16296429975980310676.Spec : Prop :=
  ∀ n, P16296429975980310676.a n = A130507 n

end A130507

/-! ## A130507.P6899820121223928135

`A004526(A028242(n))²-A002620(A004526(n))`
-/

namespace A130507.P6899820121223928135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A028242 n).toNat ^ 2 - A002620 (A004526 n).toNat

end

end A130507.P6899820121223928135

namespace A130507

/-- `A004526(A028242(n))²-A002620(A004526(n))` -/
def P6899820121223928135.Spec : Prop :=
  ∀ n, P6899820121223928135.a n = A130507 n

end A130507

/-! ## A130507.P5209662246706291193

`A004652(A004526(n))-A004526(A110654(n))²`
-/

namespace A130507.P5209662246706291193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (A004526 n).toNat - A004526 (A110654 n).toNat ^ 2

end

end A130507.P5209662246706291193

namespace A130507

/-- `A004652(A004526(n))-A004526(A110654(n))²` -/
def P5209662246706291193.Spec : Prop :=
  ∀ n, P5209662246706291193.a n = A130507 n

end A130507

/-! ## A130507.P2836582701968241202

`(A004524(A004442(n))-A004524(n))*A059169(n+1)`
-/

namespace A130507.P2836582701968241202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004524 (A004442 n).toNat - A004524 n) * A059169 (n + 1)

end

end A130507.P2836582701968241202

namespace A130507

/-- `(A004524(A004442(n))-A004524(n))*A059169(n+1)` -/
def P2836582701968241202.Spec : Prop :=
  ∀ n, P2836582701968241202.a n = A130507 n

end A130507

/-! ## A130507.P17743523462532834096

`A130845(n+1)-A130845(n)`
-/

namespace A130507.P17743523462532834096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130845 (n + 1) - A130845 n

end

end A130507.P17743523462532834096

namespace A130507

/-- `A130845(n+1)-A130845(n)` -/
def P17743523462532834096.Spec : Prop :=
  ∀ n, P17743523462532834096.a n = A130507 n

/-- Found by the tactic `common_recurrence`. -/
theorem P17743523462532834096.correct : P17743523462532834096.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130507, Nat.add_sub_cancel, A130507.P17743523462532834096.a, A130507.P17706666904205426329.a, A130845, A130845.P3165615795484626881.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 15 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 15) [0, 0, 1, 1, 1, 1, 1] [1, 1, 1, 1, -1, -1, -1, -1] [1, 0, 0, 0, -2, 0, 0, 0, 1] [1, 1, 1, 1, -3, -3, -3, -3, 3, 3, 3, 3, -1, -1, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 15 - 1 = m + 14 by omega, show m + 15 - 2 = m + 13 by omega, show m + 15 - 3 = m + 12 by omega, show m + 15 - 4 = m + 11 by omega, show m + 15 - 5 = m + 10 by omega, show m + 15 - 6 = m + 9 by omega, show m + 15 - 7 = m + 8 by omega, show m + 15 - 8 = m + 7 by omega, show m + 15 - 9 = m + 6 by omega, show m + 15 - 10 = m + 5 by omega, show m + 15 - 11 = m + 4 by omega, show m + 15 - 12 = m + 3 by omega, show m + 15 - 13 = m + 2 by omega, show m + 15 - 14 = m + 1 by omega, show m + 15 - 15 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 9 - 8 = m + 1 by omega, show m + 1 < m + 9 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, show m + 10 - 8 = m + 2 by omega, show m + 2 < m + 10 by omega, show m + 11 - 4 = m + 7 by omega, show m + 7 < m + 11 by omega, show m + 11 - 8 = m + 3 by omega, show m + 3 < m + 11 by omega, show m + 12 - 4 = m + 8 by omega, show m + 8 < m + 12 by omega, show m + 12 - 8 = m + 4 by omega, show m + 4 < m + 12 by omega, show m + 13 - 4 = m + 9 by omega, show m + 9 < m + 13 by omega, show m + 13 - 8 = m + 5 by omega, show m + 5 < m + 13 by omega, show m + 14 - 4 = m + 10 by omega, show m + 10 < m + 14 by omega, show m + 14 - 8 = m + 6 by omega, show m + 6 < m + 14 by omega, show m + 15 - 4 = m + 11 by omega, show m + 11 < m + 15 by omega, show m + 15 - 8 = m + 7 by omega, show m + 7 < m + 15 by omega, show m + 16 - 4 = m + 12 by omega, show m + 12 < m + 16 by omega, show m + 16 - 8 = m + 8 by omega, show m + 8 < m + 16 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A130507

/-! ## A130507.P10074693238453832689

`(A026922(n+2)-A110659(n))*A059169(n+1)`
-/

namespace A130507.P10074693238453832689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A026922 (n + 2) - A110659 n) * A059169 (n + 1)

end

end A130507.P10074693238453832689

namespace A130507

/-- `(A026922(n+2)-A110659(n))*A059169(n+1)` -/
def P10074693238453832689.Spec : Prop :=
  ∀ n, P10074693238453832689.a n = A130507 n

end A130507

/-! ## A130507.P17765451351568482736

`A354856(n+2)-A354856(n+1)*A354856(n+2)`
-/

namespace A130507.P17765451351568482736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354856 (n + 2) - A354856 (n + 1) * A354856 (n + 2)

end

end A130507.P17765451351568482736

namespace A130507

/-- `A354856(n+2)-A354856(n+1)*A354856(n+2)` -/
def P17765451351568482736.Spec : Prop :=
  ∀ n, P17765451351568482736.a n = A130507 n

end A130507

/-! ## A130507.P10418618823232226399

`A307013(A272212(n))`
-/

namespace A130507.P10418618823232226399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307013 (A272212 n).toNat

end

end A130507.P10418618823232226399

namespace A130507

/-- `A307013(A272212(n))` -/
def P10418618823232226399.Spec : Prop :=
  ∀ n, P10418618823232226399.a n = A130507 n

end A130507

/-! ## A130507.P12633246213592509857

`A307012(A296805(n+1))`
-/

namespace A130507.P12633246213592509857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307012 (A296805 (n + 1)).toNat

end

end A130507.P12633246213592509857

namespace A130507

/-- `A307012(A296805(n+1))` -/
def P12633246213592509857.Spec : Prop :=
  ∀ n, P12633246213592509857.a n = A130507 n

end A130507

/-!
# A130508: a(1)=2. a(2)=3. a(3)=1. a(n+3) = 3 + a(n), for all positive integers n.

The programs for A130508, the canonical program `A130508.P1823387939666244129` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130508 has offset 1).

The definition of A130508 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130508.P6860131761758429244

`ogf((2+x-2x^2+2x^3)/(1-x-x^3+x^4))`
-/

namespace A130508.P6860131761758429244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, -2, 2] [1, -1, 0, -1, 1] n

end

end A130508.P6860131761758429244

namespace A130508

/-- `ogf((2+x-2x^2+2x^3)/(1-x-x^3+x^4))` -/
def P6860131761758429244.Spec : Prop :=
  ∀ n, P6860131761758429244.a n = A130508 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6860131761758429244.correct : P6860131761758429244.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130508, Nat.add_sub_cancel, A130508.P6860131761758429244.a, A130508.P1823387939666244129.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130508

/-! ## A130508.P3028816359449977458

`n+1-2*cos(2*(n+1)*π/3)`
-/

namespace A130508.P3028816359449977458
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) - 2 * Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3)

end

end A130508.P3028816359449977458

namespace A130508

/-- `n+1-2*cos(2*(n+1)*π/3)` -/
def P3028816359449977458.Spec : Prop :=
  ∀ n, P3028816359449977458.a n = (A130508 (n + 1) : ℝ)

end A130508

/-! ## A130508.P1823387939666244129

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=2, a(1)=3, a(2)=1, a(3)=5`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130508

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P1823387939666244129.Spec : Prop :=
  ∀ n, P1823387939666244129.a n = A130508 (n + 1)

theorem P1823387939666244129.correct : P1823387939666244129.Spec := by
  intro n
  simp only [A130508, Nat.add_sub_cancel]

end A130508

/-! ## A130508.P9828839425503029284

`Δ[n%3+∑[n]]`
-/

namespace A130508.P9828839425503029284
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A130508.P9828839425503029284

namespace A130508

/-- `Δ[n%3+∑[n]]` -/
def P9828839425503029284.Spec : Prop :=
  ∀ n, P9828839425503029284.a n = A130508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P9828839425503029284.correct : P9828839425503029284.Spec := by
  sequence_tactic Tactics.keepers_merged [A130508] [A130508.P9828839425503029284.f2, A130508.P9828839425503029284.f1, A130508.P9828839425503029284.a, A130508.P1823387939666244129.a] []

end A130508

/-! ## A130508.P17333274131366266831

`3+a(n-3)` with `a(0)=2, a(1)=3, a(2)=1`
-/

namespace A130508.P17333274131366266831
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  3 + a (n - 3)

end

end A130508.P17333274131366266831

namespace A130508

/-- `3+a(n-3)` -/
def P17333274131366266831.Spec : Prop :=
  ∀ n, (P17333274131366266831.a n : ℤ) = A130508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17333274131366266831.correct : P17333274131366266831.Spec := by
  sequence_tactic Tactics.keepers_merged [A130508] [A130508.P17333274131366266831.a, A130508.P1823387939666244129.a] []

end A130508

/-! ## A130508.P6857866624459346081

`∑[floor(a(n-3))]` with `a(0)=2, a(1)=1, a(2)=-2, a(3)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A130508.P6857866624459346081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, -2, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130508.P6857866624459346081

namespace A130508

/-- `∑[floor(a(n-3))]` -/
def P6857866624459346081.Spec : Prop :=
  ∀ n, P6857866624459346081.a n = A130508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6857866624459346081.correct : P6857866624459346081.Spec := by
  sequence_tactic Tactics.keepers_merged [A130508] [A130508.P6857866624459346081.f1, A130508.P6857866624459346081.a, A130508.P1823387939666244129.a] []

end A130508

/-! ## A130508.P5055349235090622612

`3-floor(-a(n-3))` with `a(0)=2, a(1)=3, a(2)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A130508.P5055349235090622612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  3 - (-a (n - 3))

end

end A130508.P5055349235090622612

namespace A130508

/-- `3-floor(-a(n-3))` -/
def P5055349235090622612.Spec : Prop :=
  ∀ n, P5055349235090622612.a n = A130508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5055349235090622612.correct : P5055349235090622612.Spec := by
  sequence_tactic Tactics.keepers_merged [A130508] [A130508.P5055349235090622612.a, A130508.P1823387939666244129.a] []

end A130508

/-! ## A130508.P12469277390622533030

`3-ceil(-a(n-3))` with `a(0)=2, a(1)=3, a(2)=1`

`ceil` is left out, it is the identity on integers.
-/

namespace A130508.P12469277390622533030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  3 - (-a (n - 3))

end

end A130508.P12469277390622533030

namespace A130508

/-- `3-ceil(-a(n-3))` -/
def P12469277390622533030.Spec : Prop :=
  ∀ n, P12469277390622533030.a n = A130508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12469277390622533030.correct : P12469277390622533030.Spec := by
  sequence_tactic Tactics.keepers_merged [A130508] [A130508.P12469277390622533030.a, A130508.P1823387939666244129.a] []

end A130508

/-! ## A130508.P17022528031377615784

`3-round(-a(n-3))` with `a(0)=2, a(1)=3, a(2)=1`

`round` is left out, it is the identity on integers.
-/

namespace A130508.P17022528031377615784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3, 1] fun n a =>
  3 - (-a (n - 3))

end

end A130508.P17022528031377615784

namespace A130508

/-- `3-round(-a(n-3))` -/
def P17022528031377615784.Spec : Prop :=
  ∀ n, P17022528031377615784.a n = A130508 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17022528031377615784.correct : P17022528031377615784.Spec := by
  sequence_tactic Tactics.keepers_merged [A130508] [A130508.P17022528031377615784.a, A130508.P1823387939666244129.a] []

end A130508

/-! ## A130508.P5587278603341993857

`∑[2-4/a(n-1)]` with `a(0)=2, a(1)=1`
-/

namespace A130508.P5587278603341993857
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  2 - 4 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130508.P5587278603341993857

namespace A130508

/-- `∑[2-4/a(n-1)]` -/
def P5587278603341993857.Spec : Prop :=
  ∀ n, P5587278603341993857.a n = (A130508 (n + 1) : ℚ)

end A130508

/-! ## A130508.P15726233652997543554

`n+2-C(gcd(3, n+1), 2)`
-/

namespace A130508.P15726233652997543554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (Nat.choose (Nat.gcd 3 (n + 1)) 2 : ℤ)

end

end A130508.P15726233652997543554

namespace A130508

/-- `n+2-C(gcd(3, n+1), 2)` -/
def P15726233652997543554.Spec : Prop :=
  ∀ n, P15726233652997543554.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P9252620766798080507

`n+3-runs[or(n, n-1)]²`
-/

namespace A130508.P9252620766798080507
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) ^ 2 : ℕ) : ℤ)

end

end A130508.P9252620766798080507

namespace A130508

/-- `n+3-runs[or(n, n-1)]²` -/
def P9252620766798080507.Spec : Prop :=
  ∀ n, P9252620766798080507.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P10672534636832728733

`3*(n+1)²%3+n-1`
-/

namespace A130508.P10672534636832728733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((3 * ((n + 1) ^ 2 % 3) : ℕ) : ℤ) + ((n : ℤ) - 1)

end

end A130508.P10672534636832728733

namespace A130508

/-- `3*(n+1)²%3+n-1` -/
def P10672534636832728733.Spec : Prop :=
  ∀ n, P10672534636832728733.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P4469640770858054931

`n+2-val(dr((n+3)^3), 2)`
-/

namespace A130508.P4469640770858054931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (SequenceMachineLib.valuation (SequenceMachineLib.digitalRoot ((n + 3) ^ 3 : ℤ)) 2 : ℤ)

end

end A130508.P4469640770858054931

namespace A130508

/-- `n+2-val(dr((n+3)^3), 2)` -/
def P4469640770858054931.Spec : Prop :=
  ∀ n, P4469640770858054931.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P9605120315533226711

`n+3-gcd(4, dr((n+3)^3))`
-/

namespace A130508.P9605120315533226711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (Nat.gcd 4 (SequenceMachineLib.digitalRoot ((n + 3) ^ 3 : ℤ)) : ℤ)

end

end A130508.P9605120315533226711

namespace A130508

/-- `n+3-gcd(4, dr((n+3)^3))` -/
def P9605120315533226711.Spec : Prop :=
  ∀ n, P9605120315533226711.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P17523550120471250685

`n+3-and(5, dr(3*(n+3)))`
-/

namespace A130508.P17523550120471250685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (Nat.land 5 (SequenceMachineLib.digitalRoot (3 * (n + 3) : ℤ)) : ℤ)

end

end A130508.P17523550120471250685

namespace A130508

/-- `n+3-and(5, dr(3*(n+3)))` -/
def P17523550120471250685.Spec : Prop :=
  ∀ n, P17523550120471250685.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P11862323806071663514

`n+2-C(3, dr((n+2)^3))`
-/

namespace A130508.P11862323806071663514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - (Nat.choose 3 (SequenceMachineLib.digitalRoot ((n + 2) ^ 3 : ℤ)) : ℤ)

end

end A130508.P11862323806071663514

namespace A130508

/-- `n+2-C(3, dr((n+2)^3))` -/
def P11862323806071663514.Spec : Prop :=
  ∀ n, P11862323806071663514.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P7668920382157219928

`dr(4^dr((n+1)²))+n-2`
-/

namespace A130508.P7668920382157219928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.digitalRoot (4 ^ SequenceMachineLib.digitalRoot ((n + 1) ^ 2 : ℤ) : ℤ) : ℤ) + ((n : ℤ) - 2)

end

end A130508.P7668920382157219928

namespace A130508

/-- `dr(4^dr((n+1)²))+n-2` -/
def P7668920382157219928.Spec : Prop :=
  ∀ n, P7668920382157219928.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P17765656458222824288

`n+3-dr(∑[n]+(1-n)²)`
-/

namespace A130508.P17765656458222824288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (SequenceMachineLib.digitalRoot (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (1 - (n : ℤ)) ^ 2) : ℤ)

end

end A130508.P17765656458222824288

namespace A130508

/-- `n+3-dr(∑[n]+(1-n)²)` -/
def P17765656458222824288.Spec : Prop :=
  ∀ n, P17765656458222824288.a n = A130508 (n + 1)

end A130508

/-! ## A130508.P5011627415846913999

`n+3-runs[and(2*n, -n)]²`
-/

namespace A130508.P5011627415846913999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n : ℤ) (-(n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 3 : ℤ) - (((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n) ^ 2 : ℕ) : ℤ)

end

end A130508.P5011627415846913999

namespace A130508

/-- `n+3-runs[and(2*n, -n)]²` -/
def P5011627415846913999.Spec : Prop :=
  ∀ n, P5011627415846913999.a n = A130508 (n + 1)

end A130508

/-!
# A130509: a(1)=3, a(2)=1, a(3)=2, a(n+3) = 3 + a(n), for all positive integers n.

The programs for A130509, the canonical program `A130509.P5651380681434820859` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130509 has offset 1).

The definition of A130509 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130509.P5085565339584038143

`ogf((3-2x+x^2+x^3)/(1-x-x^3+x^4))`
-/

namespace A130509.P5085565339584038143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -2, 1, 1] [1, -1, 0, -1, 1] n

end

end A130509.P5085565339584038143

namespace A130509

/-- `ogf((3-2x+x^2+x^3)/(1-x-x^3+x^4))` -/
def P5085565339584038143.Spec : Prop :=
  ∀ n, P5085565339584038143.a n = A130509 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P5085565339584038143.correct : P5085565339584038143.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130509, Nat.add_sub_cancel, A130509.P5085565339584038143.a, A130509.P5651380681434820859.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130509

/-! ## A130509.P5651380681434820859

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=3, a(1)=1, a(2)=2, a(3)=6`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130509

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P5651380681434820859.Spec : Prop :=
  ∀ n, P5651380681434820859.a n = A130509 (n + 1)

theorem P5651380681434820859.correct : P5651380681434820859.Spec := by
  intro n
  simp only [A130509, Nat.add_sub_cancel]

end A130509

/-! ## A130509.P13277404107690673553

`n+1-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3)`
-/

namespace A130509.P13277404107690673553
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) - Real.cos ((2 * (n + 1) : ℝ) * Real.pi / 3) + Real.sqrt (3 : ℝ) * Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3)

end

end A130509.P13277404107690673553

namespace A130509

/-- `n+1-cos(2*(n+1)*π/3)+sqrt(3)*sin(2*(n+1)*π/3)` -/
def P13277404107690673553.Spec : Prop :=
  ∀ n, P13277404107690673553.a n = (A130509 (n + 1) : ℝ)

end A130509

/-! ## A130509.P6021451321283436109

`C(gcd(3, n), 2)+n`
-/

namespace A130509.P6021451321283436109
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (Nat.gcd 3 n) 2 + n

end

end A130509.P6021451321283436109

namespace A130509

/-- `C(gcd(3, n), 2)+n` -/
def P6021451321283436109.Spec : Prop :=
  ∀ n, (P6021451321283436109.a n : ℤ) = A130509 (n + 1)

end A130509

/-! ## A130509.P6998652695073709792

`3*char[3*n]+n`
-/

namespace A130509.P6998652695073709792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (if ∃ j, f1 j = n then 1 else 0) + n

end

end A130509.P6998652695073709792

namespace A130509

/-- `3*char[3*n]+n` -/
def P6998652695073709792.Spec : Prop :=
  ∀ n, (P6998652695073709792.a n : ℤ) = A130509 (n + 1)

end A130509

/-! ## A130509.P12999110486804521604

`a(n-3)+3` with `a(0)=3, a(1)=1, a(2)=2`
-/

namespace A130509.P12999110486804521604
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 1, 2] fun n a =>
  a (n - 3) + 3

end

end A130509.P12999110486804521604

namespace A130509

/-- `a(n-3)+3` -/
def P12999110486804521604.Spec : Prop :=
  ∀ n, (P12999110486804521604.a n : ℤ) = A130509 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12999110486804521604.correct : P12999110486804521604.Spec := by
  sequence_tactic Tactics.keepers_merged [A130509] [A130509.P12999110486804521604.a, A130509.P5651380681434820859.a] []

end A130509

/-! ## A130509.P10628773242120456942

`∑[floor(a(n-3))]` with `a(0)=3, a(1)=-2, a(2)=1, a(3)=4`

`floor` is left out, it is the identity on integers.
-/

namespace A130509.P10628773242120456942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [3, -2, 1, 4] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130509.P10628773242120456942

namespace A130509

/-- `∑[floor(a(n-3))]` -/
def P10628773242120456942.Spec : Prop :=
  ∀ n, P10628773242120456942.a n = A130509 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10628773242120456942.correct : P10628773242120456942.Spec := by
  sequence_tactic Tactics.keepers_merged [A130509] [A130509.P10628773242120456942.f1, A130509.P10628773242120456942.a, A130509.P5651380681434820859.a] []

end A130509

/-! ## A130509.P15273489474172050199

`lcm(3, n+3)%(2*n+9)`
-/

namespace A130509.P15273489474172050199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 3 (n + 3) % (2 * n + 9)

end

end A130509.P15273489474172050199

namespace A130509

/-- `lcm(3, n+3)%(2*n+9)` -/
def P15273489474172050199.Spec : Prop :=
  ∀ n, (P15273489474172050199.a n : ℤ) = A130509 (n + 1)

end A130509

/-! ## A130509.P18208482570523906755

`∑[4/(2-a(n-1))]` with `a(0)=3, a(1)=-2`
-/

namespace A130509.P18208482570523906755
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [3, -2] fun n f1 =>
  4 / (2 - f1 (n - 1))

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130509.P18208482570523906755

namespace A130509

/-- `∑[4/(2-a(n-1))]` -/
def P18208482570523906755.Spec : Prop :=
  ∀ n, P18208482570523906755.a n = (A130509 (n + 1) : ℚ)

end A130509

/-! ## A130509.P17449118557437253246

`3*n-a(n-1)-a(n-2)` with `a(0)=3, a(1)=1`
-/

namespace A130509.P17449118557437253246
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3, 1] fun n a =>
  (3 * n : ℤ) - a (n - 1) - a (n - 2)

end

end A130509.P17449118557437253246

namespace A130509

/-- `3*n-a(n-1)-a(n-2)` -/
def P17449118557437253246.Spec : Prop :=
  ∀ n, P17449118557437253246.a n = A130509 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P17449118557437253246.correct : P17449118557437253246.Spec := by
  sequence_tactic Tactics.keepers_merged [A130509] [A130509.P17449118557437253246.a, A130509.P5651380681434820859.a] []

end A130509

/-! ## A130509.P17605045806599308665

`A113655(A064429(n)+1)`
-/

namespace A130509.P17605045806599308665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113655 (A064429 n + 1).toNat

end

end A130509.P17605045806599308665

namespace A130509

/-- `A113655(A064429(n)+1)` -/
def P17605045806599308665.Spec : Prop :=
  ∀ n, P17605045806599308665.a n = A130509 (n + 1)

end A130509

/-! ## A130509.P14059189585661265579

`Δ[A080425(n)+∑[n]]`
-/

namespace A130509.P14059189585661265579
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080425 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130509.P14059189585661265579

namespace A130509

/-- `Δ[A080425(n)+∑[n]]` -/
def P14059189585661265579.Spec : Prop :=
  ∀ n, P14059189585661265579.a n = A130509 (n + 1)

end A130509

/-! ## A130509.P10444072278535479135

`Δ[A130784(n)+∑[n]]`
-/

namespace A130509.P10444072278535479135
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130784 n + ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130509.P10444072278535479135

namespace A130509

/-- `Δ[A130784(n)+∑[n]]` -/
def P10444072278535479135.Spec : Prop :=
  ∀ n, P10444072278535479135.a n = A130509 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10444072278535479135.correct : P10444072278535479135.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130509] [A130509.P10444072278535479135.f2, A130509.P10444072278535479135.f1, A130509.P10444072278535479135.a, A130509.P5651380681434820859.a] [A130784, A130784.P8212584088547361495.a]

end A130509

/-! ## A130509.P11454014178848836202

`Δ[∑[n]-A049347(n)]`
-/

namespace A130509.P11454014178848836202
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A049347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130509.P11454014178848836202

namespace A130509

/-- `Δ[∑[n]-A049347(n)]` -/
def P11454014178848836202.Spec : Prop :=
  ∀ n, P11454014178848836202.a n = A130509 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11454014178848836202.correct : P11454014178848836202.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130509] [A130509.P11454014178848836202.f2, A130509.P11454014178848836202.f1, A130509.P11454014178848836202.a, A130509.P5651380681434820859.a] [A049347, A049347.P9996747395155426839.a]

end A130509

/-! ## A130509.P4819443256665249364

`A080782(A064429(n+1))`
-/

namespace A130509.P4819443256665249364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080782 (A064429 (n + 1)).toNat

end

end A130509.P4819443256665249364

namespace A130509

/-- `A080782(A064429(n+1))` -/
def P4819443256665249364.Spec : Prop :=
  ∀ n, P4819443256665249364.a n = A130509 (n + 1)

end A130509

/-! ## A130509.P12203655954075709251

`A064429(A113655(n+1))`
-/

namespace A130509.P12203655954075709251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064429 (A113655 (n + 1)).toNat

end

end A130509.P12203655954075709251

namespace A130509

/-- `A064429(A113655(n+1))` -/
def P12203655954075709251.Spec : Prop :=
  ∀ n, P12203655954075709251.a n = A130509 (n + 1)

end A130509

/-! ## A130509.P17472540119143481926

`A130508(A130508(n+1))`
-/

namespace A130509.P17472540119143481926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130508 (A130508 (n + 1)).toNat

end

end A130509.P17472540119143481926

namespace A130509

/-- `A130508(A130508(n+1))` -/
def P17472540119143481926.Spec : Prop :=
  ∀ n, P17472540119143481926.a n = A130509 (n + 1)

end A130509

/-! ## A130509.P18156618206552862341

`A084964(A047254(n+1))`
-/

namespace A130509.P18156618206552862341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084964 (A047254 (n + 1)).toNat

end

end A130509.P18156618206552862341

namespace A130509

/-- `A084964(A047254(n+1))` -/
def P18156618206552862341.Spec : Prop :=
  ∀ n, P18156618206552862341.a n = A130509 (n + 1)

end A130509

/-! ## A130509.P1677722048655002323

`A267182(A047231(n+2))`
-/

namespace A130509.P1677722048655002323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267182 (A047231 (n + 2)).toNat

end

end A130509.P1677722048655002323

namespace A130509

/-- `A267182(A047231(n+2))` -/
def P1677722048655002323.Spec : Prop :=
  ∀ n, P1677722048655002323.a n = A130509 (n + 1)

end A130509

/-!
# A130510: ABC conjecture: values of c in the list of "abc-hits".

The programs for A130510, there is no canonical definition to state claims against.
-/

/-! ## A130510.P50418408834184076

`A225426(3*(n+1))`
-/

namespace A130510.P50418408834184076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225426 (3 * (n + 1))

end

end A130510.P50418408834184076

/-! ## A130510.P14103361305094475889

`A225426(A016789(n))+A130511(n+1)`
-/

namespace A130510.P14103361305094475889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225426 (A016789 n).toNat + A130511 (n + 1)

end

end A130510.P14103361305094475889

/-! ## A130510.P16731358393037794181

`A225426(A016777(n))+A225426(A016789(n))`
-/

namespace A130510.P16731358393037794181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225426 (A016777 n).toNat + A225426 (A016789 n).toNat

end

end A130510.P16731358393037794181

/-!
# A130511: ABC conjecture: values of a in the list of "abc-hits".

The programs for A130511, there is no canonical definition to state claims against.
-/

/-! ## A130511.P17413946516925841283

`A225426(1+3*n)`
-/

namespace A130511.P17413946516925841283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225426 (1 + 3 * n)

end

end A130511.P17413946516925841283

/-! ## A130511.P11989863043734315339

`A130510(n+1)-A225426(A016789(n))`
-/

namespace A130511.P11989863043734315339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130510 (n + 1) - A225426 (A016789 n).toNat

end

end A130511.P11989863043734315339

/-!
# A130513: Subtriangle of triangle in A051168: remove central column of A051168 and all columns to the right; now read by upwards diagonals.

The programs for A130513, there is no canonical definition to state claims against.
-/

/-! ## A130513.P14361178858570523444

`A298941(A140303(n)*A140513(n))`
-/

namespace A130513.P14361178858570523444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298941 (A140303 n * A140513 n).toNat

end

end A130513.P14361178858570523444

/-! ## A130513.P9728787185817062760

`A319951(A081114(A000007(n)+n))`
-/

namespace A130513.P9728787185817062760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319951 (A081114 (A000007 n + (n : ℤ)).toNat).toNat

end

end A130513.P9728787185817062760

/-!
# A130514: To compute the next term, add to n the number t, where t is the number of [last digit of n]'s used so far in the sequence.

The programs for A130514, there is no canonical definition to state claims against.
-/

/-! ## A130514.P17825050437181586275

`lt[-1, ∑[A377047(n+2)+48]]`
-/

namespace A130514.P17825050437181586275
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377047 (n + 2) + 48

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A130514.P17825050437181586275

/-! ## A130514.P6365237267752259672

`lt[-A129356(n), A244631(n)]`
-/

namespace A130514.P6365237267752259672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A129356 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244631 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A130514.P6365237267752259672

/-! ## A130514.P11149660225652625304

`A143289(n)+comp[A255832(n+1)]`
-/

namespace A130514.P11149660225652625304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255832 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143289 n + (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ)

end

end A130514.P11149660225652625304

/-! ## A130514.P480485993584017133

`lt[-A020342(n+1), A129356(n)]`
-/

namespace A130514.P480485993584017133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A020342 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129356 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A130514.P480485993584017133

/-! ## A130514.P16322670580033594599

`lt[-A323328(n+1), A129356(n)]`
-/

namespace A130514.P16322670580033594599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A323328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129356 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A130514.P16322670580033594599

/-!
# A130517: Triangle read by rows: row n counts down from n in steps of 2, then counts up the remaining elements in the set {1,2,...,n}, again in steps of 2.

The programs for A130517, the canonical program `A130517.P27398099547803866` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130517 has offset 1).

The definition of A130517 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A162630, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A130517.P8080888476088830058

`A162630(n+1)/2`
-/

namespace A130517.P8080888476088830058
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A162630 (n + 1) : ℚ) / 2

end

end A130517.P8080888476088830058

namespace A130517

/-- `A162630(n+1)/2` -/
def P8080888476088830058.Spec : Prop :=
  ∀ n, P8080888476088830058.a n = (A130517 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8080888476088830058.correct : P8080888476088830058.Spec := by
  intro n
  simp only [A130517, Nat.add_sub_cancel, A130517.P8080888476088830058.a, A130517.P27398099547803866.a, A162630, A162630.P7067745107647930616.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130517

/-! ## A130517.P10662862106702281138

`row(C(n²+1, 2)%comp[∑[n]])+1`
-/

namespace A130517.P10662862106702281138
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (n ^ 2 + 1) 2 % SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + 1

end

end A130517.P10662862106702281138

namespace A130517

/-- `row(C(n²+1, 2)%comp[∑[n]])+1` -/
def P10662862106702281138.Spec : Prop :=
  ∀ n, (P10662862106702281138.a n : ℤ) = A130517 (n + 1)

end A130517

/-! ## A130517.P11228968400815890927

`Δ[a(n+1-ceil(sqrt(2*n)))+n]` with `a(0)=6`
-/

namespace A130517.P11228968400815890927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [6] fun n f1 =>
  f1 ((n + 1 : ℤ) - ⌈Real.sqrt (2 * n : ℝ)⌉).toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A130517.P11228968400815890927

namespace A130517

/-- `Δ[a(n+1-ceil(sqrt(2*n)))+n]` -/
def P11228968400815890927.Spec : Prop :=
  ∀ n, P11228968400815890927.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P5965881665247451560

`(abs(1-2*(row(n)-col(n)-col(n)+1))+1)/2`
-/

namespace A130517.P5965881665247451560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (|1 - 2 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)| + 1 : ℚ) / 2

end

end A130517.P5965881665247451560

namespace A130517

/-- `(abs(1-2*(row(n)-col(n)-col(n)+1))+1)/2` -/
def P5965881665247451560.Spec : Prop :=
  ∀ n, P5965881665247451560.a n = (A130517 (n + 1) : ℚ)

end A130517

/-! ## A130517.P27398099547803866

`max(col(n), row(n)-col(n)+1)-min(col(n), row(n)-col(n))`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130517

/-- `max(col(n), row(n)-col(n)+1)-min(col(n), row(n)-col(n))` -/
def P27398099547803866.Spec : Prop :=
  ∀ n, P27398099547803866.a n = A130517 (n + 1)

theorem P27398099547803866.correct : P27398099547803866.Spec := by
  intro n
  simp only [A130517, Nat.add_sub_cancel]

end A130517

/-! ## A130517.P12381728086543609886

`floor(abs(round(sqrt(2*(n+1)))²-(2*n+1)+γ))+1`
-/

namespace A130517.P12381728086543609886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊|(SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ) : ℝ) + Real.eulerMascheroniConstant|⌋ + 1

end

end A130517.P12381728086543609886

namespace A130517

/-- `floor(abs(round(sqrt(2*(n+1)))²-(2*n+1)+γ))+1` -/
def P12381728086543609886.Spec : Prop :=
  ∀ n, P12381728086543609886.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P12485995023994855800

`abs(A056951(1+n))`
-/

namespace A130517.P12485995023994855800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A056951 (1 + n)|

end

end A130517.P12485995023994855800

namespace A130517

/-- `abs(A056951(1+n))` -/
def P12485995023994855800.Spec : Prop :=
  ∀ n, P12485995023994855800.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P16753938417777419048

`A014430(A335262(n))`
-/

namespace A130517.P16753938417777419048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014430 (A335262 n).toNat

end

end A130517.P16753938417777419048

namespace A130517

/-- `A014430(A335262(n))` -/
def P16753938417777419048.Spec : Prop :=
  ∀ n, P16753938417777419048.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P17386228686980577733

`A002260(A064789(n+1))`
-/

namespace A130517.P17386228686980577733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A064789 (n + 1)).toNat

end

end A130517.P17386228686980577733

namespace A130517

/-- `A002260(A064789(n+1))` -/
def P17386228686980577733.Spec : Prop :=
  ∀ n, P17386228686980577733.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P5365276110627378763

`A001281(A162630(n+1))`
-/

namespace A130517.P5365276110627378763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A162630 (n + 1)).toNat

end

end A130517.P5365276110627378763

namespace A130517

/-- `A001281(A162630(n+1))` -/
def P5365276110627378763.Spec : Prop :=
  ∀ n, P5365276110627378763.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P11198244224397461402

`A028310(A187760(n+1)-1)`
-/

namespace A130517.P11198244224397461402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A187760 (n + 1) - 1).toNat

end

end A130517.P11198244224397461402

namespace A130517

/-- `A028310(A187760(n+1)-1)` -/
def P11198244224397461402.Spec : Prop :=
  ∀ n, P11198244224397461402.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P2945937108345819726

`A064455(A162630(n+1)-1)`
-/

namespace A130517.P2945937108345819726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064455 (A162630 (n + 1) - 1).toNat

end

end A130517.P2945937108345819726

namespace A130517

/-- `A064455(A162630(n+1)-1)` -/
def P2945937108345819726.Spec : Prop :=
  ∀ n, P2945937108345819726.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P11808825960979110045

`gcd(A000038(n), A056951(n+1))`
-/

namespace A130517.P11808825960979110045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A056951 (n + 1))

end

end A130517.P11808825960979110045

namespace A130517

/-- `gcd(A000038(n), A056951(n+1))` -/
def P11808825960979110045.Spec : Prop :=
  ∀ n, (P11808825960979110045.a n : ℤ) = A130517 (n + 1)

end A130517

/-! ## A130517.P7560998741774276532

`lcm(A020985(n), A056951(n+1))`
-/

namespace A130517.P7560998741774276532
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A056951 (n + 1))

end

end A130517.P7560998741774276532

namespace A130517

/-- `lcm(A020985(n), A056951(n+1))` -/
def P7560998741774276532.Spec : Prop :=
  ∀ n, (P7560998741774276532.a n : ℤ) = A130517 (n + 1)

end A130517

/-! ## A130517.P3350061564111111096

`A004736(A064578(n+1))`
-/

namespace A130517.P3350061564111111096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A064578 (n + 1)).toNat

end

end A130517.P3350061564111111096

namespace A130517

/-- `A004736(A064578(n+1))` -/
def P3350061564111111096.Spec : Prop :=
  ∀ n, P3350061564111111096.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P13603334258176793516

`A220073(A038722(n+1))`
-/

namespace A130517.P13603334258176793516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220073 (A038722 (n + 1)).toNat

end

end A130517.P13603334258176793516

namespace A130517

/-- `A220073(A038722(n+1))` -/
def P13603334258176793516.Spec : Prop :=
  ∀ n, P13603334258176793516.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P5091247423091883186

`A220073(comp[∑[n]])`
-/

namespace A130517.P5091247423091883186
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220073 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A130517.P5091247423091883186

namespace A130517

/-- `A220073(comp[∑[n]])` -/
def P5091247423091883186.Spec : Prop :=
  ∀ n, P5091247423091883186.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P16930826549037227426

`A004739(A060734(n+1))`
-/

namespace A130517.P16930826549037227426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004739 (A060734 (n + 1)).toNat

end

end A130517.P16930826549037227426

namespace A130517

/-- `A004739(A060734(n+1))` -/
def P16930826549037227426.Spec : Prop :=
  ∀ n, P16930826549037227426.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P6786041333793715558

`A004737(Δ[n²])`
-/

namespace A130517.P6786041333793715558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004737 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A130517.P6786041333793715558

namespace A130517

/-- `A004737(Δ[n²])` -/
def P6786041333793715558.Spec : Prop :=
  ∀ n, P6786041333793715558.a n = A130517 (n + 1)

end A130517

/-! ## A130517.P13626367344883970080

`sqrt(sqrt(A133824(2*n)))`
-/

namespace A130517.P13626367344883970080
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Real.sqrt (A133824 (2 * n) : ℝ))

end

end A130517.P13626367344883970080

namespace A130517

/-- `sqrt(sqrt(A133824(2*n)))` -/
def P13626367344883970080.Spec : Prop :=
  ∀ n, P13626367344883970080.a n = (A130517 (n + 1) : ℝ)

end A130517

/-!
# A130518: a(n) = Sum_{k=0..n} floor(k/3). (Partial sums of A002264.)

The programs for A130518, the canonical program `A130518.P6684389670073300564` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130518 has offset 0).

The definition of A130518 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130518.P6684389670073300564

`floor(C(n, 2)/3)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130518

/-- `floor(C(n, 2)/3)` -/
def P6684389670073300564.Spec : Prop :=
  ∀ n, P6684389670073300564.a n = A130518 n

theorem P6684389670073300564.correct : P6684389670073300564.Spec := by
  intro n
  simp only [A130518]

end A130518

/-! ## A130518.P4669626910505282021

`floor(n*(n-1)/6)`
-/

namespace A130518.P4669626910505282021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) * ((n : ℤ) - 1) : ℚ) / 6⌋

end

end A130518.P4669626910505282021

namespace A130518

/-- `floor(n*(n-1)/6)` -/
def P4669626910505282021.Spec : Prop :=
  ∀ n, P4669626910505282021.a n = A130518 n

end A130518

/-! ## A130518.P5508822963262175165

`n-2+a(n-3)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A130518.P5508822963262175165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  (n : ℤ) - 2 + a (n - 3)

end

end A130518.P5508822963262175165

namespace A130518

/-- `n-2+a(n-3)` -/
def P5508822963262175165.Spec : Prop :=
  ∀ n, P5508822963262175165.a n = A130518 n

end A130518

/-! ## A130518.P12214751929016929605

`ogf(x^3/(1-2x+x^2-x^3+2x^4-x^5))`
-/

namespace A130518.P12214751929016929605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1] [1, -2, 1, -1, 2, -1] n

end

end A130518.P12214751929016929605

namespace A130518

/-- `ogf(x^3/(1-2x+x^2-x^3+2x^4-x^5))` -/
def P12214751929016929605.Spec : Prop :=
  ∀ n, P12214751929016929605.a n = A130518 n

end A130518

/-! ## A130518.P2489367920497252413

`A062781(n+1)`
-/

namespace A130518.P2489367920497252413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062781 (n + 1)

end

end A130518.P2489367920497252413

namespace A130518

/-- `A062781(n+1)` -/
def P2489367920497252413.Spec : Prop :=
  ∀ n, P2489367920497252413.a n = A130518 n

end A130518

/-! ## A130518.P4245905589106641768

`A002264(n)*(2*n-1-3*A002264(n))/2`
-/

namespace A130518.P4245905589106641768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002264 n * ((2 * n : ℤ) - 1 - 3 * A002264 n) : ℚ) / 2

end

end A130518.P4245905589106641768

namespace A130518

/-- `A002264(n)*(2*n-1-3*A002264(n))/2` -/
def P4245905589106641768.Spec : Prop :=
  ∀ n, P4245905589106641768.a n = (A130518 n : ℚ)

end A130518

/-! ## A130518.P17644613863930645041

`round(C(n, 2)/3)`
-/

namespace A130518.P17644613863930645041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.choose n 2 : ℚ) / 3)

end

end A130518.P17644613863930645041

namespace A130518

/-- `round(C(n, 2)/3)` -/
def P17644613863930645041.Spec : Prop :=
  ∀ n, P17644613863930645041.a n = A130518 n

end A130518

/-! ## A130518.P8632575899810060380

`ceil((C(n, 2)-1)/3)`
-/

namespace A130518.P8632575899810060380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose n 2 : ℤ) - 1 : ℚ) / 3⌉

end

end A130518.P8632575899810060380

namespace A130518

/-- `ceil((C(n, 2)-1)/3)` -/
def P8632575899810060380.Spec : Prop :=
  ∀ n, P8632575899810060380.a n = A130518 n

end A130518

/-! ## A130518.P5697245677355800961

`∑[n-n%3]/3`
-/

namespace A130518.P5697245677355800961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((n % 3 : ℕ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A130518.P5697245677355800961

namespace A130518

/-- `∑[n-n%3]/3` -/
def P5697245677355800961.Spec : Prop :=
  ∀ n, P5697245677355800961.a n = (A130518 n : ℚ)

end A130518

/-! ## A130518.P2671243633567367161

`∑[comp[or(3, n)]]-∑[n]`
-/

namespace A130518.P2671243633567367161
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f3 j : ℕ) : ℤ)

end

end A130518.P2671243633567367161

namespace A130518

/-- `∑[comp[or(3, n)]]-∑[n]` -/
def P2671243633567367161.Spec : Prop :=
  ∀ n, P2671243633567367161.a n = A130518 n

end A130518

/-! ## A130518.P965753652097176713

`round((n-1)/(6*acot(n)))`
-/

namespace A130518.P965753652097176713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) - 1 : ℝ) / (6 * SequenceMachineLib.acot (n : ℝ)))

end

end A130518.P965753652097176713

namespace A130518

/-- `round((n-1)/(6*acot(n)))` -/
def P965753652097176713.Spec : Prop :=
  ∀ n, P965753652097176713.a n = A130518 n

end A130518

/-! ## A130518.P18301848671029413693

`∑[a(n-3)+1]` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A130518.P18301848671029413693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0] fun n f1 =>
  f1 (n - 3) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130518.P18301848671029413693

namespace A130518

/-- `∑[a(n-3)+1]` -/
def P18301848671029413693.Spec : Prop :=
  ∀ n, (P18301848671029413693.a n : ℤ) = A130518 n

end A130518

/-! ## A130518.P11877579141917277893

`floor(a(n-1)+n/3)` with `a(0)=0`
-/

namespace A130518.P11877579141917277893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / 3⌋

end

end A130518.P11877579141917277893

namespace A130518

/-- `floor(a(n-1)+n/3)` -/
def P11877579141917277893.Spec : Prop :=
  ∀ n, P11877579141917277893.a n = A130518 n

end A130518

/-! ## A130518.P11240972433209735936

`n-(2-a(n-3))` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A130518.P11240972433209735936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  (n : ℤ) - (2 - a (n - 3))

end

end A130518.P11240972433209735936

namespace A130518

/-- `n-(2-a(n-3))` -/
def P11240972433209735936.Spec : Prop :=
  ∀ n, P11240972433209735936.a n = A130518 n

end A130518

/-! ## A130518.P4911847328512925204

`∑[∑[gcd(3, n)]-(n+3)]/2`
-/

namespace A130518.P4911847328512925204
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 3 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n + 3 : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A130518.P4911847328512925204

namespace A130518

/-- `∑[∑[gcd(3, n)]-(n+3)]/2` -/
def P4911847328512925204.Spec : Prop :=
  ∀ n, P4911847328512925204.a n = (A130518 n : ℚ)

end A130518

/-! ## A130518.P3887746848091935073

`∑[∑[1-n²%3]]-(n+1)`
-/

namespace A130518.P3887746848091935073
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((n ^ 2 % 3 : ℕ) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A130518.P3887746848091935073

namespace A130518

/-- `∑[∑[1-n²%3]]-(n+1)` -/
def P3887746848091935073.Spec : Prop :=
  ∀ n, P3887746848091935073.a n = A130518 n

end A130518

/-! ## A130518.P2384934686507866341

`∑[∑[∑[n+1]%3]]-(n+1)`
-/

namespace A130518.P2384934686507866341
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) % 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n + 1 : ℤ)

end

end A130518.P2384934686507866341

namespace A130518

/-- `∑[∑[∑[n+1]%3]]-(n+1)` -/
def P2384934686507866341.Spec : Prop :=
  ∀ n, P2384934686507866341.a n = A130518 n

end A130518

/-! ## A130518.P6824105791978547721

`∑[comp[4*n]+n]%(n+1)²`
-/

namespace A130518.P6824105791978547721
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1) ^ 2

end

end A130518.P6824105791978547721

namespace A130518

/-- `∑[comp[4*n]+n]%(n+1)²` -/
def P6824105791978547721.Spec : Prop :=
  ∀ n, (P6824105791978547721.a n : ℤ) = A130518 n

end A130518

/-! ## A130518.P519896085946894460

`∑[A002264(n)]`
-/

namespace A130518.P519896085946894460
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130518.P519896085946894460

namespace A130518

/-- `∑[A002264(n)]` -/
def P519896085946894460.Spec : Prop :=
  ∀ n, P519896085946894460.a n = A130518 n

end A130518

/-! ## A130518.P6119701075449280871

`1/2*A002264(n)*(n-1+A010872(n))`
-/

namespace A130518.P6119701075449280871
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A002264 n : ℚ) * ((n : ℤ) - 1 + A010872 n : ℚ)

end

end A130518.P6119701075449280871

namespace A130518

/-- `1/2*A002264(n)*(n-1+A010872(n))` -/
def P6119701075449280871.Spec : Prop :=
  ∀ n, P6119701075449280871.a n = (A130518 n : ℚ)

end A130518

/-!
# A130519: a(n) = Sum_{k=0..n} floor(k/4). (Partial sums of A002265.)

The programs for A130519, the canonical program `A130519.P16536430060004457997` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130519 has offset 0).

The definition of A130519 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130519.P16536430060004457997

`floor((n-1)²/8)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130519

/-- `floor((n-1)²/8)` -/
def P16536430060004457997.Spec : Prop :=
  ∀ n, P16536430060004457997.a n = A130519 n

theorem P16536430060004457997.correct : P16536430060004457997.Spec := by
  intro n
  simp only [A130519]

end A130519

/-! ## A130519.P8696681264912762388

`a(n-4)+n-3` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A130519.P8696681264912762388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0] fun n a =>
  a (n - 4) + (n : ℤ) - 3

end

end A130519.P8696681264912762388

namespace A130519

/-- `a(n-4)+n-3` -/
def P8696681264912762388.Spec : Prop :=
  ∀ n, P8696681264912762388.a n = A130519 n

end A130519

/-! ## A130519.P17713806601099965525

`ogf(x^4/(1-2x+x^2-x^4+2x^5-x^6))`
-/

namespace A130519.P17713806601099965525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 1] [1, -2, 1, 0, -1, 2, -1] n

end

end A130519.P17713806601099965525

namespace A130519

/-- `ogf(x^4/(1-2x+x^2-x^4+2x^5-x^6))` -/
def P17713806601099965525.Spec : Prop :=
  ∀ n, P17713806601099965525.a n = A130519 n

end A130519

/-! ## A130519.P17031815135101482183

`∑[and(n, -4)/4]`
-/

namespace A130519.P17031815135101482183
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (n : ℤ) (-4) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130519.P17031815135101482183

namespace A130519

/-- `∑[and(n, -4)/4]` -/
def P17031815135101482183.Spec : Prop :=
  ∀ n, P17031815135101482183.a n = (A130519 n : ℚ)

end A130519

/-! ## A130519.P14727261241701620254

`∑[floor(or(1, n)/4)]`
-/

namespace A130519.P14727261241701620254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 1 n : ℚ) / 4⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130519.P14727261241701620254

namespace A130519

/-- `∑[floor(or(1, n)/4)]` -/
def P14727261241701620254.Spec : Prop :=
  ∀ n, P14727261241701620254.a n = A130519 n

end A130519

/-! ## A130519.P2431415055695336041

`∑[or(3, n)-3]/4`
-/

namespace A130519.P2431415055695336041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 n : ℤ) - 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A130519.P2431415055695336041

namespace A130519

/-- `∑[or(3, n)-3]/4` -/
def P2431415055695336041.Spec : Prop :=
  ∀ n, P2431415055695336041.a n = (A130519 n : ℚ)

end A130519

/-! ## A130519.P9885007400115416777

`∑[n-and(3, n)]/4`
-/

namespace A130519.P9885007400115416777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land 3 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A130519.P9885007400115416777

namespace A130519

/-- `∑[n-and(3, n)]/4` -/
def P9885007400115416777.Spec : Prop :=
  ∀ n, P9885007400115416777.a n = (A130519 n : ℚ)

end A130519

/-! ## A130519.P7047867984183738470

`and(-6, (1-n)²)/8`
-/

namespace A130519.P7047867984183738470
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.land (-6) ((1 - (n : ℤ)) ^ 2) : ℚ) / 8

end

end A130519.P7047867984183738470

namespace A130519

/-- `and(-6, (1-n)²)/8` -/
def P7047867984183738470.Spec : Prop :=
  ∀ n, P7047867984183738470.a n = (A130519 n : ℚ)

end A130519

/-! ## A130519.P14449688235583658961

`round((n-2)/(8*acot(n)))`
-/

namespace A130519.P14449688235583658961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n : ℤ) - 2 : ℝ) / (8 * SequenceMachineLib.acot (n : ℝ)))

end

end A130519.P14449688235583658961

namespace A130519

/-- `round((n-2)/(8*acot(n)))` -/
def P14449688235583658961.Spec : Prop :=
  ∀ n, P14449688235583658961.a n = A130519 n

end A130519

/-! ## A130519.P12713112512367298338

`floor(a(n-1)+n/4)` with `a(0)=0`
-/

namespace A130519.P12713112512367298338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / 4⌋

end

end A130519.P12713112512367298338

namespace A130519

/-- `floor(a(n-1)+n/4)` -/
def P12713112512367298338.Spec : Prop :=
  ∀ n, P12713112512367298338.a n = A130519 n

end A130519

/-! ## A130519.P796729376776270156

`∑[a(n-4)+1]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A130519.P796729376776270156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0] fun n f1 =>
  f1 (n - 4) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130519.P796729376776270156

namespace A130519

/-- `∑[a(n-4)+1]` -/
def P796729376776270156.Spec : Prop :=
  ∀ n, (P796729376776270156.a n : ℤ) = A130519 n

end A130519

/-! ## A130519.P9742010523645628479

`n-3+a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A130519.P9742010523645628479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0] fun n a =>
  (n : ℤ) - 3 + a (n - 4)

end

end A130519.P9742010523645628479

namespace A130519

/-- `n-3+a(n-4)` -/
def P9742010523645628479.Spec : Prop :=
  ∀ n, P9742010523645628479.a n = A130519 n

end A130519

/-! ## A130519.P8667026121352851047

`n-(3-a(n-4))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0`
-/

namespace A130519.P8667026121352851047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0] fun n a =>
  (n : ℤ) - (3 - a (n - 4))

end

end A130519.P8667026121352851047

namespace A130519

/-- `n-(3-a(n-4))` -/
def P8667026121352851047.Spec : Prop :=
  ∀ n, P8667026121352851047.a n = A130519 n

end A130519

/-! ## A130519.P8149104348872789589

`∑[∑[∑[ogf(1/(1+x+x^2+x^3))]]]-(n+1)`
-/

namespace A130519.P8149104348872789589
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 1, 1, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n + 1 : ℤ)

end

end A130519.P8149104348872789589

namespace A130519

/-- `∑[∑[∑[ogf(1/(1+x+x^2+x^3))]]]-(n+1)` -/
def P8149104348872789589.Spec : Prop :=
  ∀ n, P8149104348872789589.a n = A130519 n

end A130519

/-! ## A130519.P16162462071005016337

`∑[∑[∑[ogf(1/(1+x+x^2+x^3))]]]-1-n`
-/

namespace A130519.P16162462071005016337
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 1, 1, 1] n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1 - (n : ℤ)

end

end A130519.P16162462071005016337

namespace A130519

/-- `∑[∑[∑[ogf(1/(1+x+x^2+x^3))]]]-1-n` -/
def P16162462071005016337.Spec : Prop :=
  ∀ n, P16162462071005016337.a n = A130519 n

end A130519

/-! ## A130519.P10720289494047389602

`(n*(n-2)-cos((n+1)*π/2)*(cos((n+1)*π/2)+2))/8`
-/

namespace A130519.P10720289494047389602
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) * ((n : ℤ) - 2) : ℝ) - Real.cos ((n + 1 : ℝ) * Real.pi / 2) * (Real.cos ((n + 1 : ℝ) * Real.pi / 2) + 2)) / 8

end

end A130519.P10720289494047389602

namespace A130519

/-- `(n*(n-2)-cos((n+1)*π/2)*(cos((n+1)*π/2)+2))/8` -/
def P10720289494047389602.Spec : Prop :=
  ∀ n, P10720289494047389602.a n = (A130519 n : ℝ)

end A130519

/-! ## A130519.P1568540769395480493

`∑[A002265(n)]`
-/

namespace A130519.P1568540769395480493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130519.P1568540769395480493

namespace A130519

/-- `∑[A002265(n)]` -/
def P1568540769395480493.Spec : Prop :=
  ∀ n, P1568540769395480493.a n = A130519 n

end A130519

/-!
# A130520: a(n) = Sum_{k=0..n} floor(k/5). (Partial sums of A002266.)

The programs for A130520, the canonical program `A130520.P1247792910549531569` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130520 has offset 0).

The definition of A130520 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130520.P1247792910549531569

`round(n*(n-3)/10)`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130520

/-- `round(n*(n-3)/10)` -/
def P1247792910549531569.Spec : Prop :=
  ∀ n, P1247792910549531569.a n = A130520 n

theorem P1247792910549531569.correct : P1247792910549531569.Spec := by
  intro n
  simp only [A130520]

end A130520

/-! ## A130520.P4023296462924469175

`a(n-5)+n-4` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A130520.P4023296462924469175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n a =>
  a (n - 5) + (n : ℤ) - 4

end

end A130520.P4023296462924469175

namespace A130520

/-- `a(n-5)+n-4` -/
def P4023296462924469175.Spec : Prop :=
  ∀ n, P4023296462924469175.a n = A130520 n

end A130520

/-! ## A130520.P15340972281052534082

`ogf(x^5/(1-2x+x^2-x^5+2x^6-x^7))`
-/

namespace A130520.P15340972281052534082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 1] [1, -2, 1, 0, 0, -1, 2, -1] n

end

end A130520.P15340972281052534082

namespace A130520

/-- `ogf(x^5/(1-2x+x^2-x^5+2x^6-x^7))` -/
def P15340972281052534082.Spec : Prop :=
  ∀ n, P15340972281052534082.a n = A130520 n

end A130520

/-! ## A130520.P5586440919358207030

`and(∑[floor(n/5)], -1)`
-/

namespace A130520.P5586440919358207030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 5⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (-1)

end

end A130520.P5586440919358207030

namespace A130520

/-- `and(∑[floor(n/5)], -1)` -/
def P5586440919358207030.Spec : Prop :=
  ∀ n, P5586440919358207030.a n = A130520 n

end A130520

/-! ## A130520.P16019836070518343760

`floor((C(n, 2)+1-n)/5)`
-/

namespace A130520.P16019836070518343760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.choose n 2 + 1 : ℤ) - (n : ℤ) : ℚ) / 5⌋

end

end A130520.P16019836070518343760

namespace A130520

/-- `floor((C(n, 2)+1-n)/5)` -/
def P16019836070518343760.Spec : Prop :=
  ∀ n, P16019836070518343760.a n = A130520 n

end A130520

/-! ## A130520.P6977418841387642322

`floor((C(n, 2)-(n-1))/5)`
-/

namespace A130520.P6977418841387642322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.choose n 2 : ℤ) - ((n : ℤ) - 1) : ℚ) / 5⌋

end

end A130520.P6977418841387642322

namespace A130520

/-- `floor((C(n, 2)-(n-1))/5)` -/
def P6977418841387642322.Spec : Prop :=
  ∀ n, P6977418841387642322.a n = A130520 n

end A130520

/-! ## A130520.P13344774718129468072

`ceil((C(n, 2)-(n+2))/5)`
-/

namespace A130520.P13344774718129468072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose n 2 : ℤ) - (n + 2 : ℤ) : ℚ) / 5⌉

end

end A130520.P13344774718129468072

namespace A130520

/-- `ceil((C(n, 2)-(n+2))/5)` -/
def P13344774718129468072.Spec : Prop :=
  ∀ n, P13344774718129468072.a n = A130520 n

end A130520

/-! ## A130520.P11421426310746509762

`floor(lcm(n-1, n-2)/10)`
-/

namespace A130520.P11421426310746509762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.lcm ((n : ℤ) - 1) ((n : ℤ) - 2) : ℚ) / 10⌋

end

end A130520.P11421426310746509762

namespace A130520

/-- `floor(lcm(n-1, n-2)/10)` -/
def P11421426310746509762.Spec : Prop :=
  ∀ n, P11421426310746509762.a n = A130520 n

end A130520

/-! ## A130520.P6101913236073885860

`floor(a(n-1)+n/5)` with `a(0)=0`
-/

namespace A130520.P6101913236073885860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / 5⌋

end

end A130520.P6101913236073885860

namespace A130520

/-- `floor(a(n-1)+n/5)` -/
def P6101913236073885860.Spec : Prop :=
  ∀ n, P6101913236073885860.a n = A130520 n

end A130520

/-! ## A130520.P698309011355099912

`floor((n-1)/(10*acot(n-2)))`
-/

namespace A130520.P698309011355099912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℝ) / (10 * SequenceMachineLib.acot ((n : ℤ) - 2 : ℝ))⌋

end

end A130520.P698309011355099912

namespace A130520

/-- `floor((n-1)/(10*acot(n-2)))` -/
def P698309011355099912.Spec : Prop :=
  ∀ n, P698309011355099912.a n = A130520 n

end A130520

/-! ## A130520.P8350589667016602503

`∑[a(n-5)+1]` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A130520.P8350589667016602503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n f1 =>
  f1 (n - 5) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130520.P8350589667016602503

namespace A130520

/-- `∑[a(n-5)+1]` -/
def P8350589667016602503.Spec : Prop :=
  ∀ n, (P8350589667016602503.a n : ℤ) = A130520 n

end A130520

/-! ## A130520.P4566359979038283333

`a(n-1)-floor((4-n)/5)` with `a(0)=0`
-/

namespace A130520.P4566359979038283333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) - ⌊(4 - (n : ℤ) : ℚ) / 5⌋

end

end A130520.P4566359979038283333

namespace A130520

/-- `a(n-1)-floor((4-n)/5)` -/
def P4566359979038283333.Spec : Prop :=
  ∀ n, P4566359979038283333.a n = A130520 n

end A130520

/-! ## A130520.P18289059027915494760

`n-4+a(n-5)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A130520.P18289059027915494760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n a =>
  (n : ℤ) - 4 + a (n - 5)

end

end A130520.P18289059027915494760

namespace A130520

/-- `n-4+a(n-5)` -/
def P18289059027915494760.Spec : Prop :=
  ∀ n, P18289059027915494760.a n = A130520 n

end A130520

/-! ## A130520.P7688582695529652418

`n-(4-a(n-5))` with `a(0)=0, a(1)=0, a(2)=0, a(3)=0, a(4)=0`
-/

namespace A130520.P7688582695529652418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0, 0, 0] fun n a =>
  (n : ℤ) - (4 - a (n - 5))

end

end A130520.P7688582695529652418

namespace A130520

/-- `n-(4-a(n-5))` -/
def P7688582695529652418.Spec : Prop :=
  ∀ n, P7688582695529652418.a n = A130520 n

end A130520

/-! ## A130520.P9583964689203355489

`∑[A002266(n)]`
-/

namespace A130520.P9583964689203355489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130520.P9583964689203355489

namespace A130520

/-- `∑[A002266(n)]` -/
def P9583964689203355489.Spec : Prop :=
  ∀ n, P9583964689203355489.a n = A130520 n

end A130520

/-! ## A130520.P17027640974174338069

`∑[A130496(n)/2]`
-/

namespace A130520.P17027640974174338069
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130496 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130520.P17027640974174338069

namespace A130520

/-- `∑[A130496(n)/2]` -/
def P17027640974174338069.Spec : Prop :=
  ∀ n, P17027640974174338069.a n = (A130520 n : ℚ)

end A130520

/-! ## A130520.P14157912663893362371

`A008732(n)-(n+1)`
-/

namespace A130520.P14157912663893362371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008732 n - (n + 1 : ℤ)

end

end A130520.P14157912663893362371

namespace A130520

/-- `A008732(n)-(n+1)` -/
def P14157912663893362371.Spec : Prop :=
  ∀ n, P14157912663893362371.a n = A130520 n

end A130520

/-! ## A130520.P5623097447931543188

`floor((A008812(n)-n)/2)`
-/

namespace A130520.P5623097447931543188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A008812 n - (n : ℤ) : ℚ) / 2⌋

end

end A130520.P5623097447931543188

namespace A130520

/-- `floor((A008812(n)-n)/2)` -/
def P5623097447931543188.Spec : Prop :=
  ∀ n, P5623097447931543188.a n = A130520 n

end A130520

/-! ## A130520.P9387169969918682527

`A002266(n)*(n-3+A010874(n))/2`
-/

namespace A130520.P9387169969918682527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002266 n * ((n : ℤ) - 3 + A010874 n) : ℚ) / 2

end

end A130520.P9387169969918682527

namespace A130520

/-- `A002266(n)*(n-3+A010874(n))/2` -/
def P9387169969918682527.Spec : Prop :=
  ∀ n, P9387169969918682527.a n = (A130520 n : ℚ)

end A130520

/-!
# A130521: Triangle, read by rows, where T(n,k) = T(n,k-1) + T(n-1,k-2) for n>=k>=2, with T(n+1,1) = T(n+1,0) = T(n,n) and T(0,0) = 1 for n>=0.

The programs for A130521, there is no canonical definition to state claims against.
-/

/-! ## A130521.P5625225568647709214

`T(row(n)-1, col(n)-2)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A130521.P5625225568647709214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triCol n : ℤ) - 2) + a (n - 1)

end

end A130521.P5625225568647709214

/-!
# A130522: Diagonal immediately below the main diagonal of triangle A130521.

The programs for A130522, there is no canonical definition to state claims against.
-/

/-! ## A130522.P1385883874760146560

`A127782(n+2)-a(n-1)` with `a(0)=1`
-/

namespace A130522.P1385883874760146560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A127782 (n + 2) - a (n - 1)

end

end A130522.P1385883874760146560

/-! ## A130522.P17410130170764643293

`A130521(∑[2+n]-1)`
-/

namespace A130522.P17410130170764643293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130521 (∑ j ∈ Finset.range (n + 1), f1 j - 1)

end

end A130522.P17410130170764643293

/-!
# A130523: Square array, read by antidiagonals, where row n+1 equals the partial sums of the previous row after removing the n-th term from row n for n>=0, with row 0 equal to all 1's.

The programs for A130523, there is no canonical definition to state claims against.
-/

/-! ## A130523.P10633194511126196140

`A184159(A099594(n))+A026725(n)`
-/

namespace A130523.P10633194511126196140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184159 (A099594 n).toNat + A026725 n

end

end A130523.P10633194511126196140

/-! ## A130523.P14913323702164336802

`A337101(A157156(n))+A026725(n)`
-/

namespace A130523.P14913323702164336802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337101 (A157156 n).toNat + A026725 n

end

end A130523.P14913323702164336802

/-! ## A130523.P14541390800373613990

`A360414(A026725(n)%A360399(3*n+5))`
-/

namespace A130523.P14541390800373613990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360414 (Int.tmod (A026725 n) (A360399 (3 * n + 5))).toNat

end

end A130523.P14541390800373613990

/-! ## A130523.P4578933136424065772

`A106161(A147564(n))`
-/

namespace A130523.P4578933136424065772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106161 (A147564 n).toNat

end

end A130523.P4578933136424065772

/-! ## A130523.P4610908181265886867

`A105079(A391045(n))`
-/

namespace A130523.P4610908181265886867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105079 (A391045 n).toNat

end

end A130523.P4610908181265886867

/-!
# A130524: Diagonal immediately below the main diagonal of square array A130523.

The programs for A130524, there is no canonical definition to state claims against.
-/

/-! ## A130524.P4078685058084911917

`A130523(2*(n+1)²-1)`
-/

namespace A130524.P4078685058084911917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130523 (2 * (n + 1) ^ 2 - 1)

end

end A130524.P4078685058084911917

/-! ## A130524.P4779560346430598054

`record[A130523(2*n+1)*A000005(n+1)%2]`
-/

namespace A130524.P4779560346430598054
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130523 (2 * n + 1) * Int.tmod (A000005 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130524.P4779560346430598054

/-! ## A130524.P11109109630409363259

`A005843(A391307(n))-∑[A001519(n)]`
-/

namespace A130524.P11109109630409363259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001519 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A391307 n).toNat - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130524.P11109109630409363259

/-!
# A130525: Diagonal immediately above the main diagonal of square array A130523.

The programs for A130525, there is no canonical definition to state claims against.
-/

/-! ## A130525.P443110882477808096

`A130523(2*(n+1)²)`
-/

namespace A130525.P443110882477808096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130523 (2 * (n + 1) ^ 2)

end

end A130525.P443110882477808096

/-! ## A130525.P14425850146677790384

`record[A130523(∑[A014682(n)])]`
-/

namespace A130525.P14425850146677790384
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130523 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130525.P14425850146677790384

/-! ## A130525.P14895068555650416219

`record[A130523(A001105(∑{e}[n+1, #]+1))]`
-/

namespace A130525.P14895068555650416219
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130523 (A001105 (∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130525.P14895068555650416219

/-!
# A130526: A permutation of the integers induced by the lower and upper Wythoff sequences.

The programs for A130526, there is no canonical definition to state claims against.
-/

/-! ## A130526.P17234674144371479062

`Δ[floor(n/ϕ)*n]-n`
-/

namespace A130526.P17234674144371479062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℝ) / Real.goldenRatio⌋ * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n : ℤ)

end

end A130526.P17234674144371479062

/-! ## A130526.P12886610838843334655

`Δ[n*ceil(n/ϕ)-C(n+1, 2)]`
-/

namespace A130526.P12886610838843334655
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℝ) / Real.goldenRatio⌉ - (Nat.choose (n + 1) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130526.P12886610838843334655

/-! ## A130526.P11603700294717900212

`(Δ[n*ceil(n/ϕ)]-(n+1))%(n+1)`
-/

namespace A130526.P11603700294717900212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n - (n + 1 : ℤ)) (n + 1 : ℤ)

end

end A130526.P11603700294717900212

/-! ## A130526.P7968002029069744684

`Δ[n/2*A060145(n)]`
-/

namespace A130526.P7968002029069744684
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A060145 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130526.P7968002029069744684

/-! ## A130526.P13475621757274024332

`-(n-A019444(n+1)+1)`
-/

namespace A130526.P13475621757274024332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((n : ℤ) - A019444 (n + 1) + 1)

end

end A130526.P13475621757274024332

/-! ## A130526.P12083229775735210817

`-xor(A002251(n)-(n+1), -1)`
-/

namespace A130526.P12083229775735210817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (A002251 n - (n + 1 : ℤ)) (-1)

end

end A130526.P12083229775735210817

/-! ## A130526.P15925260079998405907

`Δ[n*ceil(n/ϕ)-A000124(n)]`
-/

namespace A130526.P15925260079998405907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℝ) / Real.goldenRatio⌉ - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130526.P15925260079998405907

/-! ## A130526.P17072544915608979960

`Δ[n*ceil(n/ϕ)-A000217(n)]`
-/

namespace A130526.P17072544915608979960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌈(n : ℝ) / Real.goldenRatio⌉ - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130526.P17072544915608979960

/-! ## A130526.P4297194177592631534

`Δ[A008619(n*A060145(n))]`
-/

namespace A130526.P4297194177592631534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 ((n : ℤ) * A060145 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130526.P4297194177592631534

/-!
# A130527: A permutation of the integers induced by the Beatty sequence for sqrt(2).

The programs for A130527, there is no canonical definition to state claims against.
-/

/-! ## A130527.P13743752749577119365

`Δ[n*floor(n/sqrt(2))]-n`
-/

namespace A130527.P13743752749577119365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ⌊(n : ℝ) / Real.sqrt (2 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n : ℤ)

end

end A130527.P13743752749577119365

/-! ## A130527.P12685669812866937800

`Δ[n*A049474(n)-A000124(n)]`
-/

namespace A130527.P12685669812866937800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A049474 n - A000124 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130527.P12685669812866937800

/-! ## A130527.P13212905266669810795

`Δ[n*A049474(n)-A000217(n)]`
-/

namespace A130527.P13212905266669810795
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A049474 n - A000217 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130527.P13212905266669810795

/-!
# A130529: Column 0 of triangle A130528.

The programs for A130529, there is no canonical definition to state claims against.
-/

/-! ## A130529.P9263612341535773094

`A130528(∑[n])`
-/

namespace A130529.P9263612341535773094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130528 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130529.P9263612341535773094

/-!
# A130530: Column 1 of triangle A130528.

The programs for A130530, there is no canonical definition to state claims against.
-/

/-! ## A130530.P4117623019654825482

`record[A130528(comp[∑[n]])]`
-/

namespace A130530.P4117623019654825482
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130528 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130530.P4117623019654825482

/-! ## A130530.P12366729555993794807

`A130528(∑[n+1]+1)`
-/

namespace A130530.P12366729555993794807
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130528 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A130530.P12366729555993794807

/-! ## A130530.P4763047619078137714

`record[A072233(n)*A130528(n)]`
-/

namespace A130530.P4763047619078137714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072233 n * A130528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130530.P4763047619078137714

/-! ## A130530.P8488457984892997419

`record[A097805(n)*A130528(n)]`
-/

namespace A130530.P8488457984892997419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097805 n * A130528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130530.P8488457984892997419

/-! ## A130530.P15118966888561114400

`record[A130528(n)*A198062(n)]`
-/

namespace A130530.P15118966888561114400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130528 n * A198062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130530.P15118966888561114400

/-!
# A130531: Column 2 of triangle A130528.

The programs for A130531, there is no canonical definition to state claims against.
-/

/-! ## A130531.P11244955437000626641

`A130528(∑[n+2]+3)`
-/

namespace A130531.P11244955437000626641
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130528 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A130531.P11244955437000626641

/-! ## A130531.P5666354281735773924

`record[gcd(A008290(n), A130528(n+4))]`
-/

namespace A130531.P5666354281735773924
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A008290 n) (A130528 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130531.P5666354281735773924

/-! ## A130531.P13105590646809017279

`record[A130528(C(A130535(n)+2, 2)+2)]`
-/

namespace A130531.P13105590646809017279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130528 (Nat.choose (A130535 n + 2).toNat 2 + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130531.P13105590646809017279

/-!
# A130532: a(n) + a(n - 1) is alternatively a square or a cube, a(1) = 1.

The programs for A130532, there is no canonical definition to state claims against.
-/

/-! ## A130532.P12655644631723242135

`A175408(A040000(n)²+n)`
-/

namespace A130532.P12655644631723242135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175408 (A040000 n ^ 2 + (n : ℤ)).toNat

end

end A130532.P12655644631723242135

/-!
# A130533: a(n) = smallest k such that A001358(n+1) = A001358(n) + (A001358(n) mod k), or 0 if no such k exists.

The programs for A130533, there is no canonical definition to state claims against.
-/

/-! ## A130533.P3677329455593956619

`A184728(n+1)/A028310(A184729(n+1))`
-/

namespace A130533.P3677329455593956619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A184728 (n + 1) : ℚ) / (A028310 (A184729 (n + 1)).toNat : ℚ)

end

end A130533.P3677329455593956619

/-!
# A130534: Triangle T(n,k), 0 <= k <= n, read by rows, giving coefficients of the polynomial (x+1)(x+2)...(x+n), expanded in increasing powers of x. T(n,k) is also the unsigned Stirling number |s(n+1, k+1)|, denoting the number of permutations on n+1 elements that contain exactly k+1 cycles.

The programs for A130534, the canonical program `A130534.P14797426639255002639` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130534 has offset 0).

The definition of A130534 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130534.P14797426639255002639

`T(n-1,k-1)+row(n)*T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130534

/-- `T(n-1,k-1)+row(n)*T(n-1,k)` -/
def P14797426639255002639.Spec : Prop :=
  ∀ n, (P14797426639255002639.a n : ℤ) = A130534 n

theorem P14797426639255002639.correct : P14797426639255002639.Spec := by
  intro n
  simp only [A130534]

end A130534

/-! ## A130534.P7373025581203919500

`∑[char[∑[n+1]]]*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A130534.P7373025581203919500
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A130534.P7373025581203919500

namespace A130534

/-- `∑[char[∑[n+1]]]*T(n-1,k)+T(n-1,k-1)` -/
def P7373025581203919500.Spec : Prop :=
  ∀ n, (P7373025581203919500.a n : ℤ) = A130534 n

end A130534

/-! ## A130534.P5148909615017868173

`T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))*row(n)` with `a(0)=1`
-/

namespace A130534.P5148909615017868173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - 2 * SequenceMachineLib.triUp a n) * (SequenceMachineLib.triRow n : ℤ)

end

end A130534.P5148909615017868173

namespace A130534

/-- `T(n-1,k-1)-(T(n-1,k)-2*T(n-1,k))*row(n)` -/
def P5148909615017868173.Spec : Prop :=
  ∀ n, P5148909615017868173.a n = A130534 n

end A130534

/-! ## A130534.P14657027137976769451

`A132393(comp[∑[n]])`
-/

namespace A130534.P14657027137976769451
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132393 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A130534.P14657027137976769451

namespace A130534

/-- `A132393(comp[∑[n]])` -/
def P14657027137976769451.Spec : Prop :=
  ∀ n, P14657027137976769451.a n = A130534 n

end A130534

/-! ## A130534.P1289280984833261998

`abs(A008275(n+1))`
-/

namespace A130534.P1289280984833261998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008275 (n + 1)|

end

end A130534.P1289280984833261998

namespace A130534

/-- `abs(A008275(n+1))` -/
def P1289280984833261998.Spec : Prop :=
  ∀ n, P1289280984833261998.a n = A130534 n

end A130534

/-! ## A130534.P1866122111656590376

`abs(A048994(comp[∑[n]]))`
-/

namespace A130534.P1866122111656590376
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A048994 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)|

end

end A130534.P1866122111656590376

namespace A130534

/-- `abs(A048994(comp[∑[n]]))` -/
def P1866122111656590376.Spec : Prop :=
  ∀ n, P1866122111656590376.a n = A130534 n

end A130534

/-! ## A130534.P17848067543612689667

`A094638(A038722(n+1))`
-/

namespace A130534.P17848067543612689667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094638 (A038722 (n + 1)).toNat

end

end A130534.P17848067543612689667

namespace A130534

/-- `A094638(A038722(n+1))` -/
def P17848067543612689667.Spec : Prop :=
  ∀ n, P17848067543612689667.a n = A130534 n

end A130534

/-! ## A130534.P4753610829927084662

`A008275(n+1)*A097807(n)`
-/

namespace A130534.P4753610829927084662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008275 (n + 1) * A097807 n

end

end A130534.P4753610829927084662

namespace A130534

/-- `A008275(n+1)*A097807(n)` -/
def P4753610829927084662.Spec : Prop :=
  ∀ n, P4753610829927084662.a n = A130534 n

end A130534

/-! ## A130534.P9558145700145043207

`gcd(A000038(n), A008275(n+1))`
-/

namespace A130534.P9558145700145043207
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A008275 (n + 1))

end

end A130534.P9558145700145043207

namespace A130534

/-- `gcd(A000038(n), A008275(n+1))` -/
def P9558145700145043207.Spec : Prop :=
  ∀ n, (P9558145700145043207.a n : ℤ) = A130534 n

end A130534

/-! ## A130534.P9876723595721624477

`lcm(A008275(n+1), A020985(n))`
-/

namespace A130534.P9876723595721624477
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008275 (n + 1)) (A020985 n)

end

end A130534.P9876723595721624477

namespace A130534

/-- `lcm(A008275(n+1), A020985(n))` -/
def P9876723595721624477.Spec : Prop :=
  ∀ n, (P9876723595721624477.a n : ℤ) = A130534 n

end A130534

/-! ## A130534.P10894313029642909268

`A180013(n+2)+A132393(n)-A132393(n+1)`
-/

namespace A130534.P10894313029642909268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180013 (n + 2) + (A132393 n - A132393 (n + 1))

end

end A130534.P10894313029642909268

namespace A130534

/-- `A180013(n+2)+A132393(n)-A132393(n+1)` -/
def P10894313029642909268.Spec : Prop :=
  ∀ n, P10894313029642909268.a n = A130534 n

end A130534

/-! ## A130534.P16367542435133680886

`A028421(n)/A002260(n+1)`
-/

namespace A130534.P16367542435133680886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028421 n : ℚ) / (A002260 (n + 1) : ℚ)

end

end A130534.P16367542435133680886

namespace A130534

/-- `A028421(n)/A002260(n+1)` -/
def P16367542435133680886.Spec : Prop :=
  ∀ n, P16367542435133680886.a n = (A130534 n : ℚ)

end A130534

/-! ## A130534.P17668715497114589561

`A028421(n)/(A002262(n)+1)`
-/

namespace A130534.P17668715497114589561
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028421 n : ℚ) / (A002262 n + 1 : ℚ)

end

end A130534.P17668715497114589561

namespace A130534

/-- `A028421(n)/(A002262(n)+1)` -/
def P17668715497114589561.Spec : Prop :=
  ∀ n, P17668715497114589561.a n = (A130534 n : ℚ)

end A130534

/-! ## A130534.P6983126741344273406

`A008275(n+1)/A143493(n+4)*A049459(n)`
-/

namespace A130534.P6983126741344273406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008275 (n + 1) : ℚ) / (A143493 (n + 4) : ℚ) * (A049459 n : ℚ)

end

end A130534.P6983126741344273406

namespace A130534

/-- `A008275(n+1)/A143493(n+4)*A049459(n)` -/
def P6983126741344273406.Spec : Prop :=
  ∀ n, P6983126741344273406.a n = (A130534 n : ℚ)

end A130534

/-! ## A130534.P7586821913642216206

`A188881(n+1)/A233543(n)`
-/

namespace A130534.P7586821913642216206
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A188881 (n + 1) : ℚ) / (A233543 n : ℚ)

end

end A130534.P7586821913642216206

namespace A130534

/-- `A188881(n+1)/A233543(n)` -/
def P7586821913642216206.Spec : Prop :=
  ∀ n, P7586821913642216206.a n = (A130534 n : ℚ)

end A130534

/-! ## A130534.P15824170301507184477

`A073315(n+1)/A181511(n+1)`
-/

namespace A130534.P15824170301507184477
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073315 (n + 1) : ℚ) / (A181511 (n + 1) : ℚ)

end

end A130534.P15824170301507184477

namespace A130534

/-- `A073315(n+1)/A181511(n+1)` -/
def P15824170301507184477.Spec : Prop :=
  ∀ n, P15824170301507184477.a n = (A130534 n : ℚ)

end A130534

/-! ## A130534.P8136020304172719464

`gcd(A051141(n+1), A395641(n))`
-/

namespace A130534.P8136020304172719464
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051141 (n + 1)) (A395641 n)

end

end A130534.P8136020304172719464

namespace A130534

/-- `gcd(A051141(n+1), A395641(n))` -/
def P8136020304172719464.Spec : Prop :=
  ∀ n, (P8136020304172719464.a n : ℤ) = A130534 n

end A130534

/-! ## A130534.P13524115503872230146

`A056856(n+1)/A076112(n+1)`
-/

namespace A130534.P13524115503872230146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056856 (n + 1) : ℚ) / (A076112 (n + 1) : ℚ)

end

end A130534.P13524115503872230146

namespace A130534

/-- `A056856(n+1)/A076112(n+1)` -/
def P13524115503872230146.Spec : Prop :=
  ∀ n, P13524115503872230146.a n = (A130534 n : ℚ)

end A130534

/-! ## A130534.P3931959158401617618

`gcd(A056856(n+1), A220883(n+1))`
-/

namespace A130534.P3931959158401617618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A056856 (n + 1)) (A220883 (n + 1))

end

end A130534.P3931959158401617618

namespace A130534

/-- `gcd(A056856(n+1), A220883(n+1))` -/
def P3931959158401617618.Spec : Prop :=
  ∀ n, (P3931959158401617618.a n : ℤ) = A130534 n

end A130534

/-! ## A130534.P3955624780971134639

`gcd(A051142(n+1), A051186(n+1))`
-/

namespace A130534.P3955624780971134639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051142 (n + 1)) (A051186 (n + 1))

end

end A130534.P3955624780971134639

namespace A130534

/-- `gcd(A051142(n+1), A051186(n+1))` -/
def P3955624780971134639.Spec : Prop :=
  ∀ n, (P3955624780971134639.a n : ℤ) = A130534 n

end A130534

/-!
# A130535: a(0)=a(1)=1; a(n+2) = a(floor((n+1)/a(n+1))) + a(floor(n/a(n))).

The programs for A130535, the canonical program `A130535.P16434668571189842058` is in `Seq.B000.C022`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130535 has offset 0).

The definition of A130535 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130535.P16434668571189842058

`a(floor((n-1)/a(n-1)))+a(floor((n-2)/a(n-2)))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C022`.
-/

namespace A130535

/-- `a(floor((n-1)/a(n-1)))+a(floor((n-2)/a(n-2)))` -/
def P16434668571189842058.Spec : Prop :=
  ∀ n, (P16434668571189842058.a n : ℤ) = A130535 n

theorem P16434668571189842058.correct : P16434668571189842058.Spec := by
  intro n
  simp only [A130535]

end A130535

/-!
# A130537: Smallest prime number of the form n^x+(n+1)^(x+1) where x >= 0.

The programs for A130537, there is no canonical definition to state claims against.
-/

/-! ## A130537.P17758001908995907342

`(n+1)^A130538(n+1)+(n+2)^(A130538(n+1)+1)`
-/

namespace A130537.P17758001908995907342
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A130538 (n + 1) : ℤ) + (n + 2 : ℚ) ^ (A130538 (n + 1) + 1 : ℤ)

end

end A130537.P17758001908995907342

/-! ## A130537.P5559838098233717670

`A006530(or(A017185(n), A063800(n+3)))`
-/

namespace A130537.P5559838098233717670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (Int.lor (A017185 n) (A063800 (n + 3))).toNat

end

end A130537.P5559838098233717670

/-!
# A130538: a(n) = exponent x of n needed to obtain A130537(n) = n^(a(n)) + (n+1)^(a(n)+1).

The programs for A130538, there is no canonical definition to state claims against.
-/

/-! ## A130538.P17419677666638446933

`n%A004718(A185846(n+1))`
-/

namespace A130538.P17419677666638446933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A004718 (A185846 (n + 1)).toNat)

end

end A130538.P17419677666638446933

/-! ## A130538.P17275009774361152937

`A238794(and(n+7, A227117(n+1)))`
-/

namespace A130538.P17275009774361152937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238794 (Int.land (n + 7 : ℤ) (A227117 (n + 1))).toNat

end

end A130538.P17275009774361152937

/-! ## A130538.P12622238917196036933

`A027191(A336782(n+1))+val(n²+1, 2)`
-/

namespace A130538.P12622238917196036933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027191 (A336782 (n + 1)).toNat + (SequenceMachineLib.valuation (n ^ 2 + 1) 2 : ℤ)

end

end A130538.P12622238917196036933

/-! ## A130538.P5750449324710337424

`A000688(n+4)*A059448(A128457(n+1))`
-/

namespace A130538.P5750449324710337424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000688 (n + 4) * A059448 (A128457 (n + 1)).toNat

end

end A130538.P5750449324710337424

/-! ## A130538.P14347402556352600320

`A316978(n+4)%A049439(A060173(n+3))`
-/

namespace A130538.P14347402556352600320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A316978 (n + 4)) (A049439 (A060173 (n + 3)).toNat)

end

end A130538.P14347402556352600320

/-!
# A130540: Triangle read by rows T(n,k) in which column k lists the terms of A000203 interspersed with (k-1) zeros, 1 <= k <= n.

The programs for A130540, the canonical program `A130540.P14919850813630929249` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130540 has offset 1).

The definition of A130540 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 105 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130540.P14919850813630929249

`∑{d}[A126988(1+n), #]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A130540

/-- `∑{d}[A126988(1+n), #]` -/
def P14919850813630929249.Spec : Prop :=
  ∀ n, (P14919850813630929249.a n : ℤ) = A130540 (n + 1)

theorem P14919850813630929249.correct : P14919850813630929249.Spec := by
  intro n
  simp only [A130540, Nat.add_sub_cancel]

end A130540

/-! ## A130540.P8345083294295675989

`A127099(n+1)/(1+col(n))`
-/

namespace A130540.P8345083294295675989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (1 + SequenceMachineLib.triCol n : ℚ)

end

end A130540.P8345083294295675989

namespace A130540

/-- `A127099(n+1)/(1+col(n))` -/
def P8345083294295675989.Spec : Prop :=
  ∀ n, P8345083294295675989.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P12501556233497836114

`∑{d}[A127013((floor(sqrt(2*n))+1)²-n), #]`
-/

namespace A130540.P12501556233497836114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127013 ((Nat.sqrt (2 * n) + 1) ^ 2 - n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A130540.P12501556233497836114

namespace A130540

/-- `∑{d}[A127013((floor(sqrt(2*n))+1)²-n), #]` -/
def P12501556233497836114.Spec : Prop :=
  ∀ n, (P12501556233497836114.a n : ℤ) = A130540 (n + 1)

end A130540

/-! ## A130540.P10235909868741943963

`A245092(A143315(1+n))`
-/

namespace A130540.P10235909868741943963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245092 (A143315 (1 + n)).toNat

end

end A130540.P10235909868741943963

namespace A130540

/-- `A245092(A143315(1+n))` -/
def P10235909868741943963.Spec : Prop :=
  ∀ n, P10235909868741943963.a n = A130540 (n + 1)

end A130540

/-! ## A130540.P4781280165106030537

`A130208(A286158(n+1))`
-/

namespace A130540.P4781280165106030537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130208 (A286158 (n + 1)).toNat

end

end A130540.P4781280165106030537

namespace A130540

/-- `A130208(A286158(n+1))` -/
def P4781280165106030537.Spec : Prop :=
  ∀ n, P4781280165106030537.a n = A130540 (n + 1)

end A130540

/-! ## A130540.P8065516681592672505

`∑{d}[A037213(A085383(n+1)), #]`
-/

namespace A130540.P8065516681592672505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (A085383 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A130540.P8065516681592672505

namespace A130540

/-- `∑{d}[A037213(A085383(n+1)), #]` -/
def P8065516681592672505.Spec : Prop :=
  ∀ n, (P8065516681592672505.a n : ℤ) = A130540 (n + 1)

end A130540

/-! ## A130540.P4825428275577697471

`∑{d}[A141671(A014132(n+1)), #]`
-/

namespace A130540.P4825428275577697471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141671 (A014132 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A130540.P4825428275577697471

namespace A130540

/-- `∑{d}[A141671(A014132(n+1)), #]` -/
def P4825428275577697471.Spec : Prop :=
  ∀ n, (P4825428275577697471.a n : ℤ) = A130540 (n + 1)

end A130540

/-! ## A130540.P9326408150787217667

`A127099(n+1)/A002260(n+1)`
-/

namespace A130540.P9326408150787217667
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A130540.P9326408150787217667

namespace A130540

/-- `A127099(n+1)/A002260(n+1)` -/
def P9326408150787217667.Spec : Prop :=
  ∀ n, P9326408150787217667.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P9204681737042326364

`A127099(n+1)/(A002262(n)+1)`
-/

namespace A130540.P9204681737042326364
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A002262 n + 1 : ℚ)

end

end A130540.P9204681737042326364

namespace A130540

/-- `A127099(n+1)/(A002262(n)+1)` -/
def P9204681737042326364.Spec : Prop :=
  ∀ n, P9204681737042326364.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P14153260226826506383

`A127099(n+1)/A050873(n+1)`
-/

namespace A130540.P14153260226826506383
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A050873 (n + 1) : ℚ)

end

end A130540.P14153260226826506383

namespace A130540

/-- `A127099(n+1)/A050873(n+1)` -/
def P14153260226826506383.Spec : Prop :=
  ∀ n, P14153260226826506383.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P10845936743486246340

`A127099(n+1)/A112544(n+1)`
-/

namespace A130540.P10845936743486246340
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A112544 (n + 1) : ℚ)

end

end A130540.P10845936743486246340

namespace A130540

/-- `A127099(n+1)/A112544(n+1)` -/
def P10845936743486246340.Spec : Prop :=
  ∀ n, P10845936743486246340.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P4620103114591280092

`A127099(n+1)/A123275(n+1)`
-/

namespace A130540.P4620103114591280092
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A123275 (n + 1) : ℚ)

end

end A130540.P4620103114591280092

namespace A130540

/-- `A127099(n+1)/A123275(n+1)` -/
def P4620103114591280092.Spec : Prop :=
  ∀ n, P4620103114591280092.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P7018644953674773336

`A127481(n+1)/A181538(n+1)`
-/

namespace A130540.P7018644953674773336
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127481 (n + 1) : ℚ) / (A181538 (n + 1) : ℚ)

end

end A130540.P7018644953674773336

namespace A130540

/-- `A127481(n+1)/A181538(n+1)` -/
def P7018644953674773336.Spec : Prop :=
  ∀ n, P7018644953674773336.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P12406370427846560813

`A127099(n+1)/A307662(n+1)`
-/

namespace A130540.P12406370427846560813
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A307662 (n + 1) : ℚ)

end

end A130540.P12406370427846560813

namespace A130540

/-- `A127099(n+1)/A307662(n+1)` -/
def P12406370427846560813.Spec : Prop :=
  ∀ n, P12406370427846560813.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P13019163976260207851

`A127099(n+1)/A334230(n+1)`
-/

namespace A130540.P13019163976260207851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A334230 (n + 1) : ℚ)

end

end A130540.P13019163976260207851

namespace A130540

/-- `A127099(n+1)/A334230(n+1)` -/
def P13019163976260207851.Spec : Prop :=
  ∀ n, P13019163976260207851.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P2431081940482655859

`A127099(n+1)/A357554(n+1)`
-/

namespace A130540.P2431081940482655859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127099 (n + 1) : ℚ) / (A357554 (n + 1) : ℚ)

end

end A130540.P2431081940482655859

namespace A130540

/-- `A127099(n+1)/A357554(n+1)` -/
def P2431081940482655859.Spec : Prop :=
  ∀ n, P2431081940482655859.a n = (A130540 (n + 1) : ℚ)

end A130540

/-! ## A130540.P3075609295662245195

`∑{d}[A127446(n+1)/A050873(n+1), #]`
-/

namespace A130540.P3075609295662245195
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127446 (n + 1) : ℚ) / (A050873 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (SequenceMachineLib.roundAway (f1 n)).natAbs, d

end

end A130540.P3075609295662245195

namespace A130540

/-- `∑{d}[A127446(n+1)/A050873(n+1), #]` -/
def P3075609295662245195.Spec : Prop :=
  ∀ n, (P3075609295662245195.a n : ℤ) = A130540 (n + 1)

end A130540

/-! ## A130540.P14315458102676880902

`A000203(A010766(n+1))*A051731(n+1)`
-/

namespace A130540.P14315458102676880902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A010766 (n + 1)).toNat * A051731 (n + 1)

end

end A130540.P14315458102676880902

namespace A130540

/-- `A000203(A010766(n+1))*A051731(n+1)` -/
def P14315458102676880902.Spec : Prop :=
  ∀ n, P14315458102676880902.a n = A130540 (n + 1)

end A130540

/-! ## A130540.P17444262687648775199

`A000203(A049834(n+1))*A051731(n+1)`
-/

namespace A130540.P17444262687648775199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A049834 (n + 1)).toNat * A051731 (n + 1)

end

end A130540.P17444262687648775199

namespace A130540

/-- `A000203(A049834(n+1))*A051731(n+1)` -/
def P17444262687648775199.Spec : Prop :=
  ∀ n, P17444262687648775199.a n = A130540 (n + 1)

end A130540

/-! ## A130540.P10810081777716284919

`A000203(A051537(n+1))*A051731(n+1)`
-/

namespace A130540.P10810081777716284919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A051537 (n + 1)).toNat * A051731 (n + 1)

end

end A130540.P10810081777716284919

namespace A130540

/-- `A000203(A051537(n+1))*A051731(n+1)` -/
def P10810081777716284919.Spec : Prop :=
  ∀ n, P10810081777716284919.a n = A130540 (n + 1)

end A130540

/-!
# A130542: The maximum absolute value of the L-series coefficient for an elliptic curve.

The programs for A130542, there is no canonical definition to state claims against.
-/

/-! ## A130542.P11985489397378067073

`A356894(A356868(n+2)+A296150(n+3))`
-/

namespace A130542.P11985489397378067073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356894 (A356868 (n + 2) + A296150 (n + 3)).toNat

end

end A130542.P11985489397378067073

/-!
# A130543: Multiplicative persistence of n!.

The programs for A130543, the canonical program `A130543.P6521367802147579919` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130543 has offset 0).

The definition of A130543 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130543.P6521367802147579919

`ogf(x^4/(1-x))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130543

/-- `ogf(x^4/(1-x))` -/
def P6521367802147579919.Spec : Prop :=
  ∀ n, P6521367802147579919.a n = A130543 n

theorem P6521367802147579919.correct : P6521367802147579919.Spec := by
  intro n
  simp only [A130543]

end A130543

/-!
# A130544: Multiplicative persistence of n!!.

The programs for A130544, there is no canonical definition to state claims against.
-/

/-! ## A130544.P3126985671981763615

`gcd(A328114(A329141(n+1)), A329141(n+1))`
-/

namespace A130544.P3126985671981763615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A328114 (A329141 (n + 1)).toNat) (A329141 (n + 1))

end

end A130544.P3126985671981763615

/-!
# A130545: Numerators of 2*Sum_{k=1..n} 1/binomial(2*k,k), n >= 1.

The programs for A130545, there is no canonical definition to state claims against.
-/

/-! ## A130545.P8630727150942035369

`A112097(n+1)+A112053(A112083(n+2))`
-/

namespace A130545.P8630727150942035369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112097 (n + 1) + A112053 (A112083 (n + 2)).toNat

end

end A130545.P8630727150942035369

/-! ## A130545.P8025329294267404045

`A112097(n+1)+A112080(A112091(n))`
-/

namespace A130545.P8025329294267404045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112097 (n + 1) + A112080 (A112091 n).toNat

end

end A130545.P8025329294267404045

/-!
# A130546: Denominators of 2*Sum_{k=1..n} 1/binomial(2*k,k), n >= 1.

The programs for A130546, there is no canonical definition to state claims against.
-/

/-! ## A130546.P7648736882512015559

`A010684(p?[A308927(n)])*A130548(n+1)`
-/

namespace A130546.P7648736882512015559
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308927 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat * A130548 (n + 1)

end

end A130546.P7648736882512015559

/-! ## A130546.P13089064952511952163

`A010684(A182987(n))*A130548(n+1)`
-/

namespace A130546.P13089064952511952163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 (A182987 n).toNat * A130548 (n + 1)

end

end A130546.P13089064952511952163

/-! ## A130546.P4809284253577634574

`A006530(A176763(n+1))*A130548(n+1)`
-/

namespace A130546.P4809284253577634574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A176763 (n + 1)).toNat * A130548 (n + 1)

end

end A130546.P4809284253577634574

/-! ## A130546.P2128095432815984364

`A006530(A130505(n))*A130548(n+1)`
-/

namespace A130546.P2128095432815984364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A130505 n).toNat * A130548 (n + 1)

end

end A130546.P2128095432815984364

/-!
# A130547: Numerators of 6*((Sum_{k=1..n} 1/binomial(2*k,k)) - 1/3), n >= 1.

The programs for A130547, there is no canonical definition to state claims against.
-/

/-! ## A130547.P17382054432855157075

`abs(A130545(n+1)-A004277(A130548(n+1)))`
-/

namespace A130547.P17382054432855157075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130545 (n + 1) - A004277 (A130548 (n + 1)).toNat|

end

end A130547.P17382054432855157075

/-! ## A130547.P17509102809401842577

`A130545(n+1)-A004523(A130546(n+1))`
-/

namespace A130547.P17509102809401842577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130545 (n + 1) - A004523 (A130546 (n + 1)).toNat

end

end A130547.P17509102809401842577

/-!
# A130548: Denominators of 6*(sum(1/binomial(2*k,k),k=1..n)-1/3), n>=1.

The programs for A130548, there is no canonical definition to state claims against.
-/

/-! ## A130548.P10176050196294338891

`lcm(3, A130546(1+n))/3`
-/

namespace A130548.P10176050196294338891
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A130546 (1 + n)) : ℚ) / 3

end

end A130548.P10176050196294338891

/-! ## A130548.P16425839906669312648

`A130546(n+1)/A010684(p?[A308927(n)])`
-/

namespace A130548.P16425839906669312648
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308927 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130546 (n + 1) : ℚ) / (A010684 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat : ℚ)

end

end A130548.P16425839906669312648

/-! ## A130548.P2565516472263913324

`A130546(n+1)/A010684(A182987(n))`
-/

namespace A130548.P2565516472263913324
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130546 (n + 1) : ℚ) / (A010684 (A182987 n).toNat : ℚ)

end

end A130548.P2565516472263913324

/-! ## A130548.P12255540909119699983

`A130546(n+1)/A006530(A176763(n+1))`
-/

namespace A130548.P12255540909119699983
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130546 (n + 1) : ℚ) / (A006530 (A176763 (n + 1)).toNat : ℚ)

end

end A130548.P12255540909119699983

/-!
# A130549: Numerators of partial sums for a series for 2*Zeta(2)/3 = (Pi^2)/9.

The programs for A130549, there is no canonical definition to state claims against.
-/

/-! ## A130549.P1739822532065507465

`A112093(gcd(2, a(n-1))+n)` with `a(0)=1`
-/

namespace A130549.P1739822532065507465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A112093 (Int.gcd 2 (a (n - 1)) + n)

end

end A130549.P1739822532065507465

/-! ## A130549.P11510595561814184679

`or(1, A112093(A087156(1+n)))`
-/

namespace A130549.P11510595561814184679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A112093 (A087156 (1 + n)).toNat)

end

end A130549.P11510595561814184679

/-! ## A130549.P217437637045566899

`A112093(n+1)-2*A000007(n)`
-/

namespace A130549.P217437637045566899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112093 (n + 1) - 2 * A000007 n

end

end A130549.P217437637045566899

/-! ## A130549.P6181425218749380325

`gcd(A084099(2*n), A112093(n+1))`
-/

namespace A130549.P6181425218749380325
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A084099 (2 * n)) (A112093 (n + 1))

end

end A130549.P6181425218749380325

/-! ## A130549.P18096913038450410826

`A112093(n+1)-2*A209229(n²+2)`
-/

namespace A130549.P18096913038450410826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112093 (n + 1) - 2 * A209229 (n ^ 2 + 2)

end

end A130549.P18096913038450410826

/-!
# A130550: Denominators of partial sums for a series for 2*Zeta(2)/3 = (Pi^2)/9.

The programs for A130550, there is no canonical definition to state claims against.
-/

/-! ## A130550.P5862893259335678365

`A134805(1+n)/2`
-/

namespace A130550.P5862893259335678365
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134805 (1 + n) : ℚ) / 2

end

end A130550.P5862893259335678365

/-! ## A130550.P2328331515755582549

`Δ[∑[A134805(n)]/2]`
-/

namespace A130550.P2328331515755582549
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134805 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A130550.P2328331515755582549

/-! ## A130550.P17359707739444515371

`A158515(2*n+1)/2*A112094(n+1)`
-/

namespace A130550.P17359707739444515371
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158515 (2 * n + 1) : ℚ) / 2 * (A112094 (n + 1) : ℚ)

end

end A130550.P17359707739444515371

/-! ## A130550.P11164724914649540660

`A083953(A027719(n+1))/2*A112094(n+1)`
-/

namespace A130550.P11164724914649540660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A083953 (A027719 (n + 1)).toNat : ℚ) / 2 * (A112094 (n + 1) : ℚ)

end

end A130550.P11164724914649540660

/-!
# A130552: Denominators of partial sums for a series of (4/5)*Zeta(3).

The programs for A130552, there is no canonical definition to state claims against.
-/

/-! ## A130552.P991985828657273514

`A007947(A000407(n))*A354401(n+1)`
-/

namespace A130552.P991985828657273514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A000407 n).toNat * A354401 (n + 1)

end

end A130552.P991985828657273514

/-!
# A130553: Numerators of partial sums for a series for 2*Pi*sqrt(3)/9.

The programs for A130553, there is no canonical definition to state claims against.
-/

/-! ## A130553.P18165355082364850968

`A025474(A139827(3*n+5))*A112099(n+1)`
-/

namespace A130553.P18165355082364850968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025474 (A139827 (3 * n + 5)).toNat * A112099 (n + 1)

end

end A130553.P18165355082364850968

/-! ## A130553.P14457105103702774983

`lcm(A025474(A327098(3*n+2)), A112099(n+1))`
-/

namespace A130553.P14457105103702774983
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A025474 (A327098 (3 * n + 2)).toNat) (A112099 (n + 1))

end

end A130553.P14457105103702774983

/-! ## A130553.P17332555896274769384

`A087179(A064708(n+1))*A112099(n+1)`
-/

namespace A130553.P17332555896274769384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (A064708 (n + 1)).toNat * A112099 (n + 1)

end

end A130553.P17332555896274769384

/-! ## A130553.P12500574500597945590

`A087179(A064709(n+1))*A112099(n+1)`
-/

namespace A130553.P12500574500597945590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087179 (A064709 (n + 1)).toNat * A112099 (n + 1)

end

end A130553.P12500574500597945590

/-!
# A130554: Denominators of partial sums for a series for 2*Pi*sqrt(3)/9.

The programs for A130554, there is no canonical definition to state claims against.
-/

/-! ## A130554.P10391509219470969156

`lcm(2, A112100(n+1))/2`
-/

namespace A130554.P10391509219470969156
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A112100 (n + 1)) : ℚ) / 2

end

end A130554.P10391509219470969156

/-! ## A130554.P3882000543921182052

`A112100(n+1)/A112104(A112131(n+1))`
-/

namespace A130554.P3882000543921182052
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A112100 (n + 1) : ℚ) / (A112104 (A112131 (n + 1)).toNat : ℚ)

end

end A130554.P3882000543921182052

/-!
# A130555: Numbers that are sums of sixth powers of two distinct primes.

The programs for A130555, there is no canonical definition to state claims against.
-/

/-! ## A130555.P10627256767135827760

`A329515(A000217(n))*A351194(A339116(n+2))`
-/

namespace A130555.P10627256767135827760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329515 (A000217 n).toNat * A351194 (A339116 (n + 2)).toNat

end

end A130555.P10627256767135827760

/-!
# A130556: A model of the atomic nucleus (Shell model of nucleus). A triangle.

The programs for A130556, there is no canonical definition to state claims against.
-/

/-! ## A130556.P10711767851319362451

`floor(10^A130517(n+1)/9)`
-/

namespace A130556.P10711767851319362451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(10 : ℚ) ^ (A130517 (n + 1) : ℤ) / 9⌋

end

end A130556.P10711767851319362451

/-! ## A130556.P12392292992566528944

`round(10^A004737(2*n+1)/9)`
-/

namespace A130556.P12392292992566528944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((10 : ℚ) ^ (A004737 (2 * n + 1) : ℤ) / 9)

end

end A130556.P12392292992566528944

/-! ## A130556.P13907682831989882180

`A002275(floor(sqrt(8*n+1))%2+abs(round(sqrt(2*(n+1)))²-(2*n+1)))`
-/

namespace A130556.P13907682831989882180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002275 (((Nat.sqrt (8 * n + 1) % 2 : ℕ) : ℤ) + |SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ)) ^ 2 - (2 * n + 1 : ℤ)|).toNat

end

end A130556.P13907682831989882180

/-! ## A130556.P1893279914738627655

`A038713(A140642(n))`
-/

namespace A130556.P1893279914738627655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038713 (A140642 n).toNat

end

end A130556.P1893279914738627655

/-! ## A130556.P8730777303018735107

`A000042(A130517(n+1))`
-/

namespace A130556.P8730777303018735107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000042 (A130517 (n + 1)).toNat

end

end A130556.P8730777303018735107

/-!
# A130559: Coefficients of the v=n member of a family of certain orthogonal polynomials with Diophantine properties.

The programs for A130559, there is no canonical definition to state claims against.
-/

/-! ## A130559.P9511215947732445728

`T(n-1,k-1)-(row(n)+1)*row(n)*T(n-1,k)` with `a(0)=1`
-/

namespace A130559.P9511215947732445728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - ((SequenceMachineLib.triRow n + 1) * SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUp a n

end

end A130559.P9511215947732445728

/-! ## A130559.P16184523186557688368

`A129467(comp[∑[n]])`
-/

namespace A130559.P16184523186557688368
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129467 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A130559.P16184523186557688368

/-! ## A130559.P12791530819030659046

`T(n-1,k-1)-A085380(row(n))*row(n)*T(n-1,k)` with `a(0)=1`
-/

namespace A130559.P12791530819030659046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - A085380 (SequenceMachineLib.triRow n) * (SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUp a n

end

end A130559.P12791530819030659046

/-! ## A130559.P9626684573496631418

`A191936(A099375(n)+1+n)`
-/

namespace A130559.P9626684573496631418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191936 (A099375 n + 1 + (n : ℤ)).toNat

end

end A130559.P9626684573496631418

/-!
# A130560: Numerators of Sheffer a-sequence for Jabotinsky type triangle S2(3):=A035342.

The programs for A130560, there is no canonical definition to state claims against.
-/

/-! ## A130560.P6527849782399622781

`-(n*a(n-1)/and(n, -n))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A130560.P6527849782399622781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  -((n : ℚ) * a (n - 1) / (Int.land (n : ℤ) (-(n : ℤ)) : ℚ))

end

end A130560.P6527849782399622781

/-! ## A130560.P10139314133740806775

`-(a(n-1)*A000265(n))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A130560.P10139314133740806775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  -(a (n - 1) * A000265 n)

end

end A130560.P10139314133740806775

/-! ## A130560.P15239283924106185339

`-(a(n-1)*A276234(n))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A130560.P15239283924106185339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  -(a (n - 1) * A276234 n)

end

end A130560.P15239283924106185339

/-! ## A130560.P3292349744489479716

`-(a(n-1)*A163575(2*n))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A130560.P3292349744489479716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  -(a (n - 1) * A163575 (2 * n))

end

end A130560.P3292349744489479716

/-! ## A130560.P9892871222853781206

`-(a(n-1)*A306546(4*n))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A130560.P9892871222853781206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  -(a (n - 1) * A306546 (4 * n))

end

end A130560.P9892871222853781206

/-!
# A130561: Numbers associated to partitions, used for combinatoric interpretation of Lah triangle numbers A105278; elementary Schur polynomials / functions.

The programs for A130561, there is no canonical definition to state claims against.
-/

/-! ## A130561.P4416170460268259144

`A035206(n)*A179972(n)`
-/

namespace A130561.P4416170460268259144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035206 n * A179972 n

end

end A130561.P4416170460268259144

/-! ## A130561.P17886999748466975653

`A098546(n)*A178886(n)`
-/

namespace A130561.P17886999748466975653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098546 n * A178886 n

end

end A130561.P17886999748466975653

/-! ## A130561.P5303801518822097165

`A178802(n)/A178803(n)`
-/

namespace A130561.P5303801518822097165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178802 n : ℚ) / (A178803 n : ℚ)

end

end A130561.P5303801518822097165

/-! ## A130561.P8283437122975746582

`A036042(n)!/A096162(n)`
-/

namespace A130561.P8283437122975746582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A036042 n).toNat : ℚ) / (A096162 n : ℚ)

end

end A130561.P8283437122975746582

/-! ## A130561.P14083060432674911644

`A178802(n)/A036043(n)!`
-/

namespace A130561.P14083060432674911644
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178802 n : ℚ) / (Nat.factorial (A036043 n).toNat : ℚ)

end

end A130561.P14083060432674911644

/-! ## A130561.P13819624762780714678

`A178801(n)/A096162(n)`
-/

namespace A130561.P13819624762780714678
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178801 n : ℚ) / (A096162 n : ℚ)

end

end A130561.P13819624762780714678

/-!
# A130563: Fourth column (m=3) of the Laguerre-Sonin a=1/2 coefficient triangle.

The programs for A130563, the canonical program `A130563.P1464055983534353776` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130563 has offset 3).

The definition of A130563 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A130757, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A130563.P1464055983534353776

`-A130757(C(n+4, 2)+3)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130563

/-- `-A130757(C(n+4, 2)+3)` -/
def P1464055983534353776.Spec : Prop :=
  ∀ n, P1464055983534353776.a n = A130563 (n + 3)

theorem P1464055983534353776.correct : P1464055983534353776.Spec := by
  intro n
  simp only [A130563, Nat.add_sub_cancel]

end A130563

/-! ## A130563.P16614925585471690020

`A100861((n+4)²+n)`
-/

namespace A130563.P16614925585471690020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100861 ((n + 4) ^ 2 + n)

end

end A130563.P16614925585471690020

namespace A130563

/-- `A100861((n+4)²+n)` -/
def P16614925585471690020.Spec : Prop :=
  ∀ n, P16614925585471690020.a n = A130563 (n + 3)

end A130563

/-! ## A130563.P14417095317273062290

`A001147(n)*A053136(n)`
-/

namespace A130563.P14417095317273062290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001147 n * A053136 n

end

end A130563.P14417095317273062290

namespace A130563

/-- `A001147(n)*A053136(n)` -/
def P14417095317273062290.Spec : Prop :=
  ∀ n, P14417095317273062290.a n = A130563 (n + 3)

end A130563

/-! ## A130563.P8684373822152773773

`abs(A130757(A167614(n+2)))`
-/

namespace A130563.P8684373822152773773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130757 (A167614 (n + 2)).toNat|

end

end A130563.P8684373822152773773

namespace A130563

/-- `abs(A130757(A167614(n+2)))` -/
def P8684373822152773773.Spec : Prop :=
  ∀ n, P8684373822152773773.a n = A130563 (n + 3)

end A130563

/-! ## A130563.P12241756606587926251

`A000580(2*n+7)*A001147(n)`
-/

namespace A130563.P12241756606587926251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000580 (2 * n + 7) * A001147 n

end

end A130563.P12241756606587926251

namespace A130563

/-- `A000580(2*n+7)*A001147(n)` -/
def P12241756606587926251.Spec : Prop :=
  ∀ n, P12241756606587926251.a n = A130563 (n + 3)

end A130563

/-! ## A130563.P1471321583389171676

`A053136(n)/A005408(n)*∏[2*n+1]`
-/

namespace A130563.P1471321583389171676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053136 n : ℚ) / (A005408 n : ℚ) * ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A130563.P1471321583389171676

namespace A130563

/-- `A053136(n)/A005408(n)*∏[2*n+1]` -/
def P1471321583389171676.Spec : Prop :=
  ∀ n, P1471321583389171676.a n = (A130563 (n + 3) : ℚ)

end A130563

/-! ## A130563.P2170981680059590113

`lcm(A001147(n), A130757(A167614(n+2)))`
-/

namespace A130563.P2170981680059590113
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001147 n) (A130757 (A167614 (n + 2)).toNat)

end

end A130563.P2170981680059590113

namespace A130563

/-- `lcm(A001147(n), A130757(A167614(n+2)))` -/
def P2170981680059590113.Spec : Prop :=
  ∀ n, (P2170981680059590113.a n : ℤ) = A130563 (n + 3)

end A130563

/-! ## A130563.P9057620227064022986

`A051580(n)/A000165(n)*A051581(n)`
-/

namespace A130563.P9057620227064022986
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A051580 n : ℚ) / (A000165 n : ℚ) * (A051581 n : ℚ)

end

end A130563.P9057620227064022986

namespace A130563

/-- `A051580(n)/A000165(n)*A051581(n)` -/
def P9057620227064022986.Spec : Prop :=
  ∀ n, P9057620227064022986.a n = (A130563 (n + 3) : ℚ)

end A130563

/-! ## A130563.P6503178778755779093

`∏[A005408(n)]/A005408(n)*A053136(n)`
-/

namespace A130563.P6503178778755779093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A005408 n : ℚ) * (A053136 n : ℚ)

end

end A130563.P6503178778755779093

namespace A130563

/-- `∏[A005408(n)]/A005408(n)*A053136(n)` -/
def P6503178778755779093.Spec : Prop :=
  ∀ n, P6503178778755779093.a n = (A130563 (n + 3) : ℚ)

end A130563

/-! ## A130563.P16751716025963442656

`A001497(eq[7, A002262(n)])`
-/

namespace A130563.P16751716025963442656
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001497 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A130563.P16751716025963442656

namespace A130563

/-- `A001497(eq[7, A002262(n)])` -/
def P16751716025963442656.Spec : Prop :=
  ∀ n, P16751716025963442656.a n = A130563 (n + 3)

end A130563

/-!
# A130564: Member k=5 of a family of generalized Catalan numbers.

The programs for A130564, the canonical program `A130564.P1987062393686318439` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130564 has offset 1).

The definition of A130564 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130564.P1987062393686318439

`5/6*C(6*(n+1), n+1)/(6*(n+1)-1)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130564

/-- `5/6*C(6*(n+1), n+1)/(6*(n+1)-1)` -/
def P1987062393686318439.Spec : Prop :=
  ∀ n, P1987062393686318439.a n = (A130564 (n + 1) : ℚ)

end A130564

/-! ## A130564.P8310286987019601125

`A386379(5*(1+n)-1)`
-/

namespace A130564.P8310286987019601125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386379 (5 * (1 + n) - 1)

end

end A130564.P8310286987019601125

namespace A130564

/-- `A386379(5*(1+n)-1)` -/
def P8310286987019601125.Spec : Prop :=
  ∀ n, P8310286987019601125.a n = A130564 (n + 1)

end A130564

/-! ## A130564.P13325072690374669109

`C(6*n+4, n)/(n+1)`
-/

namespace A130564.P13325072690374669109
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (6 * n + 4) n : ℚ) / (n + 1 : ℚ)

end

end A130564.P13325072690374669109

namespace A130564

/-- `C(6*n+4, n)/(n+1)` -/
def P13325072690374669109.Spec : Prop :=
  ∀ n, P13325072690374669109.a n = (A130564 (n + 1) : ℚ)

end A130564

/-! ## A130564.P14129817275610751111

`A328901(A178572(n+1))`
-/

namespace A130564.P14129817275610751111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328901 (A178572 (n + 1)).toNat

end

end A130564.P14129817275610751111

namespace A130564

/-- `A328901(A178572(n+1))` -/
def P14129817275610751111.Spec : Prop :=
  ∀ n, P14129817275610751111.a n = A130564 (n + 1)

end A130564

/-! ## A130564.P5734377344250559658

`A047996(A178574(n+1))`
-/

namespace A130564.P5734377344250559658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047996 (A178574 (n + 1)).toNat

end

end A130564.P5734377344250559658

namespace A130564

/-- `A047996(A178574(n+1))` -/
def P5734377344250559658.Spec : Prop :=
  ∀ n, P5734377344250559658.a n = A130564 (n + 1)

end A130564

/-!
# A130565: Member k=6 of a family of generalized Catalan numbers.

The programs for A130565, the canonical program `A130565.P16169452952150547104` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130565 has offset 1).

The definition of A130565 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130565.P16169452952150547104

`C(7*(n+1)-2, n+1)/(6*(n+1)-1)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130565

/-- `C(7*(n+1)-2, n+1)/(6*(n+1)-1)` -/
def P16169452952150547104.Spec : Prop :=
  ∀ n, P16169452952150547104.a n = (A130565 (n + 1) : ℚ)

end A130565

/-! ## A130565.P1771752089065352819

`A386380(3*(2*n+1)+2)`
-/

namespace A130565.P1771752089065352819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386380 (3 * (2 * n + 1) + 2)

end

end A130565.P1771752089065352819

namespace A130565

/-- `A386380(3*(2*n+1)+2)` -/
def P1771752089065352819.Spec : Prop :=
  ∀ n, P1771752089065352819.a n = A130565 (n + 1)

end A130565

/-! ## A130565.P3600387493050043673

`A328901(A178574(n+1))`
-/

namespace A130565.P3600387493050043673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328901 (A178574 (n + 1)).toNat

end

end A130565.P3600387493050043673

namespace A130565

/-- `A328901(A178574(n+1))` -/
def P3600387493050043673.Spec : Prop :=
  ∀ n, P3600387493050043673.a n = A130565 (n + 1)

end A130565

/-!
# A130566: Pyramidal 47-gonal numbers.

The programs for A130566, the canonical program `A130566.P1838275945321449503` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130566 has offset 0).

The definition of A130566 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130566.P155787609515569237

`ogf((1+44x)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A130566.P155787609515569237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 44] [1, -4, 6, -4, 1] n

end

end A130566.P155787609515569237

namespace A130566

/-- `ogf((1+44x)/(1-4x+6x^2-4x^3+x^4))` -/
def P155787609515569237.Spec : Prop :=
  ∀ n, P155787609515569237.a n = A130566 n

/-- Found by the tactic `generating_function`. -/
theorem P155787609515569237.correct : P155787609515569237.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130566, Nat.add_sub_cancel, A130566.P155787609515569237.a, A130566.P1838275945321449503.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130566

/-! ## A130566.P7444438250116736447

`(15*n+1)*(n+2)*(n+1)/2`
-/

namespace A130566.P7444438250116736447
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((15 * n + 1) * (n + 2) * (n + 1) : ℚ) / 2

end

end A130566.P7444438250116736447

namespace A130566

/-- `(15*n+1)*(n+2)*(n+1)/2` -/
def P7444438250116736447.Spec : Prop :=
  ∀ n, P7444438250116736447.a n = (A130566 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P7444438250116736447.correct : P7444438250116736447.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A130566, Nat.add_sub_cancel, A130566.P7444438250116736447.a, A130566.P1838275945321449503.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A130566, Nat.add_sub_cancel, A130566.P7444438250116736447.a, A130566.P1838275945321449503.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A130566

/-! ## A130566.P1838275945321449503

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=48, a(2)=186, a(3)=460`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130566

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1838275945321449503.Spec : Prop :=
  ∀ n, P1838275945321449503.a n = A130566 n

theorem P1838275945321449503.correct : P1838275945321449503.Spec := by
  intro n
  simp only [A130566]

end A130566

/-! ## A130566.P1986963493631208056

`(15*n+1)*A000217(n+1)`
-/

namespace A130566.P1986963493631208056
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (15 * n + 1 : ℤ) * A000217 (n + 1)

end

end A130566.P1986963493631208056

namespace A130566

/-- `(15*n+1)*A000217(n+1)` -/
def P1986963493631208056.Spec : Prop :=
  ∀ n, P1986963493631208056.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1986963493631208056.correct : P1986963493631208056.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P1986963493631208056.a, A130566.P1838275945321449503.a] [A000217, A000217.P10269402890581615239.a]

end A130566

/-! ## A130566.P4463099069184371342

`∑[∑[a(n-1)+45]]` with `a(0)=1`
-/

namespace A130566.P4463099069184371342
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + 45

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130566.P4463099069184371342

namespace A130566

/-- `∑[∑[a(n-1)+45]]` -/
def P4463099069184371342.Spec : Prop :=
  ∀ n, (P4463099069184371342.a n : ℤ) = A130566 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4463099069184371342.correct : P4463099069184371342.Spec := by
  sequence_tactic Tactics.keepers_merged [A130566] [A130566.P4463099069184371342.f2, A130566.P4463099069184371342.f1, A130566.P4463099069184371342.a, A130566.P1838275945321449503.a] []

end A130566

/-! ## A130566.P6495426072647927529

`∑[A095311(n+1)]`
-/

namespace A130566.P6495426072647927529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095311 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130566.P6495426072647927529

namespace A130566

/-- `∑[A095311(n+1)]` -/
def P6495426072647927529.Spec : Prop :=
  ∀ n, P6495426072647927529.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6495426072647927529.correct : P6495426072647927529.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P6495426072647927529.f1, A130566.P6495426072647927529.a, A130566.P1838275945321449503.a] [A095311, A095311.P3550198571911546525.a]

end A130566

/-! ## A130566.P13967721976271011614

`∑[A129428(n)-n²]`
-/

namespace A130566.P13967721976271011614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129428 n - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130566.P13967721976271011614

namespace A130566

/-- `∑[A129428(n)-n²]` -/
def P13967721976271011614.Spec : Prop :=
  ∀ n, P13967721976271011614.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13967721976271011614.correct : P13967721976271011614.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P13967721976271011614.f1, A130566.P13967721976271011614.a, A130566.P1838275945321449503.a] [A129428, A129428.P13335144654664707126.a]

end A130566

/-! ## A130566.P753462248156555254

`2*A256645(n+1)-A000292(n+1)`
-/

namespace A130566.P753462248156555254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A256645 (n + 1) - A000292 (n + 1)

end

end A130566.P753462248156555254

namespace A130566

/-- `2*A256645(n+1)-A000292(n+1)` -/
def P753462248156555254.Spec : Prop :=
  ∀ n, P753462248156555254.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P753462248156555254.correct : P753462248156555254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P753462248156555254.a, A130566.P1838275945321449503.a] [A000292, A000292.P18322089543142633594.a, A256645, A256645.P2769046030559513140.a]

end A130566

/-! ## A130566.P15177285645160481171

`2*A256646(n+1)-A002411(n+1)`
-/

namespace A130566.P15177285645160481171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A256646 (n + 1) - A002411 (n + 1)

end

end A130566.P15177285645160481171

namespace A130566

/-- `2*A256646(n+1)-A002411(n+1)` -/
def P15177285645160481171.Spec : Prop :=
  ∀ n, P15177285645160481171.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15177285645160481171.correct : P15177285645160481171.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P15177285645160481171.a, A130566.P1838275945321449503.a] [A002411, A002411.P3000284336972342338.a, A256646, A256646.P18366836819213321195.a]

end A130566

/-! ## A130566.P6421967943217378795

`2*A256647(n+1)-A002413(n+1)`
-/

namespace A130566.P6421967943217378795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A256647 (n + 1) - A002413 (n + 1)

end

end A130566.P6421967943217378795

namespace A130566

/-- `2*A256647(n+1)-A002413(n+1)` -/
def P6421967943217378795.Spec : Prop :=
  ∀ n, P6421967943217378795.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6421967943217378795.correct : P6421967943217378795.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P6421967943217378795.a, A130566.P1838275945321449503.a] [A002413, A002413.P712612398417191463.a, A256647, A256647.P12070274261931262003.a]

end A130566

/-! ## A130566.P5509010244949976228

`A051871(n+1)+n*A022272(n+1)`
-/

namespace A130566.P5509010244949976228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051871 (n + 1) + (n : ℤ) * A022272 (n + 1)

end

end A130566.P5509010244949976228

namespace A130566

/-- `A051871(n+1)+n*A022272(n+1)` -/
def P5509010244949976228.Spec : Prop :=
  ∀ n, P5509010244949976228.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5509010244949976228.correct : P5509010244949976228.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P5509010244949976228.a, A130566.P1838275945321449503.a] [A022272, A022272.P12488576985694989628.a, A051871, A051871.P17734771156437103142.a]

end A130566

/-! ## A130566.P6461682994717312636

`A051875(n+1)+n*A152734(n+1)`
-/

namespace A130566.P6461682994717312636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051875 (n + 1) + (n : ℤ) * A152734 (n + 1)

end

end A130566.P6461682994717312636

namespace A130566

/-- `A051875(n+1)+n*A152734(n+1)` -/
def P6461682994717312636.Spec : Prop :=
  ∀ n, P6461682994717312636.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6461682994717312636.correct : P6461682994717312636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P6461682994717312636.a, A130566.P1838275945321449503.a] [A051875, A051875.P4877701948217654249.a, A152734, A152734.P5361139759362888017.a]

end A130566

/-! ## A130566.P5900111974193263475

`A256649(n+1)+n*A028896(n+1)`
-/

namespace A130566.P5900111974193263475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256649 (n + 1) + (n : ℤ) * A028896 (n + 1)

end

end A130566.P5900111974193263475

namespace A130566

/-- `A256649(n+1)+n*A028896(n+1)` -/
def P5900111974193263475.Spec : Prop :=
  ∀ n, P5900111974193263475.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5900111974193263475.correct : P5900111974193263475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P5900111974193263475.a, A130566.P1838275945321449503.a] [A028896, A028896.P3776891904721443318.a, A256649, A256649.P16900477846513486277.a]

end A130566

/-! ## A130566.P7557447133751772012

`A256645(n+1)+A256646(n+1)-A000330(n+1)`
-/

namespace A130566.P7557447133751772012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256645 (n + 1) + (A256646 (n + 1) - A000330 (n + 1))

end

end A130566.P7557447133751772012

namespace A130566

/-- `A256645(n+1)+A256646(n+1)-A000330(n+1)` -/
def P7557447133751772012.Spec : Prop :=
  ∀ n, P7557447133751772012.a n = A130566 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7557447133751772012.correct : P7557447133751772012.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130566] [A130566.P7557447133751772012.a, A130566.P1838275945321449503.a] [A000330, A000330.P6574240937923917945.a, A256645, A256645.P2769046030559513140.a, A256646, A256646.P18366836819213321195.a]

end A130566

/-!
# A130567: Expansion of x*(2 - 7*x + 2*x^2)/((1-x)*(1-4*x)*(1-2*x)).

The programs for A130567, the canonical program `A130567.P9033483095238184059` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130567 has offset 1).

The definition of A130567 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((2-7x+2x^2)/(1-7x+14x^2-8x^3))` (program `A130567.P9033483095238184059`, by `A130567.P9033483095238184059.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130567.P9033483095238184059

`ogf((2-7x+2x^2)/(1-7x+14x^2-8x^3))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130567

/-- `ogf((2-7x+2x^2)/(1-7x+14x^2-8x^3))` -/
def P9033483095238184059.Spec : Prop :=
  ∀ n, P9033483095238184059.a n = A130567 (n + 1)

theorem P9033483095238184059.correct : P9033483095238184059.Spec := by
  intro n
  simp only [A130567, Nat.add_sub_cancel]

end A130567

/-! ## A130567.P10980412088599338560

`2^(2*n-1)+2*a(n-1)+1` with `a(0)=2`
-/

namespace A130567.P10980412088599338560
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2] fun n a =>
  (2 : ℚ) ^ ((2 * n : ℤ) - 1 : ℤ) + 2 * a (n - 1) + 1

end

end A130567.P10980412088599338560

namespace A130567

/-- `2^(2*n-1)+2*a(n-1)+1` -/
def P10980412088599338560.Spec : Prop :=
  ∀ n, P10980412088599338560.a n = (A130567 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P10980412088599338560.correct : P10980412088599338560.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130567, Nat.add_sub_cancel, A130567.P10980412088599338560.a, A130567.P9033483095238184059.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130567

/-! ## A130567.P4695855737262934849

`(1+2^n)²-2`
-/

namespace A130567.P4695855737262934849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((1 + 2 ^ n) ^ 2 : ℤ) - 2

end

end A130567.P4695855737262934849

namespace A130567

/-- `(1+2^n)²-2` -/
def P4695855737262934849.Spec : Prop :=
  ∀ n, P4695855737262934849.a n = A130567 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4695855737262934849.correct : P4695855737262934849.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130567, Nat.add_sub_cancel, A130567.P4695855737262934849.a, A130567.P9033483095238184059.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130567

/-! ## A130567.P17690404372079156555

`abs(2-xor(1, 2^n)²)`
-/

namespace A130567.P17690404372079156555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (Nat.xor 1 (2 ^ n) ^ 2 : ℤ)|

end

end A130567.P17690404372079156555

namespace A130567

/-- `abs(2-xor(1, 2^n)²)` -/
def P17690404372079156555.Spec : Prop :=
  ∀ n, P17690404372079156555.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P8196118485411607403

`∑[ogf((2-7x+2x^2)/(1-6x+8x^2))]`
-/

namespace A130567.P8196118485411607403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -7, 2] [1, -6, 8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130567.P8196118485411607403

namespace A130567

/-- `∑[ogf((2-7x+2x^2)/(1-6x+8x^2))]` -/
def P8196118485411607403.Spec : Prop :=
  ∀ n, P8196118485411607403.a n = A130567 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P8196118485411607403.correct : P8196118485411607403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130567, Nat.add_sub_cancel, A130567.P8196118485411607403.f1, A130567.P8196118485411607403.a, A130567.P9033483095238184059.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -7, 2] [1, -7, 14, -8] [1] [1, -7, 14, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [2, -7, 2] [1, -6, 8] [1] [1, -6, 8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A130567

/-! ## A130567.P4463667093360029251

`xor(4^n, or(2, ∑[2^n]))`
-/

namespace A130567.P4463667093360029251
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (4 ^ n) (Nat.lor 2 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A130567.P4463667093360029251

namespace A130567

/-- `xor(4^n, or(2, ∑[2^n]))` -/
def P4463667093360029251.Spec : Prop :=
  ∀ n, (P4463667093360029251.a n : ℤ) = A130567 (n + 1)

end A130567

/-! ## A130567.P13104501955800187482

`∑[2*a(n-1)]²-2` with `a(0)=2, a(1)=1`
-/

namespace A130567.P13104501955800187482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 2

end

end A130567.P13104501955800187482

namespace A130567

/-- `∑[2*a(n-1)]²-2` -/
def P13104501955800187482.Spec : Prop :=
  ∀ n, P13104501955800187482.a n = A130567 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P13104501955800187482.correct : P13104501955800187482.Spec := by
  sequence_tactic Tactics.keepers_merged [A130567] [A130567.P13104501955800187482.f1, A130567.P13104501955800187482.a, A130567.P9033483095238184059.a] []

end A130567

/-! ## A130567.P7943880447785518175

`∑[2*a(n-1)]+4^n` with `a(0)=1`
-/

namespace A130567.P7943880447785518175
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 ^ n

end

end A130567.P7943880447785518175

namespace A130567

/-- `∑[2*a(n-1)]+4^n` -/
def P7943880447785518175.Spec : Prop :=
  ∀ n, (P7943880447785518175.a n : ℤ) = A130567 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7943880447785518175.correct : P7943880447785518175.Spec := by
  sequence_tactic Tactics.keepers_merged [A130567] [A130567.P7943880447785518175.f1, A130567.P7943880447785518175.a, A130567.P9033483095238184059.a] []

end A130567

/-! ## A130567.P6621361156690186161

`∑[4*a(n-1)-2^n]` with `a(0)=2, a(1)=5`
-/

namespace A130567.P6621361156690186161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 5] fun n f1 =>
  4 * f1 (n - 1) - (2 ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130567.P6621361156690186161

namespace A130567

/-- `∑[4*a(n-1)-2^n]` -/
def P6621361156690186161.Spec : Prop :=
  ∀ n, P6621361156690186161.a n = A130567 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6621361156690186161.correct : P6621361156690186161.Spec := by
  sequence_tactic Tactics.keepers_merged [A130567] [A130567.P6621361156690186161.f1, A130567.P6621361156690186161.a, A130567.P9033483095238184059.a] []

end A130567

/-! ## A130567.P494811059840172473

`4*a(n-1)+3-2^(n+1)` with `a(0)=2`
-/

namespace A130567.P494811059840172473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  4 * a (n - 1) + 3 - (2 ^ (n + 1) : ℤ)

end

end A130567.P494811059840172473

namespace A130567

/-- `4*a(n-1)+3-2^(n+1)` -/
def P494811059840172473.Spec : Prop :=
  ∀ n, P494811059840172473.a n = A130567 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P494811059840172473.correct : P494811059840172473.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130567, Nat.add_sub_cancel, A130567.P494811059840172473.a, A130567.P9033483095238184059.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130567

/-! ## A130567.P8351382632231369907

`∑[a(n-1)+a(n-1)]²-2` with `a(0)=2, a(1)=1`
-/

namespace A130567.P8351382632231369907
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - 2

end

end A130567.P8351382632231369907

namespace A130567

/-- `∑[a(n-1)+a(n-1)]²-2` -/
def P8351382632231369907.Spec : Prop :=
  ∀ n, P8351382632231369907.a n = A130567 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P8351382632231369907.correct : P8351382632231369907.Spec := by
  sequence_tactic Tactics.offset_window_closers [A130567] [A130567.P8351382632231369907.f1, A130567.P8351382632231369907.a, A130567.P9033483095238184059.a] []

end A130567

/-! ## A130567.P2926431774623365805

`∑[a(n-1)+a(n-1)]+4^n` with `a(0)=1`
-/

namespace A130567.P2926431774623365805
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 4 ^ n

end

end A130567.P2926431774623365805

namespace A130567

/-- `∑[a(n-1)+a(n-1)]+4^n` -/
def P2926431774623365805.Spec : Prop :=
  ∀ n, (P2926431774623365805.a n : ℤ) = A130567 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P2926431774623365805.correct : P2926431774623365805.Spec := by
  sequence_tactic Tactics.offset_window_closers [A130567] [A130567.P2926431774623365805.f1, A130567.P2926431774623365805.a, A130567.P9033483095238184059.a] []

end A130567

/-! ## A130567.P12721738267614785877

`or(2^n+4^n, ∑[floor(2^(n-1))])`
-/

namespace A130567.P12721738267614785877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (2 ^ n + 4 ^ n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130567.P12721738267614785877

namespace A130567

/-- `or(2^n+4^n, ∑[floor(2^(n-1))])` -/
def P12721738267614785877.Spec : Prop :=
  ∀ n, P12721738267614785877.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P14392496387456231605

`xor(2^n+4^n, ∑[floor(2^(n-1))])`
-/

namespace A130567.P14392496387456231605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 ^ n + 4 ^ n : ℤ) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130567.P14392496387456231605

namespace A130567

/-- `xor(2^n+4^n, ∑[floor(2^(n-1))])` -/
def P14392496387456231605.Spec : Prop :=
  ∀ n, P14392496387456231605.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P4628896204048444900

`abs(2-A028400(n))`
-/

namespace A130567.P4628896204048444900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A028400 n|

end

end A130567.P4628896204048444900

namespace A130567

/-- `abs(2-A028400(n))` -/
def P4628896204048444900.Spec : Prop :=
  ∀ n, P4628896204048444900.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P18011678125636123917

`abs(2-A000051(n)²)`
-/

namespace A130567.P18011678125636123917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A000051 n ^ 2|

end

end A130567.P18011678125636123917

namespace A130567

/-- `abs(2-A000051(n)²)` -/
def P18011678125636123917.Spec : Prop :=
  ∀ n, P18011678125636123917.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P14361671305810529466

`record[A052552(n)²-2]`
-/

namespace A130567.P14361671305810529466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052552 n ^ 2 - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130567.P14361671305810529466

namespace A130567

/-- `record[A052552(n)²-2]` -/
def P14361671305810529466.Spec : Prop :=
  ∀ n, P14361671305810529466.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P17873984304003542484

`abs(2-(A000079(n)+1)²)`
-/

namespace A130567.P17873984304003542484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A000079 n + 1) ^ 2|

end

end A130567.P17873984304003542484

namespace A130567

/-- `abs(2-(A000079(n)+1)²)` -/
def P17873984304003542484.Spec : Prop :=
  ∀ n, P17873984304003542484.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P7957045968317633635

`abs(2-(A000225(n)+2)²)`
-/

namespace A130567.P7957045968317633635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A000225 n + 2) ^ 2|

end

end A130567.P7957045968317633635

namespace A130567

/-- `abs(2-(A000225(n)+2)²)` -/
def P7957045968317633635.Spec : Prop :=
  ∀ n, P7957045968317633635.a n = A130567 (n + 1)

end A130567

/-! ## A130567.P8455627011657670649

`abs(2-∑{d}[-a(n-1), A000005(#)^n])` with `a(0)=6`
-/

namespace A130567.P8455627011657670649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  -f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ∑ d ∈ Nat.divisors (f1 n).natAbs, A000005 d ^ n|

end

end A130567.P8455627011657670649

namespace A130567

/-- `abs(2-∑{d}[-a(n-1), A000005(#)^n])` -/
def P8455627011657670649.Spec : Prop :=
  ∀ n, P8455627011657670649.a n = A130567 (n + 1)

end A130567

/-!
# A130568: Generalized Beatty sequence 1+2*floor(n*phi), which contains infinitely many primes.

The programs for A130568, the canonical program `A130568.P15557830323958427983` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130568 has offset 0).

The definition of A130568 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `1+2*floor(n*ϕ)` (program `A130568.P15557830323958427983`, by `A130568.P15557830323958427983.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A130568.P15557830323958427983

`1+2*floor(n*ϕ)`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130568

/-- `1+2*floor(n*ϕ)` -/
def P15557830323958427983.Spec : Prop :=
  ∀ n, P15557830323958427983.a n = A130568 n

theorem P15557830323958427983.correct : P15557830323958427983.Spec := by
  intro n
  simp only [A130568]

end A130568

/-! ## A130568.P6128789260587723791

`fp[ceil(n/2)/ϕ]`
-/

namespace A130568.P6128789260587723791
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (⌈(n : ℚ) / 2⌉ : ℝ) / Real.goldenRatio

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A130568.P6128789260587723791

namespace A130568

/-- `fp[ceil(n/2)/ϕ]` -/
def P6128789260587723791.Spec : Prop :=
  ∀ n, (P6128789260587723791.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P14276958160024056407

`or(1, floor(2*ϕ*n))`
-/

namespace A130568.P14276958160024056407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ⌊2 * (Real.goldenRatio * (n : ℝ))⌋

end

end A130568.P14276958160024056407

namespace A130568

/-- `or(1, floor(2*ϕ*n))` -/
def P14276958160024056407.Spec : Prop :=
  ∀ n, P14276958160024056407.a n = A130568 n

end A130568

/-! ## A130568.P13286487068795402968

`xor(1, 2*floor(ϕ*n))`
-/

namespace A130568.P13286487068795402968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (2 * ⌊Real.goldenRatio * (n : ℝ)⌋)

end

end A130568.P13286487068795402968

namespace A130568

/-- `xor(1, 2*floor(ϕ*n))` -/
def P13286487068795402968.Spec : Prop :=
  ∀ n, P13286487068795402968.a n = A130568 n

end A130568

/-! ## A130568.P1964776363597327895

`∑[runs[ceil(ceil(n/2)/ϕ)]]`
-/

namespace A130568.P1964776363597327895
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(⌈(n : ℚ) / 2⌉ : ℝ) / Real.goldenRatio⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130568.P1964776363597327895

namespace A130568

/-- `∑[runs[ceil(ceil(n/2)/ϕ)]]` -/
def P1964776363597327895.Spec : Prop :=
  ∀ n, (P1964776363597327895.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P12500125640270139994

`round(6*(floor(ϕ*n)-cos(2))/3)`
-/

namespace A130568.P12500125640270139994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (6 * (((⌊Real.goldenRatio * (n : ℝ)⌋ : ℝ) - Real.cos (2 : ℝ)) / 3))

end

end A130568.P12500125640270139994

namespace A130568

/-- `round(6*(floor(ϕ*n)-cos(2))/3)` -/
def P12500125640270139994.Spec : Prop :=
  ∀ n, P12500125640270139994.a n = A130568 n

end A130568

/-! ## A130568.P18359533050593780437

`∑[2*a(Δ[floor((n-1)/ϕ)])]` with `a(0)=1`
-/

namespace A130568.P18359533050593780437
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℝ) / Real.goldenRatio⌋

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * f1 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130568.P18359533050593780437

namespace A130568

/-- `∑[2*a(Δ[floor((n-1)/ϕ)])]` -/
def P18359533050593780437.Spec : Prop :=
  ∀ n, (P18359533050593780437.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P8267862533624533740

`abs(or(1, ceil(ϕ*(2*n+1-ϕ))))`
-/

namespace A130568.P8267862533624533740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 1 ⌈Real.goldenRatio * ((2 * n + 1 : ℝ) - Real.goldenRatio)⌉|

end

end A130568.P8267862533624533740

namespace A130568

/-- `abs(or(1, ceil(ϕ*(2*n+1-ϕ))))` -/
def P8267862533624533740.Spec : Prop :=
  ∀ n, P8267862533624533740.a n = A130568 n

end A130568

/-! ## A130568.P5260390462674622869

`abs(1-2*A004956(n))`
-/

namespace A130568.P5260390462674622869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - 2 * A004956 n|

end

end A130568.P5260390462674622869

namespace A130568

/-- `abs(1-2*A004956(n))` -/
def P5260390462674622869.Spec : Prop :=
  ∀ n, P5260390462674622869.a n = A130568 n

end A130568

/-! ## A130568.P633905844869993464

`A188012(n+1)%A284624(n+1)`
-/

namespace A130568.P633905844869993464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A188012 (n + 1)) (A284624 (n + 1))

end

end A130568.P633905844869993464

namespace A130568

/-- `A188012(n+1)%A284624(n+1)` -/
def P633905844869993464.Spec : Prop :=
  ∀ n, P633905844869993464.a n = A130568 n

end A130568

/-! ## A130568.P8534271830723362050

`∪[A075318(n+1), A288713(n+1)]`
-/

namespace A130568.P8534271830723362050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075318 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288713 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A130568.P8534271830723362050

namespace A130568

/-- `∪[A075318(n+1), A288713(n+1)]` -/
def P8534271830723362050.Spec : Prop :=
  ∀ n, (P8534271830723362050.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P3945791633487524938

`A005408(floor(ϕ*n))`
-/

namespace A130568.P3945791633487524938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 ⌊Real.goldenRatio * (n : ℝ)⌋.toNat

end

end A130568.P3945791633487524938

namespace A130568

/-- `A005408(floor(ϕ*n))` -/
def P3945791633487524938.Spec : Prop :=
  ∀ n, P3945791633487524938.a n = A130568 n

end A130568

/-! ## A130568.P7711874559910845467

`A004273(A026351(n))`
-/

namespace A130568.P7711874559910845467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A026351 n).toNat

end

end A130568.P7711874559910845467

namespace A130568

/-- `A004273(A026351(n))` -/
def P7711874559910845467.Spec : Prop :=
  ∀ n, P7711874559910845467.a n = A130568 n

end A130568

/-! ## A130568.P10674986547191906998

`A004274(A189662(n+1))`
-/

namespace A130568.P10674986547191906998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (A189662 (n + 1)).toNat

end

end A130568.P10674986547191906998

namespace A130568

/-- `A004274(A189662(n+1))` -/
def P10674986547191906998.Spec : Prop :=
  ∀ n, P10674986547191906998.a n = A130568 n

end A130568

/-! ## A130568.P9233912594766710335

`A060747(A026352(n)-n)`
-/

namespace A130568.P9233912594766710335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 (A026352 n - (n : ℤ)).toNat

end

end A130568.P9233912594766710335

namespace A130568

/-- `A060747(A026352(n)-n)` -/
def P9233912594766710335.Spec : Prop :=
  ∀ n, P9233912594766710335.a n = A130568 n

end A130568

/-! ## A130568.P11440715468269551131

`∩[2*n+1, A187580(n+1)]`
-/

namespace A130568.P11440715468269551131
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187580 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130568.P11440715468269551131

namespace A130568

/-- `∩[2*n+1, A187580(n+1)]` -/
def P11440715468269551131.Spec : Prop :=
  ∀ n, (P11440715468269551131.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P11171038535560659682

`∩[A187580(n+1), A004273(n)]`
-/

namespace A130568.P11171038535560659682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130568.P11171038535560659682

namespace A130568

/-- `∩[A187580(n+1), A004273(n)]` -/
def P11171038535560659682.Spec : Prop :=
  ∀ n, (P11171038535560659682.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P11199197170709225811

`∩[A187580(n+1), A317439(n+1)]`
-/

namespace A130568.P11199197170709225811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187580 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317439 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130568.P11199197170709225811

namespace A130568

/-- `∩[A187580(n+1), A317439(n+1)]` -/
def P11199197170709225811.Spec : Prop :=
  ∀ n, (P11199197170709225811.a n : ℤ) = A130568 n

end A130568

/-! ## A130568.P4004368879686925099

`A001961(A026352(n))`
-/

namespace A130568.P4004368879686925099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001961 (A026352 n).toNat

end

end A130568.P4004368879686925099

namespace A130568

/-- `A001961(A026352(n))` -/
def P4004368879686925099.Spec : Prop :=
  ∀ n, P4004368879686925099.a n = A130568 n

end A130568

/-!
# A130569: Numbers of the form k*2^m + 1 for k odd, m >=1, that are not Proth numbers (A080075) (2^m <= k).

The programs for A130569, the canonical program `A130569.P10707048674230502808` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130569 has offset 1).

The definition of A130569 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130569.P10707048674230502808

`2*lt[2*and(n, -n)², n]+1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130569

/-- `2*lt[2*and(n, -n)², n]+1` -/
def P10707048674230502808.Spec : Prop :=
  ∀ n, (P10707048674230502808.a n : ℤ) = A130569 (n + 1)

theorem P10707048674230502808.correct : P10707048674230502808.Spec := by
  intro n
  simp only [A130569, Nat.add_sub_cancel]

end A130569

/-! ## A130569.P9418127664827090619

`2*lt[xor(n, -n)², 2*n]+1`
-/

namespace A130569.P9418127664827090619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A130569.P9418127664827090619

namespace A130569

/-- `2*lt[xor(n, -n)², 2*n]+1` -/
def P9418127664827090619.Spec : Prop :=
  ∀ n, (P9418127664827090619.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P16364472749662460273

`or(1, 2*lt[2*and(n, -n)², n])`
-/

namespace A130569.P16364472749662460273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.land (n : ℤ) (-(n : ℤ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130569.P16364472749662460273

namespace A130569

/-- `or(1, 2*lt[2*and(n, -n)², n])` -/
def P16364472749662460273.Spec : Prop :=
  ∀ n, (P16364472749662460273.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P13575059815424467232

`xor(1, 2*lt[2*and(n, -n)², n])`
-/

namespace A130569.P13575059815424467232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * Int.land (n : ℤ) (-(n : ℤ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130569.P13575059815424467232

namespace A130569

/-- `xor(1, 2*lt[2*and(n, -n)², n])` -/
def P13575059815424467232.Spec : Prop :=
  ∀ n, (P13575059815424467232.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P16293484206094371727

`or(1, 2*lt[xor(n, -n)², 2*n])`
-/

namespace A130569.P16293484206094371727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130569.P16293484206094371727

namespace A130569

/-- `or(1, 2*lt[xor(n, -n)², 2*n])` -/
def P16293484206094371727.Spec : Prop :=
  ∀ n, (P16293484206094371727.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P1260518457350160347

`xor(1, 2*lt[xor(n, -n)², 2*n])`
-/

namespace A130569.P1260518457350160347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ)) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130569.P1260518457350160347

namespace A130569

/-- `xor(1, 2*lt[xor(n, -n)², 2*n])` -/
def P1260518457350160347.Spec : Prop :=
  ∀ n, (P1260518457350160347.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P4307667354937705668

`2*(lt[xor(n, n+1), round(sqrt(2*n))]+1)+1`
-/

namespace A130569.P4307667354937705668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) + 1

end

end A130569.P4307667354937705668

namespace A130569

/-- `2*(lt[xor(n, n+1), round(sqrt(2*n))]+1)+1` -/
def P4307667354937705668.Spec : Prop :=
  ∀ n, (P4307667354937705668.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P10949546057767921148

`2*lt[and(1-2*n, 2*n)², 2*n]+1`
-/

namespace A130569.P10949546057767921148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 - (2 * n : ℤ)) (2 * n : ℤ) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A130569.P10949546057767921148

namespace A130569

/-- `2*lt[and(1-2*n, 2*n)², 2*n]+1` -/
def P10949546057767921148.Spec : Prop :=
  ∀ n, (P10949546057767921148.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P6278799520039387169

`xor(1, 2*lt[and(1-2*n, 2*n)², 2*n])`
-/

namespace A130569.P6278799520039387169
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (1 - (2 * n : ℤ)) (2 * n : ℤ) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130569.P6278799520039387169

namespace A130569

/-- `xor(1, 2*lt[and(1-2*n, 2*n)², 2*n])` -/
def P6278799520039387169.Spec : Prop :=
  ∀ n, (P6278799520039387169.a n : ℤ) = A130569 (n + 1)

end A130569

/-! ## A130569.P657937754264593675

`A115036(n+1)+1`
-/

namespace A130569.P657937754264593675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115036 (n + 1) + 1

end

end A130569.P657937754264593675

namespace A130569

/-- `A115036(n+1)+1` -/
def P657937754264593675.Spec : Prop :=
  ∀ n, P657937754264593675.a n = A130569 (n + 1)

end A130569

/-! ## A130569.P11151471928688782673

`2*A281005(n+1)+1`
-/

namespace A130569.P11151471928688782673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A281005 (n + 1) + 1

end

end A130569.P11151471928688782673

namespace A130569

/-- `2*A281005(n+1)+1` -/
def P11151471928688782673.Spec : Prop :=
  ∀ n, P11151471928688782673.a n = A130569 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11151471928688782673.correct : P11151471928688782673.Spec := by
  intro n
  simp only [A130569, Nat.add_sub_cancel, A130569.P11151471928688782673.a, A130569.P10707048674230502808.f1, A130569.P10707048674230502808.f2, A130569.P10707048674230502808.a, A281005, A281005.P6495373514250291741.f1, A281005.P6495373514250291741.f2, A281005.P6495373514250291741.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130569

/-! ## A130569.P3064007984613182885

`or(1, A115036(abs(xor(n, -1))))`
-/

namespace A130569.P3064007984613182885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A115036 |Int.xor (n : ℤ) (-1)|.toNat)

end

end A130569.P3064007984613182885

namespace A130569

/-- `or(1, A115036(abs(xor(n, -1))))` -/
def P3064007984613182885.Spec : Prop :=
  ∀ n, P3064007984613182885.a n = A130569 (n + 1)

end A130569

/-! ## A130569.P17896645981658304882

`A130773(A281005(n+1))`
-/

namespace A130569.P17896645981658304882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (A281005 (n + 1)).toNat

end

end A130569.P17896645981658304882

namespace A130569

/-- `A130773(A281005(n+1))` -/
def P17896645981658304882.Spec : Prop :=
  ∀ n, P17896645981658304882.a n = A130569 (n + 1)

end A130569

/-! ## A130569.P13502565311253831135

`A004442(A115036(n+1))`
-/

namespace A130569.P13502565311253831135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A115036 (n + 1)).toNat

end

end A130569.P13502565311253831135

namespace A130569

/-- `A004442(A115036(n+1))` -/
def P13502565311253831135.Spec : Prop :=
  ∀ n, P13502565311253831135.a n = A130569 (n + 1)

end A130569

/-!
# A130570: Primes of the form k*2^m + 1 for k odd, m >=1, that are not Proth primes (A080076) (2^m <= k).

The programs for A130570, there is no canonical definition to state claims against.
-/

/-! ## A130570.P15254447237199008940

`p?[A130569(n+1)]`
-/

namespace A130570.P15254447237199008940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130570.P15254447237199008940

/-! ## A130570.P14006225024214821072

`p?[A115036(n+1)+1]`
-/

namespace A130570.P14006225024214821072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115036 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130570.P14006225024214821072

/-! ## A130570.P2707492705767671362

`p?[2*A281005(n+1)+1]`
-/

namespace A130570.P2707492705767671362
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A281005 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130570.P2707492705767671362

/-! ## A130570.P10303791012077558263

`record[A092067(A115036(n+1))]`
-/

namespace A130570.P10303791012077558263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092067 (A115036 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130570.P10303791012077558263

/-! ## A130570.P5310079206486661015

`p?[A005408(A281005(n+1))]`
-/

namespace A130570.P5310079206486661015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A281005 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A130570.P5310079206486661015

/-! ## A130570.P17111094304811718750

`filter[A130569(n+1), A010051(#)]`
-/

namespace A130570.P17111094304811718750
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A130570.P17111094304811718750

/-! ## A130570.P13622873926376489006

`filter[A130569(n+1), A080339(#)]`
-/

namespace A130570.P13622873926376489006
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A130570.P13622873926376489006

/-! ## A130570.P3484414323963637896

`filter[A130569(n+1), A080545(#)]`
-/

namespace A130570.P3484414323963637896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A130570.P3484414323963637896

/-! ## A130570.P14331204779918908732

`filter[A130569(n+1), A171387(#)]`
-/

namespace A130570.P14331204779918908732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A171387 (f1 j).toNat = 1) n)

end

end A130570.P14331204779918908732

/-! ## A130570.P4352117197438058747

`filter[A130569(n+1), A257531(#)]`
-/

namespace A130570.P4352117197438058747
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130569 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A257531 (f1 j).toNat = 1) n)

end

end A130570.P4352117197438058747

/-!
# A130571: Lexicographically earliest permutation of the natural numbers such that in decimal representation the final digit of each term is distinct from the initial digit of the succeeding term.

The programs for A130571, there is no canonical definition to state claims against.
-/

/-! ## A130571.P5141066552664657332

`fo[A130572(n)]`
-/

namespace A130571.P5141066552664657332
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A130571.P5141066552664657332

/-! ## A130571.P14653779090216352637

`A239217(A028310(n))%A140494(n+1)`
-/

namespace A130571.P14653779090216352637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A239217 (A028310 n).toNat) (A140494 (n + 1))

end

end A130571.P14653779090216352637

/-!
# A130572: Inverse permutation to A130571.

The programs for A130572, there is no canonical definition to state claims against.
-/

/-! ## A130572.P4372221529375009348

`fo[A130571(n)]`
-/

namespace A130572.P4372221529375009348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A130572.P4372221529375009348

/-!
# A130573: A130571(A130571(n)).

The programs for A130573, there is no canonical definition to state claims against.
-/

/-! ## A130573.P6403311255377029274

`A130571(A130571(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A130573.P6403311255377029274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 (A130571 n).toNat

end

end A130573.P6403311255377029274

/-! ## A130573.P12796974672789869025

`fo[A130574(n)]`
-/

namespace A130573.P12796974672789869025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130574 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A130573.P12796974672789869025

/-! ## A130573.P14759400762560329681

`fo[A130572(A130572(n))]`
-/

namespace A130573.P14759400762560329681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 (A130572 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A130573.P14759400762560329681

/-!
# A130574: A130572(A130572(n)).

The programs for A130574, there is no canonical definition to state claims against.
-/

/-! ## A130574.P18064708169293374545

`A130572(A130572(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A130574.P18064708169293374545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 (A130572 n).toNat

end

end A130574.P18064708169293374545

/-! ## A130574.P12466969910853761736

`fo[A130573(n)]`
-/

namespace A130574.P12466969910853761736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130573 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A130574.P12466969910853761736

/-! ## A130574.P5891605298254876612

`fo[A130571(A130571(n))]`
-/

namespace A130574.P5891605298254876612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 (A130571 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A130574.P5891605298254876612

/-!
# A130575: Fixed points of the permutations A130571, A130572, A130573 and A130574.

The programs for A130575, there is no canonical definition to state claims against.
-/

/-! ## A130575.P17109188276115642278

`eq[n, A130571(n)]`
-/

namespace A130575.P17109188276115642278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A130575.P17109188276115642278

/-! ## A130575.P16240352661955232775

`eq[n, A130572(n)]`
-/

namespace A130575.P16240352661955232775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A130575.P16240352661955232775

/-! ## A130575.P16851315494731257731

`record[gcd(A000290(n), A130571(n))]`
-/

namespace A130575.P16851315494731257731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000290 n) (A130571 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130575.P16851315494731257731

/-! ## A130575.P3902949767640773734

`lt[A130572(n)%A028310(n), 1]`
-/

namespace A130575.P3902949767640773734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130572 n) (A028310 n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A130575.P3902949767640773734

/-! ## A130575.P6395902997078216710

`A130571(lt[(n-A130571(n))², 1])`
-/

namespace A130575.P6395902997078216710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - A130571 n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A130575.P6395902997078216710

/-!
# A130576: Record values in A130571.

The programs for A130576, there is no canonical definition to state claims against.
-/

/-! ## A130576.P348967108615028315

`record[A130571(n)]`
-/

namespace A130576.P348967108615028315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130576.P348967108615028315

/-! ## A130576.P14099465987358935487

`record[fo[A130572(n)]]`
-/

namespace A130576.P14099465987358935487
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = (n : ℤ)) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130576.P14099465987358935487

/-! ## A130576.P5278693500680803726

`A130571(A130577(n))`
-/

namespace A130576.P5278693500680803726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 (A130577 n).toNat

end

end A130576.P5278693500680803726

/-! ## A130576.P5751824216125551647

`lt[C(A130572(n), A028310(n)), 2]`
-/

namespace A130576.P5751824216125551647
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A130572 n).toNat (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A130576.P5751824216125551647

/-!
# A130577: Where record values occur in A130571.

The programs for A130577, there is no canonical definition to state claims against.
-/

/-! ## A130577.P15912424325650855330

`lt[n, A130571(n)+1]`
-/

namespace A130577.P15912424325650855330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130571 n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A130577.P15912424325650855330

/-! ## A130577.P15129655515284571792

`record[A130572(n)%(n+1)]`
-/

namespace A130577.P15129655515284571792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130572 n) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A130577.P15129655515284571792

/-! ## A130577.P4119873791390307172

`A130572(A130576(n))`
-/

namespace A130577.P4119873791390307172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130572 (A130576 n).toNat

end

end A130577.P4119873791390307172

/-! ## A130577.P12800354021265909974

`lt[A000217(n), A000124(A130571(n))]`
-/

namespace A130577.P12800354021265909974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000124 (A130571 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A130577.P12800354021265909974

/-!
# A130578: Number of different possible rows (or columns) in an n X n crossword puzzle.

The programs for A130578, the canonical program `A130578.P5111612429403274779` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130578 has offset 1).

The definition of A130578 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130578.P2010394853150052212

`ogf(x^2/(1-3x+3x^2-x^3-x^4+x^5))`
-/

namespace A130578.P2010394853150052212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1] [1, -3, 3, -1, -1, 1] n

end

end A130578.P2010394853150052212

namespace A130578

/-- `ogf(x^2/(1-3x+3x^2-x^3-x^4+x^5))` -/
def P2010394853150052212.Spec : Prop :=
  ∀ n, P2010394853150052212.a n = A130578 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2010394853150052212.correct : P2010394853150052212.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130578, Nat.add_sub_cancel, A130578.P2010394853150052212.a, A130578.P5111612429403274779.a, A005252, A005252.P10630166699166538222.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 0, 1] [1, -3, 3, -1, -1, 1] [1] [1, -3, 3, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A130578

/-! ## A130578.P5111612429403274779

`A005252(n+2)-1`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A130578

/-- `A005252(n+2)-1` -/
def P5111612429403274779.Spec : Prop :=
  ∀ n, P5111612429403274779.a n = A130578 (n + 1)

theorem P5111612429403274779.correct : P5111612429403274779.Spec := by
  intro n
  simp only [A130578, Nat.add_sub_cancel]

end A130578

/-! ## A130578.P5194378983785453437

`∑[abs(A106511(2+n))]`
-/

namespace A130578.P5194378983785453437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A106511 (2 + n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130578.P5194378983785453437

namespace A130578

/-- `∑[abs(A106511(2+n))]` -/
def P5194378983785453437.Spec : Prop :=
  ∀ n, P5194378983785453437.a n = A130578 (n + 1)

end A130578

/-! ## A130578.P14777946105188486462

`∑[A174618(2*n+1)]`
-/

namespace A130578.P14777946105188486462
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130578.P14777946105188486462

namespace A130578

/-- `∑[A174618(2*n+1)]` -/
def P14777946105188486462.Spec : Prop :=
  ∀ n, P14777946105188486462.a n = A130578 (n + 1)

end A130578

/-! ## A130578.P327013693463011812

`∑[abs(Δ[A005252(n+1)])]`
-/

namespace A130578.P327013693463011812
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005252 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130578.P327013693463011812

namespace A130578

/-- `∑[abs(Δ[A005252(n+1)])]` -/
def P327013693463011812.Spec : Prop :=
  ∀ n, P327013693463011812.a n = A130578 (n + 1)

end A130578

/-! ## A130578.P5608947637176497601

`A174618(2*(n+3))-1`
-/

namespace A130578.P5608947637176497601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174618 (2 * (n + 3)) - 1

end

end A130578.P5608947637176497601

namespace A130578

/-- `A174618(2*(n+3))-1` -/
def P5608947637176497601.Spec : Prop :=
  ∀ n, P5608947637176497601.a n = A130578 (n + 1)

end A130578

/-! ## A130578.P16030690177534725232

`∑[A000045(n)-a(n-3)]` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A130578.P16030690177534725232
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n f1 =>
  A000045 n - f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130578.P16030690177534725232

namespace A130578

/-- `∑[A000045(n)-a(n-3)]` -/
def P16030690177534725232.Spec : Prop :=
  ∀ n, P16030690177534725232.a n = A130578 (n + 1)

end A130578

/-! ## A130578.P7888723903401360502

`A000045(n+2)-(a(n-3)+2)` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A130578.P7888723903401360502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  A000045 (n + 2) - (a (n - 3) + 2)

end

end A130578.P7888723903401360502

namespace A130578

/-- `A000045(n+2)-(a(n-3)+2)` -/
def P7888723903401360502.Spec : Prop :=
  ∀ n, P7888723903401360502.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7888723903401360502.correct : P7888723903401360502.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P7888723903401360502.a, A130578.P5111612429403274779.a] [A000045, A000045.P11838749114346432762.a, A005252, A005252.P10630166699166538222.a]

end A130578

/-! ## A130578.P4119830050794754409

`A099517(n)-A088911(n)`
-/

namespace A130578.P4119830050794754409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099517 n - A088911 n

end

end A130578.P4119830050794754409

namespace A130578

/-- `A099517(n)-A088911(n)` -/
def P4119830050794754409.Spec : Prop :=
  ∀ n, P4119830050794754409.a n = A130578 (n + 1)

end A130578

/-! ## A130578.P12525239026442950682

`A024490(n+2)-A164965(n)`
-/

namespace A130578.P12525239026442950682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024490 (n + 2) - A164965 n

end

end A130578.P12525239026442950682

namespace A130578

/-- `A024490(n+2)-A164965(n)` -/
def P12525239026442950682.Spec : Prop :=
  ∀ n, P12525239026442950682.a n = A130578 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12525239026442950682.correct : P12525239026442950682.Spec := by
  sequence_tactic Tactics.window7_closers_references [A130578] [A130578.P12525239026442950682.a, A130578.P5111612429403274779.a] [A005252, A005252.P10630166699166538222.a, A024490, A024490.P8908489262887325625.a, A164965, A164965.P3335458585991084627.a, A000045, A000045.P11838749114346432762.a]

end A130578

/-! ## A130578.P12597676950467275086

`A179006(n+3)-A179006(n)`
-/

namespace A130578.P12597676950467275086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179006 (n + 3) - A179006 n

end

end A130578.P12597676950467275086

namespace A130578

/-- `A179006(n+3)-A179006(n)` -/
def P12597676950467275086.Spec : Prop :=
  ∀ n, P12597676950467275086.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12597676950467275086.correct : P12597676950467275086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P12597676950467275086.a, A130578.P5111612429403274779.a] [A005252, A005252.P10630166699166538222.a, A179006, A179006.P14275069469896291460.a, A000045, A000045.P11838749114346432762.a]

end A130578

/-! ## A130578.P13023466882669433306

`∑[∑[A212804(n)]-A005252(n)]`
-/

namespace A130578.P13023466882669433306
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A005252 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130578.P13023466882669433306

namespace A130578

/-- `∑[∑[A212804(n)]-A005252(n)]` -/
def P13023466882669433306.Spec : Prop :=
  ∀ n, P13023466882669433306.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13023466882669433306.correct : P13023466882669433306.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P13023466882669433306.f2, A130578.P13023466882669433306.f1, A130578.P13023466882669433306.a, A130578.P5111612429403274779.a] [A005252, A005252.P10630166699166538222.a, A212804, A212804.P11720252403142705008.a]

end A130578

/-! ## A130578.P10906754237480353815

`A173434(n+1)+A173434(n+2)`
-/

namespace A130578.P10906754237480353815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173434 (n + 1) + A173434 (n + 2)

end

end A130578.P10906754237480353815

namespace A130578

/-- `A173434(n+1)+A173434(n+2)` -/
def P10906754237480353815.Spec : Prop :=
  ∀ n, P10906754237480353815.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10906754237480353815.correct : P10906754237480353815.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P10906754237480353815.a, A130578.P5111612429403274779.a] [A005252, A005252.P10630166699166538222.a, A173434, A173434.P2348795158739368342.a]

end A130578

/-! ## A130578.P14782277836848265514

`A024490(n+2)-(A128834(n)+1)`
-/

namespace A130578.P14782277836848265514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024490 (n + 2) - (A128834 n + 1)

end

end A130578.P14782277836848265514

namespace A130578

/-- `A024490(n+2)-(A128834(n)+1)` -/
def P14782277836848265514.Spec : Prop :=
  ∀ n, P14782277836848265514.a n = A130578 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14782277836848265514.correct : P14782277836848265514.Spec := by
  sequence_tactic Tactics.window7_closers_references [A130578] [A130578.P14782277836848265514.a, A130578.P5111612429403274779.a] [A005252, A005252.P10630166699166538222.a, A024490, A024490.P8908489262887325625.a, A128834, A128834.P4430347604004376390.a, A000045, A000045.P11838749114346432762.a]

end A130578

/-! ## A130578.P1048375350788684346

`A000045(n+1)+A000071(n+2)-A024490(n+2)`
-/

namespace A130578.P1048375350788684346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A000071 (n + 2) - A024490 (n + 2))

end

end A130578.P1048375350788684346

namespace A130578

/-- `A000045(n+1)+A000071(n+2)-A024490(n+2)` -/
def P1048375350788684346.Spec : Prop :=
  ∀ n, P1048375350788684346.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1048375350788684346.correct : P1048375350788684346.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P1048375350788684346.a, A130578.P5111612429403274779.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, A005252, A005252.P10630166699166538222.a, A024490, A024490.P8908489262887325625.a]

end A130578

/-! ## A130578.P18352288953305852754

`A001595(n)-A226956(n)`
-/

namespace A130578.P18352288953305852754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001595 n - A226956 n

end

end A130578.P18352288953305852754

namespace A130578

/-- `A001595(n)-A226956(n)` -/
def P18352288953305852754.Spec : Prop :=
  ∀ n, P18352288953305852754.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18352288953305852754.correct : P18352288953305852754.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P18352288953305852754.a, A130578.P5111612429403274779.a] [A001595, A001595.P7415644279485961533.a, A005252, A005252.P10630166699166538222.a, A226956, A226956.P12621786179869718558.a]

end A130578

/-! ## A130578.P9339640604805608005

`A001610(n)-A286350(n)`
-/

namespace A130578.P9339640604805608005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001610 n - A286350 n

end

end A130578.P9339640604805608005

namespace A130578

/-- `A001610(n)-A286350(n)` -/
def P9339640604805608005.Spec : Prop :=
  ∀ n, P9339640604805608005.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9339640604805608005.correct : P9339640604805608005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P9339640604805608005.a, A130578.P5111612429403274779.a] [A001610, A001610.P768124038299274592.a, A005252, A005252.P10630166699166538222.a, A286350, A286350.P7234812811995550699.a]

end A130578

/-! ## A130578.P7682409727910771738

`A000204(n+1)-(A286350(n)+1)`
-/

namespace A130578.P7682409727910771738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) - (A286350 n + 1)

end

end A130578.P7682409727910771738

namespace A130578

/-- `A000204(n+1)-(A286350(n)+1)` -/
def P7682409727910771738.Spec : Prop :=
  ∀ n, P7682409727910771738.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7682409727910771738.correct : P7682409727910771738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P7682409727910771738.a, A130578.P5111612429403274779.a] [A000204, A000204.P16665566879852712575.a, A005252, A005252.P10630166699166538222.a, A286350, A286350.P7234812811995550699.a]

end A130578

/-! ## A130578.P1546730816354764186

`A020695(n)-(A024490(n+2)+1)`
-/

namespace A130578.P1546730816354764186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 n - (A024490 (n + 2) + 1)

end

end A130578.P1546730816354764186

namespace A130578

/-- `A020695(n)-(A024490(n+2)+1)` -/
def P1546730816354764186.Spec : Prop :=
  ∀ n, P1546730816354764186.a n = A130578 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1546730816354764186.correct : P1546730816354764186.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A130578] [A130578.P1546730816354764186.a, A130578.P5111612429403274779.a] [A005252, A005252.P10630166699166538222.a, A020695, A020695.P5292720263086745780.a, A024490, A024490.P8908489262887325625.a, A000045, A000045.P11838749114346432762.a]

end A130578

/-! ## A130578.P1417539552501432467

`A000071(n+3)-A024490(n+2)`
-/

namespace A130578.P1417539552501432467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 3) - A024490 (n + 2)

end

end A130578.P1417539552501432467

namespace A130578

/-- `A000071(n+3)-A024490(n+2)` -/
def P1417539552501432467.Spec : Prop :=
  ∀ n, P1417539552501432467.a n = A130578 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1417539552501432467.correct : P1417539552501432467.Spec := by
  intro n
  simp only [A130578, Nat.add_sub_cancel, A130578.P1417539552501432467.a, A130578.P5111612429403274779.a, A000071, A000071.P17543778731970887199.a, A005252, A005252.P10630166699166538222.a, A024490, A024490.P8908489262887325625.a, A000045, A000045.P11838749114346432762.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A130578

/-!
# A130579: Convolution of A000108 (Catalan numbers) and A001764 (ternary trees): a(n) = Sum_{k=0..n} C(2k,k) * C(3(n-k),n-k) / [(k+1)(2(n-k)+1)].

The programs for A130579, there is no canonical definition to state claims against.
-/

/-! ## A130579.P2093276626605237174

`A349436(A305550(n)+1)+A279570(n+1)`
-/

namespace A130579.P2093276626605237174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349436 (A305550 n + 1).toNat + A279570 (n + 1)

end

end A130579.P2093276626605237174

/-! ## A130579.P16761135400195308212

`A340764(2*(n+2)*a(n-1)*n+5)` with `a(0)=1, a(1)=2`
-/

namespace A130579.P16761135400195308212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A340764 ((2 * (n + 2) : ℤ) * a (n - 1) * (n : ℤ) + 5).toNat

end

end A130579.P16761135400195308212

/-!
# A130580: Triangle, read by rows, where column k = column 0 (shifted) of matrix power T^(k+1) for k>=0, with T(0,0)=1.

The programs for A130580, there is no canonical definition to state claims against.
-/

/-! ## A130580.P4585396493144440052

`A260998(A121395(n))`
-/

namespace A130580.P4585396493144440052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260998 (A121395 n).toNat

end

end A130580.P4585396493144440052

/-! ## A130580.P10520711292436371117

`A117806(A121395(n))`
-/

namespace A130580.P10520711292436371117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117806 (A121395 n).toNat

end

end A130580.P10520711292436371117

/-! ## A130580.P5740402688158654794

`A104307(A261318(n+1)+1)`
-/

namespace A130580.P5740402688158654794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104307 (A261318 (n + 1) + 1).toNat

end

end A130580.P5740402688158654794

/-! ## A130580.P17894986629655878423

`A323718(n)+A212619(A146767(n))`
-/

namespace A130580.P17894986629655878423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323718 n + A212619 (A146767 n).toNat

end

end A130580.P17894986629655878423

/-! ## A130580.P17054541969837821401

`A323718(n)+A212619(A323718(n)²)`
-/

namespace A130580.P17054541969837821401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323718 n + A212619 (A323718 n ^ 2).toNat

end

end A130580.P17054541969837821401

/-!
# A130581: Column 1 and row sums of triangle A130580.

The programs for A130581, there is no canonical definition to state claims against.
-/

/-! ## A130581.P15309562103029949284

`A130580(∑[n+1]+1)`
-/

namespace A130581.P15309562103029949284
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130580 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A130581.P15309562103029949284

/-!
# A130582: Column 2 of triangle A130580.

The programs for A130582, there is no canonical definition to state claims against.
-/

/-! ## A130582.P15764707649112318552

`A130580(∑[n+2]+3)`
-/

namespace A130582.P15764707649112318552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130580 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A130582.P15764707649112318552

/-! ## A130582.P13316135786185027962

`floor(root(A124555(2*n+1), 9))`
-/

namespace A130582.P13316135786185027962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A124555 (2 * n + 1) : ℝ) ^ (1 / (9 : ℝ))⌋

end

end A130582.P13316135786185027962

/-! ## A130582.P18426698703991363706

`A081386(A081349(n)+A081293(n))`
-/

namespace A130582.P18426698703991363706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081386 (A081349 n + A081293 n).toNat

end

end A130582.P18426698703991363706

/-! ## A130582.P10910726238681688652

`A157271(A054317(n+3)*A260317(n+1))`
-/

namespace A130582.P10910726238681688652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157271 (A054317 (n + 3) * A260317 (n + 1)).toNat

end

end A130582.P10910726238681688652

/-!
# A130583: Column 3 of triangle A130580.

The programs for A130583, there is no canonical definition to state claims against.
-/

/-! ## A130583.P17345797620387769640

`A130580(A167614(n+2))`
-/

namespace A130583.P17345797620387769640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130580 (A167614 (n + 2)).toNat

end

end A130583.P17345797620387769640

/-!
# A130584: A007318 * A054522.

The programs for A130584, there is no canonical definition to state claims against.
-/

/-! ## A130584.P17765065318637621770

`A054526(n+1)*A101508(n)`
-/

namespace A130584.P17765065318637621770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054526 (n + 1) * A101508 n

end

end A130584.P17765065318637621770

/-! ## A130584.P6126248895828522018

`A000010(A002260(1+n))*A101508(n)`
-/

namespace A130584.P6126248895828522018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A002260 (1 + n)).toNat * A101508 n

end

end A130584.P6126248895828522018

/-! ## A130584.P6704762313756221888

`A000010(A134868(n+1))*A101508(n)`
-/

namespace A130584.P6704762313756221888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A134868 (n + 1)).toNat * A101508 n

end

end A130584.P6704762313756221888

/-! ## A130584.P463365242678199327

`A002260(A286235(n+1))*A101508(n)`
-/

namespace A130584.P463365242678199327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A286235 (n + 1)).toNat * A101508 n

end

end A130584.P463365242678199327

/-! ## A130584.P14900260910590284032

`A054526(n+1)*A306915(A061579(n))`
-/

namespace A130584.P14900260910590284032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054526 (n + 1) * A306915 (A061579 n).toNat

end

end A130584.P14900260910590284032

/-! ## A130584.P4779877349656982111

`A101508(n)*A163109(A059268(n))`
-/

namespace A130584.P4779877349656982111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101508 n * A163109 (A059268 n).toNat

end

end A130584.P4779877349656982111

/-! ## A130584.P13292941660746998928

`A101508(n)*A349137(A054582(n))`
-/

namespace A130584.P13292941660746998928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101508 n * A349137 (A054582 n).toNat

end

end A130584.P13292941660746998928

/-!
# A130586: Row sums of triangle A130585.

The programs for A130586, the canonical program `A130586.P17925529439959671154` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130586 has offset 0).

The definition of A130586 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 325 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130586.P15053361488437162362

`∑{#}[n, 2^((n+1)/gcd(n+1, #+1)-1)]`
-/

namespace A130586.P15053361488437162362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 : ℝ) ^ ((n + 1 : ℚ) / (Nat.gcd (n + 1) (k + 1) : ℚ) - 1 : ℝ)

end

end A130586.P15053361488437162362

namespace A130586

/-- `∑{#}[n, 2^((n+1)/gcd(n+1, #+1)-1)]` -/
def P15053361488437162362.Spec : Prop :=
  ∀ n, P15053361488437162362.a n = (A130586 n : ℝ)

end A130586

/-! ## A130586.P17925529439959671154

`∑{d}[n+1, A000010(#)*A011782(#)]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A130586

/-- `∑{d}[n+1, A000010(#)*A011782(#)]` -/
def P17925529439959671154.Spec : Prop :=
  ∀ n, P17925529439959671154.a n = A130586 n

theorem P17925529439959671154.correct : P17925529439959671154.Spec := by
  intro n
  simp only [A130586]

end A130586

/-! ## A130586.P9629522890838355197

`∑{d}[n+1, A000010(#)*A131577(#)]`
-/

namespace A130586.P9629522890838355197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A131577 d

end

end A130586.P9629522890838355197

namespace A130586

/-- `∑{d}[n+1, A000010(#)*A131577(#)]` -/
def P9629522890838355197.Spec : Prop :=
  ∀ n, P9629522890838355197.a n = A130586 n

end A130586

/-! ## A130586.P9597501867565777913

`∑{d}[n+1, A000010(#)*A156552(A000040(#))]`
-/

namespace A130586.P9597501867565777913
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A156552 (A000040 d).toNat

end

end A130586.P9597501867565777913

namespace A130586

/-- `∑{d}[n+1, A000010(#)*A156552(A000040(#))]` -/
def P9597501867565777913.Spec : Prop :=
  ∀ n, P9597501867565777913.a n = A130586 n

end A130586

/-! ## A130586.P3851779829268360750

`∑{d}[n+1, A000010(#)*2^#]/2`
-/

namespace A130586.P3851779829268360750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), A000010 d * (2 ^ d : ℤ) : ℤ) : ℚ) / 2

end

end A130586.P3851779829268360750

namespace A130586

/-- `∑{d}[n+1, A000010(#)*2^#]/2` -/
def P3851779829268360750.Spec : Prop :=
  ∀ n, P3851779829268360750.a n = (A130586 n : ℚ)

end A130586

/-!
# A130587: Binomial transform of A130008.

The programs for A130587, the canonical program `A130587.P11444283933161511181` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130587 has offset 0).

The definition of A130587 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 272 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130587.P11444283933161511181

`∑{#}[n, C(n, #)*A130008(#)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A130587

/-- `∑{#}[n, C(n, #)*A130008(#)]` -/
def P11444283933161511181.Spec : Prop :=
  ∀ n, P11444283933161511181.a n = A130587 n

theorem P11444283933161511181.correct : P11444283933161511181.Spec := by
  intro n
  simp only [A130587]

end A130587

/-! ## A130587.P17002051747841293829

`A129988(n)-A124761(A113405(n))`
-/

namespace A130587.P17002051747841293829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n - A124761 (A113405 n).toNat

end

end A130587.P17002051747841293829

namespace A130587

/-- `A129988(n)-A124761(A113405(n))` -/
def P17002051747841293829.Spec : Prop :=
  ∀ n, P17002051747841293829.a n = A130587 n

end A130587

/-! ## A130587.P12699385416980616470

`A129988(n)-A151755(A210736(n))`
-/

namespace A130587.P12699385416980616470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n - A151755 (A210736 n).toNat

end

end A130587.P12699385416980616470

namespace A130587

/-- `A129988(n)-A151755(A210736(n))` -/
def P12699385416980616470.Spec : Prop :=
  ∀ n, P12699385416980616470.a n = A130587 n

end A130587

/-! ## A130587.P7373666121589381297

`A129988(n)-A058343(A307970(n))`
-/

namespace A130587.P7373666121589381297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n - A058343 (A307970 n).toNat

end

end A130587.P7373666121589381297

namespace A130587

/-- `A129988(n)-A058343(A307970(n))` -/
def P7373666121589381297.Spec : Prop :=
  ∀ n, P7373666121589381297.a n = A130587 n

end A130587

/-! ## A130587.P14271629635944072003

`A129988(n)-A185284(A203019(n))`
-/

namespace A130587.P14271629635944072003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129988 n - A185284 (A203019 n).toNat

end

end A130587.P14271629635944072003

namespace A130587

/-- `A129988(n)-A185284(A203019(n))` -/
def P14271629635944072003.Spec : Prop :=
  ∀ n, P14271629635944072003.a n = A130587 n

end A130587

/-!
# A130588: Integers which are not the sum of a 3-almost prime and a prime.

The programs for A130588, there is no canonical definition to state claims against.
-/

/-! ## A130588.P15601423920191531393

`A064653(A076084(n+2))`
-/

namespace A130588.P15601423920191531393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064653 (A076084 (n + 2)).toNat

end

end A130588.P15601423920191531393

/-! ## A130588.P17156444503588246795

`A351870(A064653(n+2))`
-/

namespace A130588.P17156444503588246795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351870 (A064653 (n + 2)).toNat

end

end A130588.P17156444503588246795

/-!
# A130589: a(n) = F(F(n)-1), where F(n) = A000045(n) (the Fibonacci numbers).

The programs for A130589, there is no canonical definition to state claims against.
-/

/-! ## A130589.P13840602349859913007

`A212804(∑[a(n-1)-(1-a(n-2))]-n)` with `a(0)=0, a(1)=2`
-/

namespace A130589.P13840602349859913007
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A130589.P13840602349859913007

/-! ## A130589.P8524547938861177672

`A000045(∑[a(n-1)-(1-a(n-2))]-n)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=2`
-/

namespace A130589.P8524547938861177672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 1, 2] fun n f1 =>
  f1 (n - 1) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)).toNat

end

end A130589.P8524547938861177672

/-! ## A130589.P1546204887510530401

`A118658(((1+sqrt(5))^n-(1-sqrt(5))^n)/(2^n*sqrt(5)))/2`
-/

namespace A130589.P1546204887510530401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A118658 (SequenceMachineLib.roundAway (((1 + Real.sqrt (5 : ℝ)) ^ n - (1 - Real.sqrt (5 : ℝ)) ^ n) / ((2 ^ n : ℝ) * Real.sqrt (5 : ℝ)))).toNat : ℚ) / 2

end

end A130589.P1546204887510530401

/-! ## A130589.P15181899434844073968

`A247049(3*((1+sqrt(5))^n-(1-sqrt(5))^n)/(2^n*sqrt(5)))`
-/

namespace A130589.P15181899434844073968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247049 (SequenceMachineLib.roundAway (3 * (((1 + Real.sqrt (5 : ℝ)) ^ n - (1 - Real.sqrt (5 : ℝ)) ^ n) / ((2 ^ n : ℝ) * Real.sqrt (5 : ℝ))))).toNat

end

end A130589.P15181899434844073968

/-! ## A130589.P7735666192556853093

`A247309(A286311(n))`
-/

namespace A130589.P7735666192556853093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247309 (A286311 n).toNat

end

end A130589.P7735666192556853093

/-!
# A130592: a(n+5) = (-8 + 5*n)*a(n-1) + (72 - 20*n)*a(n) + (-146 + 21*n)*a(n+1) + (128 - 8*n)*a(n+2) + (-56 + n)*a(n+3) + 12*a(n+4).

The programs for A130592, there is no canonical definition to state claims against.
-/

/-! ## A130592.P7317452981241056838

`A107231(2*n)-A338915(A338915(3*(n+1)))`
-/

namespace A130592.P7317452981241056838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107231 (2 * n) - A338915 (A338915 (3 * (n + 1))).toNat

end

end A130592.P7317452981241056838

/-!
# A130593: Evil semiprimes.

The programs for A130593, the canonical program `A130593.P16939163601674739257` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130593 has offset 1).

The definition of A130593 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2683 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A130593.P12277711787859161447

`filter[A125494(n+1), A064911(#)]`
-/

namespace A130593.P12277711787859161447
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125494 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A130593.P12277711787859161447

namespace A130593

/-- `filter[A125494(n+1), A064911(#)]` -/
def P12277711787859161447.Spec : Prop :=
  ∀ n, P12277711787859161447.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P493880352973038060

`filter[A125494(n+1), A101040(#)]`
-/

namespace A130593.P493880352973038060
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125494 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A101040 (f1 j).toNat = 1) n)

end

end A130593.P493880352973038060

namespace A130593

/-- `filter[A125494(n+1), A101040(#)]` -/
def P493880352973038060.Spec : Prop :=
  ∀ n, P493880352973038060.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P8584602670727407608

`∩[A001358(n+1), A125494(n+1)]`
-/

namespace A130593.P8584602670727407608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130593.P8584602670727407608

namespace A130593

/-- `∩[A001358(n+1), A125494(n+1)]` -/
def P8584602670727407608.Spec : Prop :=
  ∀ n, (P8584602670727407608.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P16939163601674739257

`∩[A037143(n+1), A125494(n+1)]`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A130593

/-- `∩[A037143(n+1), A125494(n+1)]` -/
def P16939163601674739257.Spec : Prop :=
  ∀ n, (P16939163601674739257.a n : ℤ) = A130593 (n + 1)

theorem P16939163601674739257.correct : P16939163601674739257.Spec := by
  intro n
  simp only [A130593, Nat.add_sub_cancel]

end A130593

/-! ## A130593.P9581150857808501404

`∩[A125494(n+1), A176540(n+1)]`
-/

namespace A130593.P9581150857808501404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130593.P9581150857808501404

namespace A130593

/-- `∩[A125494(n+1), A176540(n+1)]` -/
def P9581150857808501404.Spec : Prop :=
  ∀ n, (P9581150857808501404.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P6138753848265820571

`filter[A001969(n+2), A064911(#)]`
-/

namespace A130593.P6138753848265820571
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A064911 (f1 j).toNat = 1) n)

end

end A130593.P6138753848265820571

namespace A130593

/-- `filter[A001969(n+2), A064911(#)]` -/
def P6138753848265820571.Spec : Prop :=
  ∀ n, P6138753848265820571.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P16934264065944058017

`∩[A001358(n+1), A001969(n+1)]`
-/

namespace A130593.P16934264065944058017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130593.P16934264065944058017

namespace A130593

/-- `∩[A001358(n+1), A001969(n+1)]` -/
def P16934264065944058017.Spec : Prop :=
  ∀ n, (P16934264065944058017.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P2325390954004389872

`∩[A001969(n+1), A176540(n+1)]`
-/

namespace A130593.P2325390954004389872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A130593.P2325390954004389872

namespace A130593

/-- `∩[A001969(n+1), A176540(n+1)]` -/
def P2325390954004389872.Spec : Prop :=
  ∀ n, (P2325390954004389872.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P6701353142080737168

`eq[n, A374897(A102391(n))]`
-/

namespace A130593.P6701353142080737168
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374897 (A102391 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A130593.P6701353142080737168

namespace A130593

/-- `eq[n, A374897(A102391(n))]` -/
def P6701353142080737168.Spec : Prop :=
  ∀ n, (P6701353142080737168.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P7348204456351953083

`eq[log2(A226378(n)), A106400(n)]`
-/

namespace A130593.P7348204456351953083
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A226378 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (f2 j : ℝ)) n

end

end A130593.P7348204456351953083

namespace A130593

/-- `eq[log2(A226378(n)), A106400(n)]` -/
def P7348204456351953083.Spec : Prop :=
  ∀ n, (P7348204456351953083.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P11920175610524260382

`filter[A001358(n+1), A001285(#)]`
-/

namespace A130593.P11920175610524260382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A001285 (f1 j).toNat = 1) n)

end

end A130593.P11920175610524260382

namespace A130593

/-- `filter[A001358(n+1), A001285(#)]` -/
def P11920175610524260382.Spec : Prop :=
  ∀ n, P11920175610524260382.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P4469075067922693830

`filter[A001358(n+1), A010059(#)]`
-/

namespace A130593.P4469075067922693830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010059 (f1 j).toNat = 1) n)

end

end A130593.P4469075067922693830

namespace A130593

/-- `filter[A001358(n+1), A010059(#)]` -/
def P4469075067922693830.Spec : Prop :=
  ∀ n, P4469075067922693830.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P6330447043433537416

`filter[A001358(n+1), A092436(#)]`
-/

namespace A130593.P6330447043433537416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001358 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A092436 (f1 j).toNat = 1) n)

end

end A130593.P6330447043433537416

namespace A130593

/-- `filter[A001358(n+1), A092436(#)]` -/
def P6330447043433537416.Spec : Prop :=
  ∀ n, P6330447043433537416.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P3832877201856914062

`filter[A176540(n+1), A010059(#)]`
-/

namespace A130593.P3832877201856914062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010059 (f1 j).toNat = 1) n)

end

end A130593.P3832877201856914062

namespace A130593

/-- `filter[A176540(n+1), A010059(#)]` -/
def P3832877201856914062.Spec : Prop :=
  ∀ n, P3832877201856914062.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P1954653685651712898

`filter[A176540(n+1), A092436(#)]`
-/

namespace A130593.P1954653685651712898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176540 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A092436 (f1 j).toNat = 1) n)

end

end A130593.P1954653685651712898

namespace A130593

/-- `filter[A176540(n+1), A092436(#)]` -/
def P1954653685651712898.Spec : Prop :=
  ∀ n, P1954653685651712898.a n = A130593 (n + 1)

end A130593

/-! ## A130593.P10493911771915083572

`eq[A093505(n+1), A374897(n)]`
-/

namespace A130593.P10493911771915083572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374897 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A130593.P10493911771915083572

namespace A130593

/-- `eq[A093505(n+1), A374897(n)]` -/
def P10493911771915083572.Spec : Prop :=
  ∀ n, (P10493911771915083572.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P5472572270814027230

`eq[A161560(n+1), A374897(n)]`
-/

namespace A130593.P5472572270814027230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161560 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374897 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A130593.P5472572270814027230

namespace A130593

/-- `eq[A161560(n+1), A374897(n)]` -/
def P5472572270814027230.Spec : Prop :=
  ∀ n, (P5472572270814027230.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P6673083010976988962

`eq[A268727(n)+1, A284289(n)]`
-/

namespace A130593.P6673083010976988962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268727 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284289 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A130593.P6673083010976988962

namespace A130593

/-- `eq[A268727(n)+1, A284289(n)]` -/
def P6673083010976988962.Spec : Prop :=
  ∀ n, (P6673083010976988962.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P3010819608624524888

`eq[(1-A226378(n))², A001285(n)]`
-/

namespace A130593.P3010819608624524888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A226378 n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A130593.P3010819608624524888

namespace A130593

/-- `eq[(1-A226378(n))², A001285(n)]` -/
def P3010819608624524888.Spec : Prop :=
  ∀ n, (P3010819608624524888.a n : ℤ) = A130593 (n + 1)

end A130593

/-! ## A130593.P11219523509335688206

`filter[A129767(2*(n+1)), A010059(#)]`
-/

namespace A130593.P11219523509335688206
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129767 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010059 (f1 j).toNat = 1) n)

end

end A130593.P11219523509335688206

namespace A130593

/-- `filter[A129767(2*(n+1)), A010059(#)]` -/
def P11219523509335688206.Spec : Prop :=
  ∀ n, P11219523509335688206.a n = A130593 (n + 1)

end A130593

/-!
# A130594: Numbers which are both lucky (A000959) and tribonacci (A000073).

The programs for A130594, there is no canonical definition to state claims against.
-/

/-! ## A130594.P12769582172434501395

`A282718(∑[xor(n+1, n)])`
-/

namespace A130594.P12769582172434501395
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282718 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A130594.P12769582172434501395

/-!
# A130595: Triangle read by rows: lower triangular matrix which is inverse to Pascal's triangle (A007318) regarded as a lower triangular matrix.

The programs for A130595, the canonical program `A130595.P9631789896959827873` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130595 has offset 0).

The definition of A130595 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130595.P9631789896959827873

`T(n-1,k-1)-T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130595

/-- `T(n-1,k-1)-T(n-1,k)` -/
def P9631789896959827873.Spec : Prop :=
  ∀ n, P9631789896959827873.a n = A130595 n

theorem P9631789896959827873.correct : P9631789896959827873.Spec := by
  intro n
  simp only [A130595]

end A130595

/-! ## A130595.P5542223927671403328

`(-1)^(row(n)-col(n))*C(row(n), col(n))`
-/

namespace A130595.P5542223927671403328
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℚ)

end

end A130595.P5542223927671403328

namespace A130595

/-- `(-1)^(row(n)-col(n))*C(row(n), col(n))` -/
def P5542223927671403328.Spec : Prop :=
  ∀ n, P5542223927671403328.a n = (A130595 n : ℚ)

end A130595

/-! ## A130595.P13328547531936892761

`T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)` with `a(0)=1, a(1)=-1`
-/

namespace A130595.P13328547531936892761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n - SequenceMachineLib.triUp2Left a n

end

end A130595.P13328547531936892761

namespace A130595

/-- `T(n-1,k-1)+T(n-2,k)-T(n-2,k-1)` -/
def P13328547531936892761.Spec : Prop :=
  ∀ n, P13328547531936892761.a n = A130595 n

end A130595

/-! ## A130595.P14717571740366713680

`T(n-1,k-1)-(T(n-2,k-1)-T(n-2,k))` with `a(0)=1, a(1)=-1, a(2)=1`
-/

namespace A130595.P14717571740366713680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triUp2 a n)

end

end A130595.P14717571740366713680

namespace A130595

/-- `T(n-1,k-1)-(T(n-2,k-1)-T(n-2,k))` -/
def P14717571740366713680.Spec : Prop :=
  ∀ n, P14717571740366713680.a n = A130595 n

end A130595

/-! ## A130595.P5718576034709063812

`(-1)^(col(n)+row(n))*C(row(n), col(n))`
-/

namespace A130595.P5718576034709063812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n) * (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℤ)

end

end A130595.P5718576034709063812

namespace A130595

/-- `(-1)^(col(n)+row(n))*C(row(n), col(n))` -/
def P5718576034709063812.Spec : Prop :=
  ∀ n, P5718576034709063812.a n = A130595 n

end A130595

/-! ## A130595.P17436359840518072298

`C(row(n), col(n))*cos(π*(row(n)-col(n)))`
-/

namespace A130595.P17436359840518072298
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) : ℝ) * Real.cos (Real.pi * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℝ))

end

end A130595.P17436359840518072298

namespace A130595

/-- `C(row(n), col(n))*cos(π*(row(n)-col(n)))` -/
def P17436359840518072298.Spec : Prop :=
  ∀ n, P17436359840518072298.a n = (A130595 n : ℝ)

end A130595

/-! ## A130595.P8224014372265058682

`T(n-1,k-1)-T(2*row(n)-(row(n)+1), col(n))` with `a(0)=1`
-/

namespace A130595.P8224014372265058682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((2 * SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triRow n + 1 : ℤ)) (SequenceMachineLib.triCol n : ℤ)

end

end A130595.P8224014372265058682

namespace A130595

/-- `T(n-1,k-1)-T(2*row(n)-(row(n)+1), col(n))` -/
def P8224014372265058682.Spec : Prop :=
  ∀ n, P8224014372265058682.a n = A130595 n

end A130595

/-! ## A130595.P18366177196524259330

`T(n-1,k-1)-T(row(n)-1, 2*col(n)-col(n))` with `a(0)=1`
-/

namespace A130595.P18366177196524259330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((2 * SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A130595.P18366177196524259330

namespace A130595

/-- `T(n-1,k-1)-T(row(n)-1, 2*col(n)-col(n))` -/
def P18366177196524259330.Spec : Prop :=
  ∀ n, P18366177196524259330.a n = A130595 n

end A130595

/-! ## A130595.P10204805650877941680

`A091917(n)+A073424(n)`
-/

namespace A130595.P10204805650877941680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091917 n + A073424 n

end

end A130595.P10204805650877941680

namespace A130595

/-- `A091917(n)+A073424(n)` -/
def P10204805650877941680.Spec : Prop :=
  ∀ n, P10204805650877941680.a n = A130595 n

end A130595

/-! ## A130595.P15518253572371555130

`A010054(n)-A140575(n)`
-/

namespace A130595.P15518253572371555130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n - A140575 n

end

end A130595.P15518253572371555130

namespace A130595

/-- `A010054(n)-A140575(n)` -/
def P15518253572371555130.Spec : Prop :=
  ∀ n, P15518253572371555130.a n = A130595 n

end A130595

/-! ## A130595.P1000489097701174457

`A028326(n)-A162315(n)`
-/

namespace A130595.P1000489097701174457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A162315 n

end

end A130595.P1000489097701174457

namespace A130595

/-- `A028326(n)-A162315(n)` -/
def P1000489097701174457.Spec : Prop :=
  ∀ n, P1000489097701174457.a n = A130595 n

end A130595

/-! ## A130595.P2206867744849937189

`A216973(n)-A144389(n)`
-/

namespace A130595.P2206867744849937189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216973 n - A144389 n

end

end A130595.P2206867744849937189

namespace A130595

/-- `A216973(n)-A144389(n)` -/
def P2206867744849937189.Spec : Prop :=
  ∀ n, P2206867744849937189.a n = A130595 n

/-- Found by the tactic `unfold_references`. -/
theorem P2206867744849937189.correct : P2206867744849937189.Spec := by
  intro n
  simp only [A130595, Nat.add_sub_cancel, A130595.P2206867744849937189.a, A130595.P9631789896959827873.a, A144389, A144389.P5945925492716702002.a, A216973, A216973.P15863105142889415858.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A130595

/-! ## A130595.P3475276304996858965

`A007318(n)*A097807(n)`
-/

namespace A130595.P3475276304996858965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A097807 n

end

end A130595.P3475276304996858965

namespace A130595

/-- `A007318(n)*A097807(n)` -/
def P3475276304996858965.Spec : Prop :=
  ∀ n, P3475276304996858965.a n = A130595 n

end A130595

/-! ## A130595.P16632453286119839369

`A317498(n)/A036561(n)`
-/

namespace A130595.P16632453286119839369
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317498 n : ℚ) / (A036561 n : ℚ)

end

end A130595.P16632453286119839369

namespace A130595

/-- `A317498(n)/A036561(n)` -/
def P16632453286119839369.Spec : Prop :=
  ∀ n, P16632453286119839369.a n = (A130595 n : ℚ)

end A130595

/-! ## A130595.P5424338279738826057

`A303872(n)/A059268(n)`
-/

namespace A130595.P5424338279738826057
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A303872 n : ℚ) / (A059268 n : ℚ)

end

end A130595.P5424338279738826057

namespace A130595

/-- `A303872(n)/A059268(n)` -/
def P5424338279738826057.Spec : Prop :=
  ∀ n, P5424338279738826057.a n = (A130595 n : ℚ)

end A130595

/-! ## A130595.P18226909836996666050

`or(A010054(n), A091917(n))`
-/

namespace A130595.P18226909836996666050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A010054 n) (A091917 n)

end

end A130595.P18226909836996666050

namespace A130595

/-- `or(A010054(n), A091917(n))` -/
def P18226909836996666050.Spec : Prop :=
  ∀ n, P18226909836996666050.a n = A130595 n

end A130595

/-! ## A130595.P5082544980478894345

`A103283(n)/A004736(n+1)`
-/

namespace A130595.P5082544980478894345
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103283 n : ℚ) / (A004736 (n + 1) : ℚ)

end

end A130595.P5082544980478894345

namespace A130595

/-- `A103283(n)/A004736(n+1)` -/
def P5082544980478894345.Spec : Prop :=
  ∀ n, P5082544980478894345.a n = (A130595 n : ℚ)

end A130595

/-! ## A130595.P14738613149022670012

`A103406(n)/A140756(n+1)`
-/

namespace A130595.P14738613149022670012
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A103406 n : ℚ) / (A140756 (n + 1) : ℚ)

end

end A130595.P14738613149022670012

namespace A130595

/-- `A103406(n)/A140756(n+1)` -/
def P14738613149022670012.Spec : Prop :=
  ∀ n, P14738613149022670012.a n = (A130595 n : ℚ)

end A130595

/-! ## A130595.P3023757359391540646

`2*A119467(n)-A007318(n)`
-/

namespace A130595.P3023757359391540646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A119467 n - A007318 n

end

end A130595.P3023757359391540646

namespace A130595

/-- `2*A119467(n)-A007318(n)` -/
def P3023757359391540646.Spec : Prop :=
  ∀ n, P3023757359391540646.a n = A130595 n

end A130595

/-! ## A130595.P13364619767544532849

`2*A007318(n)-A162315(n)`
-/

namespace A130595.P13364619767544532849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007318 n - A162315 n

end

end A130595.P13364619767544532849

namespace A130595

/-- `2*A007318(n)-A162315(n)` -/
def P13364619767544532849.Spec : Prop :=
  ∀ n, P13364619767544532849.a n = A130595 n

end A130595

/-!
# A130596: Partial sums of skinny numbers (A061909).

The programs for A130596, there is no canonical definition to state claims against.
-/

/-! ## A130596.P11107307104720486324

`∑[A061909(2+n)]`
-/

namespace A130596.P11107307104720486324
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061909 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130596.P11107307104720486324

/-! ## A130596.P12444987923015019797

`∑[sqrt(A129967(2+n))]`
-/

namespace A130596.P12444987923015019797
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A129967 (2 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130596.P12444987923015019797

/-! ## A130596.P11518527397258255833

`A061909(n+2)+a(n-1)` with `a(0)=1`
-/

namespace A130596.P11518527397258255833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A061909 (n + 2) + a (n - 1)

end

end A130596.P11518527397258255833

/-! ## A130596.P12435293980780752971

`a(n-1)+A000038(n)+sqrt(A129967(n+2))` with `a(0)=1`
-/

namespace A130596.P12435293980780752971
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((A000038 n : ℝ) + Real.sqrt (A129967 (n + 2) : ℝ))

end

end A130596.P12435293980780752971

/-! ## A130596.P2189325147926661812

`a(n-1)+sqrt(A129967(n+2))%A000056(n+1)` with `a(0)=1`
-/

namespace A130596.P2189325147926661812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + Int.tmod (SequenceMachineLib.roundAway (Real.sqrt (A129967 (n + 2) : ℝ))) (A000056 (n + 1))

end

end A130596.P2189325147926661812

/-! ## A130596.P4275100569930389538

`∑[eq[0, A067552(n+1)]+1]`
-/

namespace A130596.P4275100569930389538
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067552 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130596.P4275100569930389538

/-! ## A130596.P7180977583101783532

`∑[eq[2, A022112(A069912(n+1))]+1]`
-/

namespace A130596.P7180977583101783532
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022112 (A069912 (n + 1)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130596.P7180977583101783532

/-! ## A130596.P4699462022371951362

`∑[eq[A004159(n+1), A118881(n+1)]+1]`
-/

namespace A130596.P4699462022371951362
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004159 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118881 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A130596.P4699462022371951362

/-!
# A130597: Inverse binomial transform of decimal expansion of Pi.

The programs for A130597, there is no canonical definition to state claims against.
-/

/-! ## A130597.P12916599107068879020

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A059582(#)]`
-/

namespace A130597.P12916599107068879020
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A059582 k : ℚ)

end

end A130597.P12916599107068879020

/-!
# A130598: A shell geometric model of the nucleus. The location of the magic numbers. A triangle.

The programs for A130598, there is no canonical definition to state claims against.
-/

/-! ## A130598.P5773948110587155066

`A130602(n+1)-A162518(A210984(n+1))`
-/

namespace A130598.P5773948110587155066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130602 (n + 1) - A162518 (A210984 (n + 1)).toNat

end

end A130598.P5773948110587155066

/-! ## A130598.P11345453638525672755

`A130602(n+1)-A162518(A212014(n+1))`
-/

namespace A130598.P11345453638525672755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130602 (n + 1) - A162518 (A212014 (n + 1)).toNat

end

end A130598.P11345453638525672755

/-! ## A130598.P7883780682855048037

`A130602(n+1)-A162518(A212124(n+1))`
-/

namespace A130598.P7883780682855048037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130602 (n + 1) - A162518 (A212124 (n + 1)).toNat

end

end A130598.P7883780682855048037

/-! ## A130598.P15063510279775812765

`A130602(n+1)-A162518(∑[A162630(n+1)])`
-/

namespace A130598.P15063510279775812765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162630 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130602 (n + 1) - A162518 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A130598.P15063510279775812765

/-! ## A130598.P8785480524013804331

`A130602(n+1)-A162518(∑[A212012(n+1)])`
-/

namespace A130598.P8785480524013804331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212012 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130602 (n + 1) - A162518 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A130598.P8785480524013804331

/-!
# A130599: Transformation of sequence 3^k by sandwiching it between 1's.

The programs for A130599, the canonical program `A130599.P18442716534009562850` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A130599 has offset 0).

The definition of A130599 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A130599.P13285868744708879472

`ogf((1+x-3x^2-x^3)/(1-4x^2+3x^4))`
-/

namespace A130599.P13285868744708879472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -3, -1] [1, 0, -4, 0, 3] n

end

end A130599.P13285868744708879472

namespace A130599

/-- `ogf((1+x-3x^2-x^3)/(1-4x^2+3x^4))` -/
def P13285868744708879472.Spec : Prop :=
  ∀ n, P13285868744708879472.a n = A130599 n

/-- Found by the tactic `generating_function`. -/
theorem P13285868744708879472.correct : P13285868744708879472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A130599, Nat.add_sub_cancel, A130599.P13285868744708879472.a, A130599.P18442716534009562850.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A130599

/-! ## A130599.P18442716534009562850

`4*a(n-2)-3*a(n-4)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=3`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A130599

/-- `4*a(n-2)-3*a(n-4)` -/
def P18442716534009562850.Spec : Prop :=
  ∀ n, P18442716534009562850.a n = A130599 n

theorem P18442716534009562850.correct : P18442716534009562850.Spec := by
  intro n
  simp only [A130599]

end A130599

/-! ## A130599.P15705021657629581947

`3^Δ[C(floor(n/2), 2)]`
-/

namespace A130599.P15705021657629581947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌊(n : ℚ) / 2⌋.toNat 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℤ)

end

end A130599.P15705021657629581947

namespace A130599

/-- `3^Δ[C(floor(n/2), 2)]` -/
def P15705021657629581947.Spec : Prop :=
  ∀ n, P15705021657629581947.a n = (A130599 n : ℚ)

end A130599

/-! ## A130599.P3568560840158276212

`sqrt(3)^((n-1)*and(1, n))`
-/

namespace A130599.P3568560840158276212
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 : ℝ) ^ (((n : ℤ) - 1) * (Nat.land 1 n : ℤ) : ℤ)

end

end A130599.P3568560840158276212

namespace A130599

/-- `sqrt(3)^((n-1)*and(1, n))` -/
def P3568560840158276212.Spec : Prop :=
  ∀ n, P3568560840158276212.a n = (A130599 n : ℝ)

end A130599

/-! ## A130599.P15432423186057434954

`sqrt(3^(n%2))^(n-1)`
-/

namespace A130599.P15432423186057434954
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 ^ (n % 2) : ℝ) ^ ((n : ℤ) - 1 : ℤ)

end

end A130599.P15432423186057434954

namespace A130599

/-- `sqrt(3^(n%2))^(n-1)` -/
def P15432423186057434954.Spec : Prop :=
  ∀ n, P15432423186057434954.a n = (A130599 n : ℝ)

end A130599

/-! ## A130599.P12157176132696557088

`sqrt(3^and(1, n))^(n-1)`
-/

namespace A130599.P12157176132696557088
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (3 ^ Nat.land 1 n : ℝ) ^ ((n : ℤ) - 1 : ℤ)

end

end A130599.P12157176132696557088

namespace A130599

/-- `sqrt(3^and(1, n))^(n-1)` -/
def P12157176132696557088.Spec : Prop :=
  ∀ n, P12157176132696557088.a n = (A130599 n : ℝ)

end A130599

/-! ## A130599.P9633952839522707150

`3^floor(n^and(1, n)/2)`
-/

namespace A130599.P9633952839522707150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (⌊(n ^ Nat.land 1 n : ℚ) / 2⌋ : ℤ)

end

end A130599.P9633952839522707150

namespace A130599

/-- `3^floor(n^and(1, n)/2)` -/
def P9633952839522707150.Spec : Prop :=
  ∀ n, P9633952839522707150.a n = (A130599 n : ℚ)

end A130599

/-! ## A130599.P6267450538717851623

`(2-(-1)^n)^floor(n/2)`
-/

namespace A130599.P6267450538717851623
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 - (-1) ^ n : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A130599.P6267450538717851623

namespace A130599

/-- `(2-(-1)^n)^floor(n/2)` -/
def P6267450538717851623.Spec : Prop :=
  ∀ n, P6267450538717851623.a n = (A130599 n : ℚ)

end A130599

/-! ## A130599.P3800874233210365352

`(2-(-1)^n)*a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A130599.P3800874233210365352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (2 - (-1) ^ n) * a (n - 2)

end

end A130599.P3800874233210365352

namespace A130599

/-- `(2-(-1)^n)*a(n-2)` -/
def P3800874233210365352.Spec : Prop :=
  ∀ n, P3800874233210365352.a n = A130599 n

end A130599

/-! ## A130599.P3258077447441444520

`floor(3/gcd(2, n)*a(n-2))` with `a(0)=1, a(1)=1`
-/

namespace A130599.P3258077447441444520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ⌊3 / (Nat.gcd 2 n : ℚ) * (a (n - 2) : ℚ)⌋

end

end A130599.P3258077447441444520

namespace A130599

/-- `floor(3/gcd(2, n)*a(n-2))` -/
def P3258077447441444520.Spec : Prop :=
  ∀ n, P3258077447441444520.a n = A130599 n

end A130599

/-! ## A130599.P6751190471606635968

`(and(3, 2*n+1)^((n-1)/4))²`
-/

namespace A130599.P6751190471606635968
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Nat.land 3 (2 * n + 1) : ℝ) ^ (((n : ℤ) - 1 : ℚ) / 4 : ℝ)) ^ 2

end

end A130599.P6751190471606635968

namespace A130599

/-- `(and(3, 2*n+1)^((n-1)/4))²` -/
def P6751190471606635968.Spec : Prop :=
  ∀ n, P6751190471606635968.a n = (A130599 n : ℝ)

end A130599

/-! ## A130599.P13330363440293179980

`ceil(and(3, 2*n+1)^((n-1)/2))`
-/

namespace A130599.P13330363440293179980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.land 3 (2 * n + 1) : ℝ) ^ (((n : ℤ) - 1 : ℚ) / 2 : ℝ)⌉

end

end A130599.P13330363440293179980

namespace A130599

/-- `ceil(and(3, 2*n+1)^((n-1)/2))` -/
def P13330363440293179980.Spec : Prop :=
  ∀ n, P13330363440293179980.a n = A130599 n

end A130599

/-! ## A130599.P8882659831399080631

`round(and(3, 2*n+1)^((n-1)/2))`
-/

namespace A130599.P8882659831399080631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.land 3 (2 * n + 1) : ℝ) ^ (((n : ℤ) - 1 : ℚ) / 2 : ℝ))

end

end A130599.P8882659831399080631

namespace A130599

/-- `round(and(3, 2*n+1)^((n-1)/2))` -/
def P8882659831399080631.Spec : Prop :=
  ∀ n, P8882659831399080631.a n = A130599 n

end A130599

/-! ## A130599.P1229697145586907436

`gcd(1-a(n-1), 3*a(n-2))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A130599.P1229697145586907436
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Int.gcd (1 - (a (n - 1) : ℤ)) (3 * a (n - 2) : ℤ)

end

end A130599.P1229697145586907436

namespace A130599

/-- `gcd(1-a(n-1), 3*a(n-2))` -/
def P1229697145586907436.Spec : Prop :=
  ∀ n, (P1229697145586907436.a n : ℤ) = A130599 n

end A130599

/-! ## A130599.P2016848164175134413

`A074324(lcm(2, n)-n)`
-/

namespace A130599.P2016848164175134413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074324 (Nat.lcm 2 n - n)

end

end A130599.P2016848164175134413

namespace A130599

/-- `A074324(lcm(2, n)-n)` -/
def P2016848164175134413.Spec : Prop :=
  ∀ n, P2016848164175134413.a n = A130599 n

end A130599

/-! ## A130599.P9359315180091198493

`A108411(n*and(1, n))`
-/

namespace A130599.P9359315180091198493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108411 (n * Nat.land 1 n)

end

end A130599.P9359315180091198493

namespace A130599

/-- `A108411(n*and(1, n))` -/
def P9359315180091198493.Spec : Prop :=
  ∀ n, P9359315180091198493.a n = A130599 n

end A130599

/-! ## A130599.P11960836823935085150

`A182522(n*and(1, n))`
-/

namespace A130599.P11960836823935085150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (n * Nat.land 1 n)

end

end A130599.P11960836823935085150

namespace A130599

/-- `A182522(n*and(1, n))` -/
def P11960836823935085150.Spec : Prop :=
  ∀ n, P11960836823935085150.a n = A130599 n

end A130599

/-! ## A130599.P10354854250833720385

`A018051(A019425(n))`
-/

namespace A130599.P10354854250833720385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018051 (A019425 n).toNat

end

end A130599.P10354854250833720385

namespace A130599

/-- `A018051(A019425(n))` -/
def P10354854250833720385.Spec : Prop :=
  ∀ n, P10354854250833720385.a n = A130599 n

end A130599

/-! ## A130599.P11216399737814481191

`A030439(A093178(n))`
-/

namespace A130599.P11216399737814481191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030439 (A093178 n).toNat

end

end A130599.P11216399737814481191

namespace A130599

/-- `A030439(A093178(n))` -/
def P11216399737814481191.Spec : Prop :=
  ∀ n, P11216399737814481191.a n = A130599 n

end A130599

/-! ## A130599.P14789936122652244358

`A017913(A124625(n))`
-/

namespace A130599.P14789936122652244358
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017913 (A124625 n).toNat

end

end A130599.P14789936122652244358

namespace A130599

/-- `A017913(A124625(n))` -/
def P14789936122652244358.Spec : Prop :=
  ∀ n, P14789936122652244358.a n = A130599 n

end A130599

