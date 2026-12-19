import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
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
import Seq.B000.C023
import Seq.B000.C025
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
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
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C051
import Seq.B000.C053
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
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
# A055800: Triangle T read by rows: T(i,0)=1 for i >= 0; T(i,i)=0 for i >= 1; T(i,j) = Sum_{k=1..floor(i/2)} T(i-2k,j-2k+1) for 1 <= j <= i-1, where T(m,n) := 0 if m < 0 or n < 0.

The programs for A055800, there is no canonical definition to state claims against.
-/

/-! ## A055800.P836017567906038806

`A165034(∑{d}[A304482(n), A304482(#)])`
-/

namespace A055800.P836017567906038806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304482 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165034 (∑ d ∈ Nat.divisors (f1 n).natAbs, A304482 d).toNat

end

end A055800.P836017567906038806

/-! ## A055800.P6526844277144660504

`A124766(A000120(n+1)*A304482(n))`
-/

namespace A055800.P6526844277144660504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124766 (A000120 (n + 1) * A304482 n).toNat

end

end A055800.P6526844277144660504

/-! ## A055800.P7391132024784126195

`gcd(A070936(n), A243148(A058710(n)))`
-/

namespace A055800.P7391132024784126195
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A070936 n) (A243148 (A058710 n).toNat)

end

end A055800.P7391132024784126195

/-! ## A055800.P12691891806329665814

`gcd(A154782(A165253(n)), A291678(n))`
-/

namespace A055800.P12691891806329665814
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A154782 (A165253 n).toNat) (A291678 n)

end

end A055800.P12691891806329665814

/-! ## A055800.P11130407417858309808

`A070936(n)+A070109(A005253(n))`
-/

namespace A055800.P11130407417858309808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070936 n + A070109 (A005253 n).toNat

end

end A055800.P11130407417858309808

/-!
# A055801: Triangle T read by rows: T(i,0)=T(i,i)=1, T(i,j) = Sum_{k=1..floor(n/2)} T(i-2k, j-2k+1) for 1<=j<=i-1, where T(m,n) := 0 if m<0 or n<0.

The programs for A055801, the canonical program `A055801.P9484880934643462910` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055801 has offset 0).

The definition of A055801 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5151 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055801.P9484880934643462910

`A208245(A056943(n)+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055801

/-- `A208245(A056943(n)+1)` -/
def P9484880934643462910.Spec : Prop :=
  ∀ n, P9484880934643462910.a n = A055801 n

theorem P9484880934643462910.correct : P9484880934643462910.Spec := by
  intro n
  simp only [A055801]

end A055801

/-! ## A055801.P7723918758877161962

`ceil(A185422(n+1)/A185420(n+1))`
-/

namespace A055801.P7723918758877161962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A185422 (n + 1) : ℚ) / (A185420 (n + 1) : ℚ)⌉

end

end A055801.P7723918758877161962

namespace A055801

/-- `ceil(A185422(n+1)/A185420(n+1))` -/
def P7723918758877161962.Spec : Prop :=
  ∀ n, P7723918758877161962.a n = A055801 n

end A055801

/-! ## A055801.P10956655157417191031

`A390256(A303694(n))`
-/

namespace A055801.P10956655157417191031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390256 (A303694 n).toNat

end

end A055801.P10956655157417191031

namespace A055801

/-- `A390256(A303694(n))` -/
def P10956655157417191031.Spec : Prop :=
  ∀ n, P10956655157417191031.a n = A055801 n

end A055801

/-! ## A055801.P14478339081021616153

`A043543(A274391(n))`
-/

namespace A055801.P14478339081021616153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043543 (A274391 n).toNat

end

end A055801.P14478339081021616153

namespace A055801

/-- `A043543(A274391(n))` -/
def P14478339081021616153.Spec : Prop :=
  ∀ n, P14478339081021616153.a n = A055801 n

end A055801

/-! ## A055801.P7355617665273559397

`A043539(A293724(n))`
-/

namespace A055801.P7355617665273559397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043539 (A293724 n).toNat

end

end A055801.P7355617665273559397

namespace A055801

/-- `A043539(A293724(n))` -/
def P7355617665273559397.Spec : Prop :=
  ∀ n, P7355617665273559397.a n = A055801 n

end A055801

/-!
# A055802: a(n) = T(n,n-2), array T as in A055801.

The programs for A055802, the canonical program `A055802.P11131128065429116404` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055802 has offset 2).

The definition of A055802 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055802.P11131128065429116404

`ogf((1-2x^2+x^3+2x^4-x^5)/(1-x-2x^2+2x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055802

/-- `ogf((1-2x^2+x^3+2x^4-x^5)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P11131128065429116404.Spec : Prop :=
  ∀ n, P11131128065429116404.a n = A055802 (n + 2)

theorem P11131128065429116404.correct : P11131128065429116404.Spec := by
  intro n
  simp only [A055802, Nat.add_sub_cancel]

end A055802

/-! ## A055802.P3816379844816123006

`floor(a(n-2)+n/2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055802.P3816379844816123006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  ⌊(a (n - 2) : ℚ) + (n : ℚ) / 2⌋

end

end A055802.P3816379844816123006

namespace A055802

/-- `floor(a(n-2)+n/2)` -/
def P3816379844816123006.Spec : Prop :=
  ∀ n, P3816379844816123006.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P2154328604383530271

`∑[floor(n/2-a(n-1))]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A055802.P2154328604383530271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n f1 =>
  ⌊(n : ℚ) / 2 - (f1 (n - 1) : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055802.P2154328604383530271

namespace A055802

/-- `∑[floor(n/2-a(n-1))]` -/
def P2154328604383530271.Spec : Prop :=
  ∀ n, P2154328604383530271.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P15690703968148053948

`∑[(n-a(n-1))%∑[n%2]]` with `a(0)=1`
-/

namespace A055802.P15690703968148053948
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  Int.tmod ((n : ℤ) - f1 (n - 1)) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055802.P15690703968148053948

namespace A055802

/-- `∑[(n-a(n-1))%∑[n%2]]` -/
def P15690703968148053948.Spec : Prop :=
  ∀ n, P15690703968148053948.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P386538260223494229

`a(or(1, n-4))+n-2` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2`
-/

namespace A055802.P386538260223494229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 2] fun n a =>
  a (Int.lor 1 ((n : ℤ) - 4)).toNat + ((n : ℤ) - 2)

end

end A055802.P386538260223494229

namespace A055802

/-- `a(or(1, n-4))+n-2` -/
def P386538260223494229.Spec : Prop :=
  ∀ n, P386538260223494229.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P9542581682659638207

`ceil((n-1)/2)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055802.P9542581682659638207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  ⌈((n : ℤ) - 1 : ℚ) / 2⌉ + a (n - 2)

end

end A055802.P9542581682659638207

namespace A055802

/-- `ceil((n-1)/2)+a(n-2)` -/
def P9542581682659638207.Spec : Prop :=
  ∀ n, P9542581682659638207.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P6240817152753695359

`a(n-2)-floor((1-n)/2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055802.P6240817152753695359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  a (n - 2) - ⌊(1 - (n : ℤ) : ℚ) / 2⌋

end

end A055802.P6240817152753695359

namespace A055802

/-- `a(n-2)-floor((1-n)/2)` -/
def P6240817152753695359.Spec : Prop :=
  ∀ n, P6240817152753695359.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P14284824308372810214

`∑[gcd(a(n-2)+1, n-2)]` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A055802.P14284824308372810214
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 0] fun n f1 =>
  Int.gcd (f1 (n - 2) + 1 : ℤ) ((n : ℤ) - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055802.P14284824308372810214

namespace A055802

/-- `∑[gcd(a(n-2)+1, n-2)]` -/
def P14284824308372810214.Spec : Prop :=
  ∀ n, (P14284824308372810214.a n : ℤ) = A055802 (n + 2)

end A055802

/-! ## A055802.P4378741579990779448

`∑[a(n-2)+1]-(a(n-1)+n)` with `a(0)=1, a(1)=1`
-/

namespace A055802.P4378741579990779448
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (a (n - 1) + (n : ℤ))

end

end A055802.P4378741579990779448

namespace A055802

/-- `∑[a(n-2)+1]-(a(n-1)+n)` -/
def P4378741579990779448.Spec : Prop :=
  ∀ n, P4378741579990779448.a n = A055802 (n + 2)

/-- Found by the tactic `keepers_merged`. -/
theorem P4378741579990779448.correct : P4378741579990779448.Spec := by
  sequence_tactic Tactics.keepers_merged [A055802] [A055802.P4378741579990779448.f1, A055802.P4378741579990779448.a, A055802.P11131128065429116404.a] []

end A055802

/-! ## A055802.P18270832345566874034

`ceil((A152919(n+1)-n)/2)`
-/

namespace A055802.P18270832345566874034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A152919 (n + 1) - (n : ℤ) : ℚ) / 2⌉

end

end A055802.P18270832345566874034

namespace A055802

/-- `ceil((A152919(n+1)-n)/2)` -/
def P18270832345566874034.Spec : Prop :=
  ∀ n, P18270832345566874034.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P16759031733779468817

`A076921(n)+1-a(n-1)` with `a(0)=1`
-/

namespace A055802.P16759031733779468817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076921 n + (1 - a (n - 1))

end

end A055802.P16759031733779468817

namespace A055802

/-- `A076921(n)+1-a(n-1)` -/
def P16759031733779468817.Spec : Prop :=
  ∀ n, P16759031733779468817.a n = A055802 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16759031733779468817.correct : P16759031733779468817.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055802] [A055802.P16759031733779468817.a, A055802.P11131128065429116404.a] [A076921, A076921.P14368931979936083328.a]

end A055802

/-! ## A055802.P12109565420914163457

`∑[floor(A266449(n)/4)+1]-n`
-/

namespace A055802.P12109565420914163457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A266449 n : ℚ) / 4⌋ + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)

end

end A055802.P12109565420914163457

namespace A055802

/-- `∑[floor(A266449(n)/4)+1]-n` -/
def P12109565420914163457.Spec : Prop :=
  ∀ n, P12109565420914163457.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P3698992561157776052

`A258087(n)-A078126(n)`
-/

namespace A055802.P3698992561157776052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258087 n - A078126 n

end

end A055802.P3698992561157776052

namespace A055802

/-- `A258087(n)-A078126(n)` -/
def P3698992561157776052.Spec : Prop :=
  ∀ n, P3698992561157776052.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P7840209319183902746

`A212342(n)-A272058(n)`
-/

namespace A055802.P7840209319183902746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212342 n - A272058 n

end

end A055802.P7840209319183902746

namespace A055802

/-- `A212342(n)-A272058(n)` -/
def P7840209319183902746.Spec : Prop :=
  ∀ n, P7840209319183902746.a n = A055802 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P7840209319183902746.correct : P7840209319183902746.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055802, Nat.add_sub_cancel, A055802.P7840209319183902746.a, A055802.P11131128065429116404.a, A212342, A212342.P14933831444903639263.a, A272058, A272058.P14044332220827477355.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 0, -2, 1, 2, -1] [1, -1, -2, 2, 1, -1] [1] [1, -1, -2, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055802

/-! ## A055802.P1798434027274866574

`A134519(A004275(n)+1-n)`
-/

namespace A055802.P1798434027274866574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134519 (A004275 n + (1 - (n : ℤ))).toNat

end

end A055802.P1798434027274866574

namespace A055802

/-- `A134519(A004275(n)+1-n)` -/
def P1798434027274866574.Spec : Prop :=
  ∀ n, P1798434027274866574.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P1763666918207678616

`A101881(n)-A063196(n+1)`
-/

namespace A055802.P1763666918207678616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101881 n - A063196 (n + 1)

end

end A055802.P1763666918207678616

namespace A055802

/-- `A101881(n)-A063196(n+1)` -/
def P1763666918207678616.Spec : Prop :=
  ∀ n, P1763666918207678616.a n = A055802 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1763666918207678616.correct : P1763666918207678616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055802] [A055802.P1763666918207678616.a, A055802.P11131128065429116404.a] [A063196, A063196.P6542515056253574600.a, A101881, A101881.P5563708252841182113.a]

end A055802

/-! ## A055802.P5106369612075835163

`A152919(n+1)-A165157(n)`
-/

namespace A055802.P5106369612075835163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152919 (n + 1) - A165157 n

end

end A055802.P5106369612075835163

namespace A055802

/-- `A152919(n+1)-A165157(n)` -/
def P5106369612075835163.Spec : Prop :=
  ∀ n, P5106369612075835163.a n = A055802 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5106369612075835163.correct : P5106369612075835163.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055802] [A055802.P5106369612075835163.a, A055802.P11131128065429116404.a] [A152919, A152919.P2511929411854388023.a, A165157, A165157.P4182987027322002924.a]

end A055802

/-! ## A055802.P8721310284139086235

`A114220((n+1)%(2*n+1))`
-/

namespace A055802.P8721310284139086235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114220 ((n + 1) % (2 * n + 1))

end

end A055802.P8721310284139086235

namespace A055802

/-- `A114220((n+1)%(2*n+1))` -/
def P8721310284139086235.Spec : Prop :=
  ∀ n, P8721310284139086235.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P5978534485404299057

`max(A114220(n), A114220(n+1))`
-/

namespace A055802.P5978534485404299057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A114220 n) (A114220 (n + 1))

end

end A055802.P5978534485404299057

namespace A055802

/-- `max(A114220(n), A114220(n+1))` -/
def P5978534485404299057.Spec : Prop :=
  ∀ n, P5978534485404299057.a n = A055802 (n + 2)

end A055802

/-! ## A055802.P221393733649819312

`A114092(A325168(n+1))`
-/

namespace A055802.P221393733649819312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114092 (A325168 (n + 1)).toNat

end

end A055802.P221393733649819312

namespace A055802

/-- `A114092(A325168(n+1))` -/
def P221393733649819312.Spec : Prop :=
  ∀ n, P221393733649819312.a n = A055802 (n + 2)

end A055802

/-!
# A055803: a(n) = T(n,n-3), array T as in A055801.

The programs for A055803, the canonical program `A055803.P11624427999677317650` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055803 has offset 3).

The definition of A055803 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055803.P11624427999677317650

`ogf((1-3x^2+x^3+4x^4-x^5-2x^6+x^7)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055803

/-- `ogf((1-3x^2+x^3+4x^4-x^5-2x^6+x^7)/(1-x-3x^2+3x^3+3x^4-3x^5-x^6+x^7))` -/
def P11624427999677317650.Spec : Prop :=
  ∀ n, P11624427999677317650.a n = A055803 (n + 3)

theorem P11624427999677317650.correct : P11624427999677317650.Spec := by
  intro n
  simp only [A055803, Nat.add_sub_cancel]

end A055803

/-! ## A055803.P12309034414500423932

`A114220(n)+a(n-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A055803.P12309034414500423932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A114220 n + a (n - 2)

end

end A055803.P12309034414500423932

namespace A055803

/-- `A114220(n)+a(n-2)` -/
def P12309034414500423932.Spec : Prop :=
  ∀ n, P12309034414500423932.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P13110263108195283553

`A000125(A065033(n))-A152271(n)`
-/

namespace A055803.P13110263108195283553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 (A065033 n).toNat - A152271 n

end

end A055803.P13110263108195283553

namespace A055803

/-- `A000125(A065033(n))-A152271(n)` -/
def P13110263108195283553.Spec : Prop :=
  ∀ n, P13110263108195283553.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P649129884891234357

`A055804(n+4)-A000332(A008619(n))`
-/

namespace A055803.P649129884891234357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055804 (n + 4) - A000332 (A008619 n).toNat

end

end A055803.P649129884891234357

namespace A055803

/-- `A055804(n+4)-A000332(A008619(n))` -/
def P649129884891234357.Spec : Prop :=
  ∀ n, P649129884891234357.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P1375185588759364502

`A000125(A065033(n))-A133265(n)/2`
-/

namespace A055803.P1375185588759364502
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000125 (A065033 n).toNat : ℚ) - (A133265 n : ℚ) / 2

end

end A055803.P1375185588759364502

namespace A055803

/-- `A000125(A065033(n))-A133265(n)/2` -/
def P1375185588759364502.Spec : Prop :=
  ∀ n, P1375185588759364502.a n = (A055803 (n + 3) : ℚ)

end A055803

/-! ## A055803.P2289295031290166696

`A055804(n+4)-A000332(A004526(n)+1)`
-/

namespace A055803.P2289295031290166696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055804 (n + 4) - A000332 (A004526 n + 1).toNat

end

end A055803.P2289295031290166696

namespace A055803

/-- `A055804(n+4)-A000332(A004526(n)+1)` -/
def P2289295031290166696.Spec : Prop :=
  ∀ n, P2289295031290166696.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P5583091907189406067

`A000125(A065033(n))-A065033(A093178(n))`
-/

namespace A055803.P5583091907189406067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 (A065033 n).toNat - A065033 (A093178 n).toNat

end

end A055803.P5583091907189406067

namespace A055803

/-- `A000125(A065033(n))-A065033(A093178(n))` -/
def P5583091907189406067.Spec : Prop :=
  ∀ n, P5583091907189406067.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P6089420260336033319

`A000125(A065033(n))-A065033(A133265(n))`
-/

namespace A055803.P6089420260336033319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 (A065033 n).toNat - A065033 (A133265 n).toNat

end

end A055803.P6089420260336033319

namespace A055803

/-- `A000125(A065033(n))-A065033(A133265(n))` -/
def P6089420260336033319.Spec : Prop :=
  ∀ n, P6089420260336033319.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P9786071846240923500

`A000125(A065033(n))-A057979(n+2)`
-/

namespace A055803.P9786071846240923500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000125 (A065033 n).toNat - A057979 (n + 2)

end

end A055803.P9786071846240923500

namespace A055803

/-- `A000125(A065033(n))-A057979(n+2)` -/
def P9786071846240923500.Spec : Prop :=
  ∀ n, P9786071846240923500.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P1003588680427647962

`A079487(A167614(n+1))-A004526(n)`
-/

namespace A055803.P1003588680427647962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079487 (A167614 (n + 1)).toNat - A004526 n

end

end A055803.P1003588680427647962

namespace A055803

/-- `A079487(A167614(n+1))-A004526(n)` -/
def P1003588680427647962.Spec : Prop :=
  ∀ n, P1003588680427647962.a n = A055803 (n + 3)

end A055803

/-! ## A055803.P8333951320624402290

`A055801(∑[n+3]+n+3)`
-/

namespace A055803.P8333951320624402290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A055803.P8333951320624402290

namespace A055803

/-- `A055801(∑[n+3]+n+3)` -/
def P8333951320624402290.Spec : Prop :=
  ∀ n, P8333951320624402290.a n = A055803 (n + 3)

end A055803

/-!
# A055804: a(n) = T(n,n-4), array T as in A055801.

The programs for A055804, the canonical program `A055804.P6044844288458468299` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055804 has offset 4).

The definition of A055804 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055804.P6044844288458468299

`A175686(n-2)+a(n-1)` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055804

/-- `A175686(n-2)+a(n-1)` -/
def P6044844288458468299.Spec : Prop :=
  ∀ n, P6044844288458468299.a n = A055804 (n + 4)

theorem P6044844288458468299.correct : P6044844288458468299.Spec := by
  intro n
  simp only [A055804, Nat.add_sub_cancel]

end A055804

/-! ## A055804.P13521016837023353220

`A055803(n+3)+A000332(A008619(n))`
-/

namespace A055804.P13521016837023353220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055803 (n + 3) + A000332 (A008619 n).toNat

end

end A055804.P13521016837023353220

namespace A055804

/-- `A055803(n+3)+A000332(A008619(n))` -/
def P13521016837023353220.Spec : Prop :=
  ∀ n, P13521016837023353220.a n = A055804 (n + 4)

end A055804

/-! ## A055804.P10423266076363364327

`A055803(n+3)+A000332(A004526(n)+1)`
-/

namespace A055804.P10423266076363364327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055803 (n + 3) + A000332 (A004526 n + 1).toNat

end

end A055804.P10423266076363364327

namespace A055804

/-- `A055803(n+3)+A000332(A004526(n)+1)` -/
def P10423266076363364327.Spec : Prop :=
  ∀ n, P10423266076363364327.a n = A055804 (n + 4)

end A055804

/-! ## A055804.P1697321458373205744

`A055803(n+3)+A000332(A123108(n)+1)`
-/

namespace A055804.P1697321458373205744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055803 (n + 3) + A000332 (A123108 n + 1).toNat

end

end A055804.P1697321458373205744

namespace A055804

/-- `A055803(n+3)+A000332(A123108(n)+1)` -/
def P1697321458373205744.Spec : Prop :=
  ∀ n, P1697321458373205744.a n = A055804 (n + 4)

end A055804

/-! ## A055804.P17103603956721956251

`A055803(n+3)+A000332(A065033(n+1))`
-/

namespace A055804.P17103603956721956251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055803 (n + 3) + A000332 (A065033 (n + 1)).toNat

end

end A055804.P17103603956721956251

namespace A055804

/-- `A055803(n+3)+A000332(A065033(n+1))` -/
def P17103603956721956251.Spec : Prop :=
  ∀ n, P17103603956721956251.a n = A055804 (n + 4)

end A055804

/-! ## A055804.P13209884260569384285

`∑[A055800(A052905(n-char[2]))]`
-/

namespace A055804.P13209884260569384285
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055800 (A052905 (n - (if ∃ j, f2 j = n then 1 else 0))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055804.P13209884260569384285

namespace A055804

/-- `∑[A055800(A052905(n-char[2]))]` -/
def P13209884260569384285.Spec : Prop :=
  ∀ n, P13209884260569384285.a n = A055804 (n + 4)

end A055804

/-! ## A055804.P2306038767072412754

`A055801(∑[n+5]+5)`
-/

namespace A055804.P2306038767072412754
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A055804.P2306038767072412754

namespace A055804

/-- `A055801(∑[n+5]+5)` -/
def P2306038767072412754.Spec : Prop :=
  ∀ n, P2306038767072412754.a n = A055804 (n + 4)

end A055804

/-! ## A055804.P13592870737393978767

`A208245(A052905(n)+10)`
-/

namespace A055804.P13592870737393978767
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208245 (A052905 n + 10).toNat

end

end A055804.P13592870737393978767

namespace A055804

/-- `A208245(A052905(n)+10)` -/
def P13592870737393978767.Spec : Prop :=
  ∀ n, P13592870737393978767.a n = A055804 (n + 4)

end A055804

/-!
# A055805: a(n) = T(n,n-5), array T as in A055801.

The programs for A055805, the canonical program `A055805.P5808082806606329366` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055805 has offset 5).

The definition of A055805 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055805.P5808082806606329366

`ogf((1-5x^2+x^3+11x^4-3x^5-12x^6+5x^7+7x^8-3x^9-2x^10+x^11)/(1-x-5x^2+5x^3+10x^4-10x^5-10x^6+10x^7+5x^8-5x^9-x^10+x^11))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055805

/-- `ogf((1-5x^2+x^3+11x^4-3x^5-12x^6+5x^7+7x^8-3x^9-2x^10+x^11)/(1-x-5x^2+5x^3+10x^4-10x^5-10x^6+10x^7+5x^8-5x^9-x^10+x^11))` -/
def P5808082806606329366.Spec : Prop :=
  ∀ n, P5808082806606329366.a n = A055805 (n + 5)

theorem P5808082806606329366.correct : P5808082806606329366.Spec := by
  intro n
  simp only [A055805, Nat.add_sub_cancel]

end A055805

/-! ## A055805.P2267345853638179021

`A055801(A055999(n+3))`
-/

namespace A055805.P2267345853638179021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (A055999 (n + 3)).toNat

end

end A055805.P2267345853638179021

namespace A055805

/-- `A055801(A055999(n+3))` -/
def P2267345853638179021.Spec : Prop :=
  ∀ n, P2267345853638179021.a n = A055805 (n + 5)

end A055805

/-! ## A055805.P240786155102207605

`A208245(A155212(n)+14)`
-/

namespace A055805.P240786155102207605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208245 (A155212 n + 14).toNat

end

end A055805.P240786155102207605

namespace A055805

/-- `A208245(A155212(n)+14)` -/
def P240786155102207605.Spec : Prop :=
  ∀ n, P240786155102207605.a n = A055805 (n + 5)

end A055805

/-! ## A055805.P15068704354923162652

`A072621(A393296(n))`
-/

namespace A055805.P15068704354923162652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072621 (A393296 n).toNat

end

end A055805.P15068704354923162652

namespace A055805

/-- `A072621(A393296(n))` -/
def P15068704354923162652.Spec : Prop :=
  ∀ n, P15068704354923162652.a n = A055805 (n + 5)

end A055805

/-! ## A055805.P17428591442228572109

`A085761(A383804(n+1))`
-/

namespace A055805.P17428591442228572109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085761 (A383804 (n + 1)).toNat

end

end A055805.P17428591442228572109

namespace A055805

/-- `A085761(A383804(n+1))` -/
def P17428591442228572109.Spec : Prop :=
  ∀ n, P17428591442228572109.a n = A055805 (n + 5)

end A055805

/-!
# A055806: a(n) = T(n,n-6), array T as in A055801.

The programs for A055806, the canonical program `A055806.P10219175864690399816` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055806 has offset 6).

The definition of A055806 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055806.P10219175864690399816

`ogf((1-6x^2+x^3+16x^4-4x^5-23x^6+8x^7+20x^8-8x^9-9x^10+4x^11+2x^12-x^13)/(1-x-6x^2+6x^3+15x^4-15x^5-20x^6+20x^7+15x^8-15x^9-6x^10+6x^11+x^12-x^13))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055806

/-- `ogf((1-6x^2+x^3+16x^4-4x^5-23x^6+8x^7+20x^8-8x^9-9x^10+4x^11+2x^12-x^13)/(1-x-6x^2+6x^3+15x^4-15x^5-20x^6+20x^7+15x^8-15x^9-6x^10+6x^11+x^12-x^13))` -/
def P10219175864690399816.Spec : Prop :=
  ∀ n, P10219175864690399816.a n = A055806 (n + 6)

theorem P10219175864690399816.correct : P10219175864690399816.Spec := by
  intro n
  simp only [A055806, Nat.add_sub_cancel]

end A055806

/-! ## A055806.P8451568927073657172

`A055801(A055999(n+4)-1)`
-/

namespace A055806.P8451568927073657172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055801 (A055999 (n + 4) - 1).toNat

end

end A055806.P8451568927073657172

namespace A055806

/-- `A055801(A055999(n+4)-1)` -/
def P8451568927073657172.Spec : Prop :=
  ∀ n, P8451568927073657172.a n = A055806 (n + 6)

end A055806

/-! ## A055806.P9603398341553134533

`fp[log2(A368874(n+1))]`
-/

namespace A055806.P9603398341553134533
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A368874 (n + 1) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℝ) < f1 j) 0

end

end A055806.P9603398341553134533

namespace A055806

/-- `fp[log2(A368874(n+1))]` -/
def P9603398341553134533.Spec : Prop :=
  ∀ n, (P9603398341553134533.a n : ℤ) = A055806 (n + 6)

end A055806

/-! ## A055806.P6904121379854631519

`A204164(A077997(n))`
-/

namespace A055806.P6904121379854631519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204164 (A077997 n).toNat

end

end A055806.P6904121379854631519

namespace A055806

/-- `A204164(A077997(n))` -/
def P6904121379854631519.Spec : Prop :=
  ∀ n, P6904121379854631519.a n = A055806 (n + 6)

end A055806

/-!
# A055807: Triangle T read by rows: T(i,j) = R(i-j,j), where R(i,0) = 1 for i >= 0, R(0,j) = 0 for j >= 1, and R(i,j) = Sum_{h=0..i-1, k=0..j} R(h,k) for i >= 1 and j >= 1.

The programs for A055807, there is no canonical definition to state claims against.
-/

/-! ## A055807.P1963424001596650241

`A055818(n)-A062110(A028310(n))`
-/

namespace A055807.P1963424001596650241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 n - A062110 (A028310 n).toNat

end

end A055807.P1963424001596650241

/-! ## A055807.P17613693243734159287

`A050143(gcd(A038722(n+1), A198954(n)))`
-/

namespace A055807.P17613693243734159287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050143 (Int.gcd (A038722 (n + 1)) (A198954 n))

end

end A055807.P17613693243734159287

/-! ## A055807.P579436493872447028

`A050143(A038722(1+n))`
-/

namespace A055807.P579436493872447028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050143 (A038722 (1 + n)).toNat

end

end A055807.P579436493872447028

/-! ## A055807.P8899471895883786014

`A055818(n)-A062110(n)%A000711(n)`
-/

namespace A055807.P8899471895883786014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 n - Int.tmod (A062110 n) (A000711 n)

end

end A055807.P8899471895883786014

/-! ## A055807.P9206774942299687275

`A364285(A057427(A000225(n))+n)`
-/

namespace A055807.P9206774942299687275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364285 (A057427 (A000225 n).toNat + (n : ℤ)).toNat

end

end A055807.P9206774942299687275

/-!
# A055808: a(n) and floor(a(n)/4) are both squares; i.e., squares that remain squares when written in base 4 and last digit is removed.

The programs for A055808, the canonical program `A055808.P13325420301427280520` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055808 has offset 0).

The definition of A055808 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055808.P13325420301427280520

`floor(2*n²/(1+n))²`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055808

/-- `floor(2*n²/(1+n))²` -/
def P13325420301427280520.Spec : Prop :=
  ∀ n, P13325420301427280520.a n = A055808 n

theorem P13325420301427280520.correct : P13325420301427280520.Spec := by
  intro n
  simp only [A055808]

end A055808

/-! ## A055808.P1023297515588628449

`ogf((x+x^2+7x^3-x^4)/(1-3x+3x^2-x^3))`
-/

namespace A055808.P1023297515588628449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 1, 7, -1] [1, -3, 3, -1] n

end

end A055808.P1023297515588628449

namespace A055808

/-- `ogf((x+x^2+7x^3-x^4)/(1-3x+3x^2-x^3))` -/
def P1023297515588628449.Spec : Prop :=
  ∀ n, P1023297515588628449.a n = A055808 n

end A055808

/-! ## A055808.P14479567839855120893

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=16, a(4)=36`
-/

namespace A055808.P14479567839855120893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 4, 16, 36] fun n a =>
  3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A055808.P14479567839855120893

namespace A055808

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P14479567839855120893.Spec : Prop :=
  ∀ n, P14479567839855120893.a n = A055808 n

end A055808

/-! ## A055808.P9179026206440071079

`record[n^gcd(2, n)]`
-/

namespace A055808.P9179026206440071079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ Nat.gcd 2 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055808.P9179026206440071079

namespace A055808

/-- `record[n^gcd(2, n)]` -/
def P9179026206440071079.Spec : Prop :=
  ∀ n, (P9179026206440071079.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P14766803282330682763

`record[xor(1, 1-n)²]`
-/

namespace A055808.P14766803282330682763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (1 - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055808.P14766803282330682763

namespace A055808

/-- `record[xor(1, 1-n)²]` -/
def P14766803282330682763.Spec : Prop :=
  ∀ n, P14766803282330682763.a n = A055808 n

end A055808

/-! ## A055808.P5204240344041539774

`record[gcd(n², n%2)]`
-/

namespace A055808.P5204240344041539774
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n ^ 2) (n % 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055808.P5204240344041539774

namespace A055808

/-- `record[gcd(n², n%2)]` -/
def P5204240344041539774.Spec : Prop :=
  ∀ n, (P5204240344041539774.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P17328499540639313247

`record[n²^(-1)^n]`
-/

namespace A055808.P17328499540639313247
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) ^ ((-1) ^ n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055808.P17328499540639313247

namespace A055808

/-- `record[n²^(-1)^n]` -/
def P17328499540639313247.Spec : Prop :=
  ∀ n, P17328499540639313247.a n = (A055808 n : ℚ)

end A055808

/-! ## A055808.P7413604936515673895

`comp[lcm(2, n)+3]^2`
-/

namespace A055808.P7413604936515673895
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ 2

end

end A055808.P7413604936515673895

namespace A055808

/-- `comp[lcm(2, n)+3]^2` -/
def P7413604936515673895.Spec : Prop :=
  ∀ n, (P7413604936515673895.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P10466715601900576313

`∪[(2*n)², 4^n]`
-/

namespace A055808.P10466715601900576313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n) ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A055808.P10466715601900576313

namespace A055808

/-- `∪[(2*n)², 4^n]` -/
def P10466715601900576313.Spec : Prop :=
  ∀ n, (P10466715601900576313.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P17623969746846108328

`filter[n², #^(#%2)]`
-/

namespace A055808.P17623969746846108328
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j ^ (f1 j % 2) = 1) n)

end

end A055808.P17623969746846108328

namespace A055808

/-- `filter[n², #^(#%2)]` -/
def P17623969746846108328.Spec : Prop :=
  ∀ n, (P17623969746846108328.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P14543875125439871610

`filter[n², #^and(1, #)]`
-/

namespace A055808.P14543875125439871610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => f1 j ^ Nat.land 1 (f1 j) = 1) n)

end

end A055808.P14543875125439871610

namespace A055808

/-- `filter[n², #^and(1, #)]` -/
def P14543875125439871610.Spec : Prop :=
  ∀ n, (P14543875125439871610.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P14353868774905152405

`comp[a(n-1)+2]²` with `a(0)=3`
-/

namespace A055808.P14353868774905152405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  f1 (n - 1) + 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n ^ 2

end

end A055808.P14353868774905152405

namespace A055808

/-- `comp[a(n-1)+2]²` -/
def P14353868774905152405.Spec : Prop :=
  ∀ n, (P14353868774905152405.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P10362617266601940303

`∪[2*n, (n+1)!]^2`
-/

namespace A055808.P10362617266601940303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n ^ 2

end

end A055808.P10362617266601940303

namespace A055808

/-- `∪[2*n, (n+1)!]^2` -/
def P10362617266601940303.Spec : Prop :=
  ∀ n, (P10362617266601940303.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P4888864413461579708

`∩[ceil((2*n/3)²), n²]`
-/

namespace A055808.P4888864413461579708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((2 * n : ℚ) / 3) ^ 2⌉

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A055808.P4888864413461579708

namespace A055808

/-- `∩[ceil((2*n/3)²), n²]` -/
def P4888864413461579708.Spec : Prop :=
  ∀ n, (P4888864413461579708.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P4132357136050237669

`(sqrt(a(n-1))+2)²` with `a(0)=0, a(1)=1, a(2)=4`
-/

namespace A055808.P4132357136050237669
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [0, 1, 4] fun n a =>
  (Real.sqrt (a (n - 1)) + 2) ^ 2

end

end A055808.P4132357136050237669

namespace A055808

/-- `(sqrt(a(n-1))+2)²` -/
def P4132357136050237669.Spec : Prop :=
  ∀ n, P4132357136050237669.a n = (A055808 n : ℝ)

end A055808

/-! ## A055808.P1712871294779251941

`record[a(n-1)+2]²` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A055808.P1712871294779251941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  f1 (n - 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A055808.P1712871294779251941

namespace A055808

/-- `record[a(n-1)+2]²` -/
def P1712871294779251941.Spec : Prop :=
  ∀ n, (P1712871294779251941.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P14159431546810519011

`fp[a(n-2)+1]²` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A055808.P14159431546810519011
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 3] fun n f1 =>
  f1 (n - 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 ^ 2

end

end A055808.P14159431546810519011

namespace A055808

/-- `fp[a(n-2)+1]²` -/
def P14159431546810519011.Spec : Prop :=
  ∀ n, (P14159431546810519011.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P12731400739398538837

`record[n-a(n-2)]²` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A055808.P12731400739398538837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0] fun n f1 =>
  (n : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) ^ 2

end

end A055808.P12731400739398538837

namespace A055808

/-- `record[n-a(n-2)]²` -/
def P12731400739398538837.Spec : Prop :=
  ∀ n, P12731400739398538837.a n = A055808 n

end A055808

/-! ## A055808.P13786254596720056525

`fo[n-a(n-1)]²` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A055808.P13786254596720056525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 2] fun n f1 =>
  (n : ℤ) - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 ^ 2

end

end A055808.P13786254596720056525

namespace A055808

/-- `fo[n-a(n-1)]²` -/
def P13786254596720056525.Spec : Prop :=
  ∀ n, (P13786254596720056525.a n : ℤ) = A055808 n

end A055808

/-! ## A055808.P1481905570189426213

`fp[n-a(n-1)]²` with `a(0)=1, a(1)=2, a(2)=3`
-/

namespace A055808.P1481905570189426213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 3] fun n f1 =>
  (n : ℤ) - f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 ^ 2

end

end A055808.P1481905570189426213

namespace A055808

/-- `fp[n-a(n-1)]²` -/
def P1481905570189426213.Spec : Prop :=
  ∀ n, (P1481905570189426213.a n : ℤ) = A055808 n

end A055808

/-!
# A055809: a(n) = T(n,n-4), array T as in A055807.

The programs for A055809, the canonical program `A055809.P17758799225180210004` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055809 has offset 4).

The definition of A055809 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055809.P17758799225180210004

`ogf((1+11x-22x^2+14x^3-3x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055809

/-- `ogf((1+11x-22x^2+14x^3-3x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P17758799225180210004.Spec : Prop :=
  ∀ n, P17758799225180210004.a n = A055809 (n + 4)

theorem P17758799225180210004.correct : P17758799225180210004.Spec := by
  intro n
  simp only [A055809, Nat.add_sub_cancel]

end A055809

/-! ## A055809.P4546525096803556593

`A000217(n+4)-(4-a(n-1))` with `a(0)=1, a(1)=15`
-/

namespace A055809.P4546525096803556593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  A000217 (n + 4) - (4 - a (n - 1))

end

end A055809.P4546525096803556593

namespace A055809

/-- `A000217(n+4)-(4-a(n-1))` -/
def P4546525096803556593.Spec : Prop :=
  ∀ n, P4546525096803556593.a n = A055809 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4546525096803556593.correct : P4546525096803556593.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055809] [A055809.P4546525096803556593.a, A055809.P17758799225180210004.a] [A000217, A000217.P10269402890581615239.a]

end A055809

/-! ## A055809.P4653344468819383154

`A264443(n)+A123932(n)`
-/

namespace A055809.P4653344468819383154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + A123932 n

end

end A055809.P4653344468819383154

namespace A055809

/-- `A264443(n)+A123932(n)` -/
def P4653344468819383154.Spec : Prop :=
  ∀ n, P4653344468819383154.a n = A055809 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P4653344468819383154.correct : P4653344468819383154.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055809, Nat.add_sub_cancel, A055809.P4653344468819383154.a, A055809.P17758799225180210004.a, A123932, A123932.P13081665394005273002.a, A264443, A264443.P17305780701701451161.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 11, -22, 14, -3] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 3] [1, -1] [1, -3, 3, -1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055809

/-! ## A055809.P11484340663221579086

`A264443(n)+A040000(n)²`
-/

namespace A055809.P11484340663221579086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + A040000 n ^ 2

end

end A055809.P11484340663221579086

namespace A055809

/-- `A264443(n)+A040000(n)²` -/
def P11484340663221579086.Spec : Prop :=
  ∀ n, P11484340663221579086.a n = A055809 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11484340663221579086.correct : P11484340663221579086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055809] [A055809.P11484340663221579086.a, A055809.P17758799225180210004.a] [A040000, A040000.P13981935369101830614.a, A264443, A264443.P17305780701701451161.a]

end A055809

/-! ## A055809.P2503989703020824413

`A264443(n)+4%A004767(n)`
-/

namespace A055809.P2503989703020824413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + Int.tmod 4 (A004767 n)

end

end A055809.P2503989703020824413

namespace A055809

/-- `A264443(n)+4%A004767(n)` -/
def P2503989703020824413.Spec : Prop :=
  ∀ n, P2503989703020824413.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P12051760453213614527

`A264443(n)+(2-A000007(n))²`
-/

namespace A055809.P12051760453213614527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + (2 - A000007 n) ^ 2

end

end A055809.P12051760453213614527

namespace A055809

/-- `A264443(n)+(2-A000007(n))²` -/
def P12051760453213614527.Spec : Prop :=
  ∀ n, P12051760453213614527.a n = A055809 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12051760453213614527.correct : P12051760453213614527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055809] [A055809.P12051760453213614527.a, A055809.P17758799225180210004.a] [A000007, A000007.P6599383543502402472.a, A264443, A264443.P17305780701701451161.a]

end A055809

/-! ## A055809.P24383322466301553

`A040000(n)²+A111396(n)-n`
-/

namespace A055809.P24383322466301553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n ^ 2 + (A111396 n - (n : ℤ))

end

end A055809.P24383322466301553

namespace A055809

/-- `A040000(n)²+A111396(n)-n` -/
def P24383322466301553.Spec : Prop :=
  ∀ n, P24383322466301553.a n = A055809 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P24383322466301553.correct : P24383322466301553.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055809] [A055809.P24383322466301553.a, A055809.P17758799225180210004.a] [A040000, A040000.P13981935369101830614.a, A111396, A111396.P7392532804184819900.a]

end A055809

/-! ## A055809.P7637637524472182285

`A023545(n+1)/A054977(n)-2`
-/

namespace A055809.P7637637524472182285
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023545 (n + 1) : ℚ) / (A054977 n : ℚ) - 2

end

end A055809.P7637637524472182285

namespace A055809

/-- `A023545(n+1)/A054977(n)-2` -/
def P7637637524472182285.Spec : Prop :=
  ∀ n, P7637637524472182285.a n = (A055809 (n + 4) : ℚ)

end A055809

/-! ## A055809.P17060953867148868924

`A264443(n)+gcd(2, A000010(n+2))²`
-/

namespace A055809.P17060953867148868924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + (Int.gcd 2 (A000010 (n + 2)) ^ 2 : ℤ)

end

end A055809.P17060953867148868924

namespace A055809

/-- `A264443(n)+gcd(2, A000010(n+2))²` -/
def P17060953867148868924.Spec : Prop :=
  ∀ n, P17060953867148868924.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P11395625497733743918

`A023545(n+1)-A040024(A003817(n))`
-/

namespace A055809.P11395625497733743918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) - A040024 (A003817 n).toNat

end

end A055809.P11395625497733743918

namespace A055809

/-- `A023545(n+1)-A040024(A003817(n))` -/
def P11395625497733743918.Spec : Prop :=
  ∀ n, P11395625497733743918.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P5435250273327636997

`A264443(n)+A008574(n/A028310(n))`
-/

namespace A055809.P5435250273327636997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + A008574 (SequenceMachineLib.roundAway ((n : ℚ) / (A028310 n : ℚ))).toNat

end

end A055809.P5435250273327636997

namespace A055809

/-- `A264443(n)+A008574(n/A028310(n))` -/
def P5435250273327636997.Spec : Prop :=
  ∀ n, P5435250273327636997.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P5662760411906250906

`A046691(n+2)+a(n-1)` with `a(0)=1, a(1)=15`
-/

namespace A055809.P5662760411906250906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 15] fun n a =>
  A046691 (n + 2) + a (n - 1)

end

end A055809.P5662760411906250906

namespace A055809

/-- `A046691(n+2)+a(n-1)` -/
def P5662760411906250906.Spec : Prop :=
  ∀ n, P5662760411906250906.a n = A055809 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5662760411906250906.correct : P5662760411906250906.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055809] [A055809.P5662760411906250906.a, A055809.P17758799225180210004.a] [A046691, A046691.P4440521238781218067.a]

end A055809

/-! ## A055809.P16553470801142138479

`A023545(n+1)-A020639(A001043(n+1))`
-/

namespace A055809.P16553470801142138479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) - A020639 (A001043 (n + 1)).toNat

end

end A055809.P16553470801142138479

namespace A055809

/-- `A023545(n+1)-A020639(A001043(n+1))` -/
def P16553470801142138479.Spec : Prop :=
  ∀ n, P16553470801142138479.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P16847739537979035593

`A264443(n)+A020639(A000118(n))²`
-/

namespace A055809.P16847739537979035593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + A020639 (A000118 n).toNat ^ 2

end

end A055809.P16847739537979035593

namespace A055809

/-- `A264443(n)+A020639(A000118(n))²` -/
def P16847739537979035593.Spec : Prop :=
  ∀ n, P16847739537979035593.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P16586311188391688974

`A023545(n+1)-A078311(A000040(n+1))`
-/

namespace A055809.P16586311188391688974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) - A078311 (A000040 (n + 1)).toNat

end

end A055809.P16586311188391688974

namespace A055809

/-- `A023545(n+1)-A078311(A000040(n+1))` -/
def P16586311188391688974.Spec : Prop :=
  ∀ n, P16586311188391688974.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P14173262968375573304

`A023545(n+1)-A020639(A069482(n+1))`
-/

namespace A055809.P14173262968375573304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023545 (n + 1) - A020639 (A069482 (n + 1)).toNat

end

end A055809.P14173262968375573304

namespace A055809

/-- `A023545(n+1)-A020639(A069482(n+1))` -/
def P14173262968375573304.Spec : Prop :=
  ∀ n, P14173262968375573304.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P4451810510221082237

`A059481(A167614(n+1))+A028347(n+2)`
-/

namespace A055809.P4451810510221082237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059481 (A167614 (n + 1)).toNat + A028347 (n + 2)

end

end A055809.P4451810510221082237

namespace A055809

/-- `A059481(A167614(n+1))+A028347(n+2)` -/
def P4451810510221082237.Spec : Prop :=
  ∀ n, P4451810510221082237.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P14877087434888411363

`A210038(∑[n+3])`
-/

namespace A055809.P14877087434888411363
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210038 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055809.P14877087434888411363

namespace A055809

/-- `A210038(∑[n+3])` -/
def P14877087434888411363.Spec : Prop :=
  ∀ n, P14877087434888411363.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P16216098964417546121

`A135856(∑[n+3])+2*n`
-/

namespace A055809.P16216098964417546121
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135856 (∑ j ∈ Finset.range (n + 1), f1 j) + (2 * n : ℤ)

end

end A055809.P16216098964417546121

namespace A055809

/-- `A135856(∑[n+3])+2*n` -/
def P16216098964417546121.Spec : Prop :=
  ∀ n, P16216098964417546121.a n = A055809 (n + 4)

end A055809

/-! ## A055809.P18052106307407595577

`record[A055807(A055999(n)+1)]`
-/

namespace A055809.P18052106307407595577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A055999 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055809.P18052106307407595577

namespace A055809

/-- `record[A055807(A055999(n)+1)]` -/
def P18052106307407595577.Spec : Prop :=
  ∀ n, P18052106307407595577.a n = A055809 (n + 4)

end A055809

/-!
# A055810: a(n) = T(n,n-5), array T as in A055807.

The programs for A055810, the canonical program `A055810.P9942999272333412712` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055810 has offset 5).

The definition of A055810 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055810.P9942999272333412712

`ogf((1+26x-65x^2+60x^3-25x^4+4x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055810

/-- `ogf((1+26x-65x^2+60x^3-25x^4+4x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P9942999272333412712.Spec : Prop :=
  ∀ n, P9942999272333412712.a n = A055810 (n + 5)

theorem P9942999272333412712.correct : P9942999272333412712.Spec := by
  intro n
  simp only [A055810, Nat.add_sub_cancel]

end A055810

/-! ## A055810.P3913804122985795468

`A006416(n+2)+A055821(n+4)*A057427(n)`
-/

namespace A055810.P3913804122985795468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006416 (n + 2) + A055821 (n + 4) * A057427 n

end

end A055810.P3913804122985795468

namespace A055810

/-- `A006416(n+2)+A055821(n+4)*A057427(n)` -/
def P3913804122985795468.Spec : Prop :=
  ∀ n, P3913804122985795468.a n = A055810 (n + 5)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3913804122985795468.correct : P3913804122985795468.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055810] [A055810.P3913804122985795468.a, A055810.P9942999272333412712.a] [A006416, A006416.P3279485994420315076.a, A055821, A055821.P13778445394197928995.a, A057427, A057427.P17645173493419391152.a]

end A055810

/-! ## A055810.P6926856874291708232

`A055809(n+4)+A055811(n+6)-A055822(n+5)`
-/

namespace A055810.P6926856874291708232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055809 (n + 4) + (A055811 (n + 6) - A055822 (n + 5))

end

end A055810.P6926856874291708232

namespace A055810

/-- `A055809(n+4)+A055811(n+6)-A055822(n+5)` -/
def P6926856874291708232.Spec : Prop :=
  ∀ n, P6926856874291708232.a n = A055810 (n + 5)

/-- Found by the tactic `common_recurrence`. -/
theorem P6926856874291708232.correct : P6926856874291708232.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055810, Nat.add_sub_cancel, A055810.P6926856874291708232.a, A055810.P9942999272333412712.a, A055809, A055809.P17758799225180210004.a, A055811, A055811.P9677823407181483084.a, A055822, A055822.P8974821764710356388.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 12 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 26, -65, 60, -25, 4] [1, -5, 10, -10, 5, -1] [1, -6, 15, -20, 15, -6, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 5 - 4 = m + 1 by omega, show m + 6 - 4 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega, show m + 9 - 4 = m + 5 by omega, show m + 10 - 4 = m + 6 by omega, show m + 11 - 4 = m + 7 by omega, show m + 12 - 4 = m + 8 by omega, show m + 13 - 4 = m + 9 by omega, show m + 14 - 4 = m + 10 by omega, show m + 15 - 4 = m + 11 by omega, show m + 16 - 4 = m + 12 by omega, show m + 7 - 6 = m + 1 by omega, show m + 8 - 6 = m + 2 by omega, show m + 9 - 6 = m + 3 by omega, show m + 10 - 6 = m + 4 by omega, show m + 11 - 6 = m + 5 by omega, show m + 12 - 6 = m + 6 by omega, show m + 13 - 6 = m + 7 by omega, show m + 14 - 6 = m + 8 by omega, show m + 15 - 6 = m + 9 by omega, show m + 16 - 6 = m + 10 by omega, show m + 17 - 6 = m + 11 by omega, show m + 18 - 6 = m + 12 by omega, show m + 6 - 5 = m + 1 by omega, show m + 7 - 5 = m + 2 by omega, show m + 8 - 5 = m + 3 by omega, show m + 9 - 5 = m + 4 by omega, show m + 10 - 5 = m + 5 by omega, show m + 11 - 5 = m + 6 by omega, show m + 12 - 5 = m + 7 by omega, show m + 13 - 5 = m + 8 by omega, show m + 14 - 5 = m + 9 by omega, show m + 15 - 5 = m + 10 by omega, show m + 16 - 5 = m + 11 by omega, show m + 17 - 5 = m + 12 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 41, -123, 149, -93, 30, -4] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 57, -171, 205, -125, 39, -5] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 11, -22, 14, -3] [1, -4, 6, -4, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055810

/-! ## A055810.P5927380222107024299

`A210038(∑[n+3]+n+3)`
-/

namespace A055810.P5927380222107024299
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210038 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A055810.P5927380222107024299

namespace A055810

/-- `A210038(∑[n+3]+n+3)` -/
def P5927380222107024299.Spec : Prop :=
  ∀ n, P5927380222107024299.a n = A055810 (n + 5)

end A055810

/-! ## A055810.P5546714498106183684

`record[A055807(A055999(n))]`
-/

namespace A055810.P5546714498106183684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A055999 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055810.P5546714498106183684

namespace A055810

/-- `record[A055807(A055999(n))]` -/
def P5546714498106183684.Spec : Prop :=
  ∀ n, P5546714498106183684.a n = A055810 (n + 5)

end A055810

/-! ## A055810.P8229366975168565131

`A055807(A055999(n+3))`
-/

namespace A055810.P8229366975168565131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A055999 (n + 3)).toNat

end

end A055810.P8229366975168565131

namespace A055810

/-- `A055807(A055999(n+3))` -/
def P8229366975168565131.Spec : Prop :=
  ∀ n, P8229366975168565131.a n = A055810 (n + 5)

end A055810

/-! ## A055810.P7083547678650229248

`record[A055807(A155212(n)+2)]`
-/

namespace A055810.P7083547678650229248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A155212 n + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055810.P7083547678650229248

namespace A055810

/-- `record[A055807(A155212(n)+2)]` -/
def P7083547678650229248.Spec : Prop :=
  ∀ n, P7083547678650229248.a n = A055810 (n + 5)

end A055810

/-! ## A055810.P2676516994488747540

`record[A055807(A027379(n)+n)]`
-/

namespace A055810.P2676516994488747540
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A027379 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055810.P2676516994488747540

namespace A055810

/-- `record[A055807(A027379(n)+n)]` -/
def P2676516994488747540.Spec : Prop :=
  ∀ n, P2676516994488747540.a n = A055810 (n + 5)

end A055810

/-!
# A055811: a(n) = T(n,n-6), array T as in A055807.

The programs for A055811, the canonical program `A055811.P9677823407181483084` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055811 has offset 6).

The definition of A055811 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055811.P9677823407181483084

`ogf((1+57x-171x^2+205x^3-125x^4+39x^5-5x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055811

/-- `ogf((1+57x-171x^2+205x^3-125x^4+39x^5-5x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P9677823407181483084.Spec : Prop :=
  ∀ n, P9677823407181483084.a n = A055811 (n + 6)

theorem P9677823407181483084.correct : P9677823407181483084.Spec := by
  intro n
  simp only [A055811, Nat.add_sub_cancel]

end A055811

/-! ## A055811.P6128080056446916889

`A055810(n+5)+A055822(n+5)-A055809(n+4)`
-/

namespace A055811.P6128080056446916889
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055810 (n + 5) + (A055822 (n + 5) - A055809 (n + 4))

end

end A055811.P6128080056446916889

namespace A055811

/-- `A055810(n+5)+A055822(n+5)-A055809(n+4)` -/
def P6128080056446916889.Spec : Prop :=
  ∀ n, P6128080056446916889.a n = A055811 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P6128080056446916889.correct : P6128080056446916889.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055811, Nat.add_sub_cancel, A055811.P6128080056446916889.a, A055811.P9677823407181483084.a, A055809, A055809.P17758799225180210004.a, A055810, A055810.P9942999272333412712.a, A055822, A055822.P8974821764710356388.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 57, -171, 205, -125, 39, -5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 5 - 4 = m + 1 by omega, show m + 6 - 4 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega, show m + 9 - 4 = m + 5 by omega, show m + 10 - 4 = m + 6 by omega, show m + 11 - 4 = m + 7 by omega, show m + 6 - 5 = m + 1 by omega, show m + 7 - 5 = m + 2 by omega, show m + 8 - 5 = m + 3 by omega, show m + 9 - 5 = m + 4 by omega, show m + 10 - 5 = m + 5 by omega, show m + 11 - 5 = m + 6 by omega, show m + 12 - 5 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 41, -123, 149, -93, 30, -4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 26, -65, 60, -25, 4] [1, -5, 10, -10, 5, -1] [1, -1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 11, -22, 14, -3] [1, -4, 6, -4, 1] [1, -2, 1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055811

/-! ## A055811.P12582545833360443105

`record[A055807(A155212(n)+1)]`
-/

namespace A055811.P12582545833360443105
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A155212 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055811.P12582545833360443105

namespace A055811

/-- `record[A055807(A155212(n)+1)]` -/
def P12582545833360443105.Spec : Prop :=
  ∀ n, P12582545833360443105.a n = A055811 (n + 6)

end A055811

/-! ## A055811.P7693848586329185042

`A055807(A000217(n+7)-7)`
-/

namespace A055811.P7693848586329185042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A000217 (n + 7) - 7).toNat

end

end A055811.P7693848586329185042

namespace A055811

/-- `A055807(A000217(n+7)-7)` -/
def P7693848586329185042.Spec : Prop :=
  ∀ n, P7693848586329185042.a n = A055811 (n + 6)

end A055811

/-! ## A055811.P8018612072452973884

`record[A055807(A055999(n+1)-1)]`
-/

namespace A055811.P8018612072452973884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A055999 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055811.P8018612072452973884

namespace A055811

/-- `record[A055807(A055999(n+1)-1)]` -/
def P8018612072452973884.Spec : Prop :=
  ∀ n, P8018612072452973884.a n = A055811 (n + 6)

end A055811

/-! ## A055811.P3246984674742329683

`record[A055807(A027379(n+2)-4)]`
-/

namespace A055811.P3246984674742329683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A027379 (n + 2) - 4).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055811.P3246984674742329683

namespace A055811

/-- `record[A055807(A027379(n+2)-4)]` -/
def P3246984674742329683.Spec : Prop :=
  ∀ n, P3246984674742329683.a n = A055811 (n + 6)

end A055811

/-!
# A055812: a(n) and floor(a(n)/5) are both squares; i.e., squares which remain squares when written in base 5 and last digit is removed.

The programs for A055812, there is no canonical definition to state claims against.
-/

/-! ## A055812.P14464048784301103459

`ogf((x+4x^2+9x^3+49x^4-242x^5-968x^6-698x^7-698x^8+81x^9+324x^10+49x^11+9x^12)/(1-323x^4+323x^8-x^12))`
-/

namespace A055812.P14464048784301103459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 9, 49, -242, -968, -698, -698, 81, 324, 49, 9] [1, 0, 0, 0, -323, 0, 0, 0, 323, 0, 0, 0, -1] n

end

end A055812.P14464048784301103459

/-! ## A055812.P14936423142055031370

`A204520(1+n)²`
-/

namespace A055812.P14936423142055031370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204520 (1 + n) ^ 2

end

end A055812.P14936423142055031370

/-! ## A055812.P1918868580433454820

`A204520(n+1)^2`
-/

namespace A055812.P1918868580433454820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204520 (n + 1) ^ 2

end

end A055812.P1918868580433454820

/-! ## A055812.P4388854511212971063

`record[A204520(A133310(n))²]`
-/

namespace A055812.P4388854511212971063
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204520 (A133310 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055812.P4388854511212971063

/-! ## A055812.P17342571137254558513

`record[A204520(A193739(n))²]`
-/

namespace A055812.P17342571137254558513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204520 (A193739 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055812.P17342571137254558513

/-!
# A055813: Primes arising in A064205.

The programs for A055813, there is no canonical definition to state claims against.
-/

/-! ## A055813.P16540383049995252748

`A007503(A064205(n+1))`
-/

namespace A055813.P16540383049995252748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007503 (A064205 (n + 1)).toNat

end

end A055813.P16540383049995252748

/-! ## A055813.P17996208018818216958

`p?[∑{d}[ceil((n+1)²/2), #+1]]`
-/

namespace A055813.P17996208018818216958
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1) ^ 2 : ℚ) / 2⌉

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, (d + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A055813.P17996208018818216958

/-! ## A055813.P8523403881267231157

`∑{d}[A064205(n+1), #+1]`
-/

namespace A055813.P8523403881267231157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064205 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d + 1)

end

end A055813.P8523403881267231157

/-! ## A055813.P6095327677900079197

`∑{d}[floor(A272060(n+1)/2), #+1]`
-/

namespace A055813.P6095327677900079197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A272060 (n + 1) : ℚ) / 2⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, (d + 1)

end

end A055813.P6095327677900079197

/-! ## A055813.P6320531862856774110

`p?[A086293(n+1)+A086292(n+1)]`
-/

namespace A055813.P6320531862856774110
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086293 (n + 1) + A086292 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A055813.P6320531862856774110

/-!
# A055814: Expansion of e.g.f.: exp(x^3/3 + x^2/2).

The programs for A055814, the canonical program `A055814.P10379729175429040178` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055814 has offset 0).

The definition of A055814 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055814.P10379729175429040178

`(n-1)*a(n-2)+(n-1)*(n-2)*a(n-3)` with `a(0)=1, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055814

/-- `(n-1)*a(n-2)+(n-1)*(n-2)*a(n-3)` -/
def P10379729175429040178.Spec : Prop :=
  ∀ n, P10379729175429040178.a n = A055814 n

theorem P10379729175429040178.correct : P10379729175429040178.Spec := by
  intro n
  simp only [A055814]

end A055814

/-! ## A055814.P4095591249185226918

`A211880(n)+A123023(n)`
-/

namespace A055814.P4095591249185226918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211880 n + A123023 n

end

end A055814.P4095591249185226918

namespace A055814

/-- `A211880(n)+A123023(n)` -/
def P4095591249185226918.Spec : Prop :=
  ∀ n, P4095591249185226918.a n = A055814 n

end A055814

/-! ## A055814.P4003301040184848469

`A211880(n)+A144299(A092530(n))`
-/

namespace A055814.P4003301040184848469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211880 n + A144299 (A092530 n).toNat

end

end A055814.P4003301040184848469

namespace A055814

/-- `A211880(n)+A144299(A092530(n))` -/
def P4003301040184848469.Spec : Prop :=
  ∀ n, P4003301040184848469.a n = A055814 n

end A055814

/-! ## A055814.P14911443745504334983

`A211880(n)+A144331(A135276(n))`
-/

namespace A055814.P14911443745504334983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211880 n + A144331 (A135276 n).toNat

end

end A055814.P14911443745504334983

namespace A055814

/-- `A211880(n)+A144331(A135276(n))` -/
def P14911443745504334983.Spec : Prop :=
  ∀ n, P14911443745504334983.a n = A055814 n

end A055814

/-! ## A055814.P3440115404085724780

`A211880(n)+A144331(A024206(n+1))`
-/

namespace A055814.P3440115404085724780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211880 n + A144331 (A024206 (n + 1)).toNat

end

end A055814.P3440115404085724780

namespace A055814

/-- `A211880(n)+A144331(A024206(n+1))` -/
def P3440115404085724780.Spec : Prop :=
  ∀ n, P3440115404085724780.a n = A055814 n

end A055814

/-! ## A055814.P12769776237897152753

`A211880(n)+A059841(n)*A133221(n)`
-/

namespace A055814.P12769776237897152753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211880 n + A059841 n * A133221 n

end

end A055814.P12769776237897152753

namespace A055814

/-- `A211880(n)+A059841(n)*A133221(n)` -/
def P12769776237897152753.Spec : Prop :=
  ∀ n, P12769776237897152753.a n = A055814 n

end A055814

/-! ## A055814.P2132994920987490581

`∑{#}[n, (-1)^(n-#)*C(n, #)*A057693(#)]`
-/

namespace A055814.P2132994920987490581
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A057693 k : ℚ)

end

end A055814.P2132994920987490581

namespace A055814

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A057693(#)]` -/
def P2132994920987490581.Spec : Prop :=
  ∀ n, P2132994920987490581.a n = (A055814 n : ℚ)

end A055814

/-!
# A055816: a(n) = T(2*n+4,n), array T as in A055807.

The programs for A055816, there is no canonical definition to state claims against.
-/

/-! ## A055816.P14889574882458302148

`A210038(A132209(n+1))`
-/

namespace A055816.P14889574882458302148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210038 (A132209 (n + 1)).toNat

end

end A055816.P14889574882458302148

/-! ## A055816.P1100164712859469311

`A055807(∑[record[lcm(2, n)+10]])`
-/

namespace A055816.P1100164712859469311
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 2 n + 10

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055816.P1100164712859469311

/-! ## A055816.P11893728086394249370

`A050143(A001844(n+2)+2)`
-/

namespace A055816.P11893728086394249370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050143 (A001844 (n + 2) + 2).toNat

end

end A055816.P11893728086394249370

/-! ## A055816.P17808847038777974107

`record[A055807(A111284(A000124(n)))]`
-/

namespace A055816.P17808847038777974107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A111284 (A000124 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055816.P17808847038777974107

/-! ## A055816.P1720139024053379400

`record[A055807(A004396(A211441(n)))]`
-/

namespace A055816.P1720139024053379400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A004396 (A211441 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055816.P1720139024053379400

/-!
# A055817: a(n) = T(2n+5,n), array T as in A055807.

The programs for A055817, there is no canonical definition to state claims against.
-/

/-! ## A055817.P11300498318875930882

`A210038(2*(n+1)*(n+3))`
-/

namespace A055817.P11300498318875930882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210038 (2 * ((n + 1) * (n + 3)))

end

end A055817.P11300498318875930882

/-! ## A055817.P13371683668217431891

`A055807(A268581(n+1))`
-/

namespace A055817.P13371683668217431891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A268581 (n + 1)).toNat

end

end A055817.P13371683668217431891

/-! ## A055817.P8746139500394178303

`record[A055807(A004274(n²))]`
-/

namespace A055817.P8746139500394178303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A004274 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055817.P8746139500394178303

/-! ## A055817.P6587223008304389857

`record[A055807(A004273(A005563(n)))]`
-/

namespace A055817.P6587223008304389857
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 (A004273 (A005563 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055817.P6587223008304389857

/-!
# A055818: Triangle T read by rows: T(i,j) = R(i-j,j), where R(i,0) = R(0,i) = 1 for i >= 0, R(i,j) = Sum_{h=0..i-1} Sum_{m=0..j} R(h,m) for i >= 1, j >= 1.

The programs for A055818, there is no canonical definition to state claims against.
-/

/-! ## A055818.P15949653158314588330

`A062110(floor(1/(1+n))+n)+A055807(n)`
-/

namespace A055818.P15949653158314588330
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (⌊1 / (1 + n : ℚ)⌋ + (n : ℤ)).toNat + A055807 n

end

end A055818.P15949653158314588330

/-! ## A055818.P12493903775255440608

`A055807(n)+A062110(n)*A157928(n)`
-/

namespace A055818.P12493903775255440608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 n + A062110 n * A157928 n

end

end A055818.P12493903775255440608

/-! ## A055818.P1987806705422244785

`A062110(n)+A055807(n)%A000711(n)`
-/

namespace A055818.P1987806705422244785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 n + Int.tmod (A055807 n) (A000711 n)

end

end A055818.P1987806705422244785

/-! ## A055818.P17683720758043519311

`A055807(n)+A062110(n)%A058396(n)`
-/

namespace A055818.P17683720758043519311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055807 n + Int.tmod (A062110 n) (A058396 n)

end

end A055818.P17683720758043519311

/-! ## A055818.P4954531965481146607

`A087739(A060543(n))`
-/

namespace A055818.P4954531965481146607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087739 (A060543 n).toNat

end

end A055818.P4954531965481146607

/-!
# A055819: Row sums of array T in A055818; twice the odd-indexed Fibonacci numbers after initial term.

The programs for A055819, the canonical program `A055819.P12981652433304694164` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055819 has offset 0).

The definition of A055819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055819.P3915390118112094369

`ogf((1-x-x^2)/(1-3x+x^2))`
-/

namespace A055819.P3915390118112094369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -3, 1] n

end

end A055819.P3915390118112094369

namespace A055819

/-- `ogf((1-x-x^2)/(1-3x+x^2))` -/
def P3915390118112094369.Spec : Prop :=
  ∀ n, P3915390118112094369.a n = A055819 n

/-- Found by the tactic `generating_function`. -/
theorem P3915390118112094369.correct : P3915390118112094369.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055819, Nat.add_sub_cancel, A055819.P3915390118112094369.a, A055819.P12981652433304694164.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A055819

/-! ## A055819.P12981652433304694164

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=2, a(2)=4`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055819

/-- `3*a(n-1)-a(n-2)` -/
def P12981652433304694164.Spec : Prop :=
  ∀ n, P12981652433304694164.a n = A055819 n

theorem P12981652433304694164.correct : P12981652433304694164.Spec := by
  intro n
  simp only [A055819]

end A055819

/-! ## A055819.P1917973950438279020

`floor(ϕ²*a(n-1))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A055819.P1917973950438279020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  ⌊Real.goldenRatio ^ 2 * (a (n - 1) : ℝ)⌋

end

end A055819.P1917973950438279020

namespace A055819

/-- `floor(ϕ²*a(n-1))` -/
def P1917973950438279020.Spec : Prop :=
  ∀ n, P1917973950438279020.a n = A055819 n

end A055819

/-! ## A055819.P1641219085470698675

`round(ϕ²*a(n-1))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A055819.P1641219085470698675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (a (n - 1) : ℝ))

end

end A055819.P1641219085470698675

namespace A055819

/-- `round(ϕ²*a(n-1))` -/
def P1641219085470698675.Spec : Prop :=
  ∀ n, P1641219085470698675.a n = A055819 n

end A055819

/-! ## A055819.P4454975682142885658

`round(a(n-1)/(2-ϕ))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A055819.P4454975682142885658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 1) : ℝ) / (2 - Real.goldenRatio))

end

end A055819.P4454975682142885658

namespace A055819

/-- `round(a(n-1)/(2-ϕ))` -/
def P4454975682142885658.Spec : Prop :=
  ∀ n, P4454975682142885658.a n = A055819 n

end A055819

/-! ## A055819.P15081956265517638265

`∑[ceil(a(n-1)/(2-ϕ))]` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A055819.P15081956265517638265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n f1 =>
  ⌈(f1 (n - 1) : ℝ) / (2 - Real.goldenRatio)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055819.P15081956265517638265

namespace A055819

/-- `∑[ceil(a(n-1)/(2-ϕ))]` -/
def P15081956265517638265.Spec : Prop :=
  ∀ n, P15081956265517638265.a n = A055819 n

end A055819

/-! ## A055819.P5303405934395383279

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=0, a(2)=2`
-/

namespace A055819.P5303405934395383279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055819.P5303405934395383279

namespace A055819

/-- `record[a(n-2)-a(n-1)]` -/
def P5303405934395383279.Spec : Prop :=
  ∀ n, P5303405934395383279.a n = A055819 n

end A055819

/-! ## A055819.P1686724675488127317

`lcm(3, a(n-1))-a(n-2)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A055819.P1686724675488127317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - a (n - 2)

end

end A055819.P1686724675488127317

namespace A055819

/-- `lcm(3, a(n-1))-a(n-2)` -/
def P1686724675488127317.Spec : Prop :=
  ∀ n, P1686724675488127317.a n = A055819 n

end A055819

/-! ## A055819.P15529145774781578596

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A055819.P15529145774781578596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A055819.P15529145774781578596

namespace A055819

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P15529145774781578596.Spec : Prop :=
  ∀ n, P15529145774781578596.a n = A055819 n

/-- Found by the tactic `unfold_ring`. -/
theorem P15529145774781578596.correct : P15529145774781578596.Spec := by
  intro n
  simp only [A055819, Nat.add_sub_cancel, A055819.P15529145774781578596.a, A055819.P12981652433304694164.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055819

/-! ## A055819.P7365010879073972738

`a(n-1)-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A055819.P7365010879073972738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A055819.P7365010879073972738

namespace A055819

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1))` -/
def P7365010879073972738.Spec : Prop :=
  ∀ n, P7365010879073972738.a n = A055819 n

/-- Found by the tactic `unfold_ring`. -/
theorem P7365010879073972738.correct : P7365010879073972738.Spec := by
  intro n
  simp only [A055819, Nat.add_sub_cancel, A055819.P7365010879073972738.a, A055819.P12981652433304694164.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055819

/-! ## A055819.P2377845665918961608

`A006355(2*n)`
-/

namespace A055819.P2377845665918961608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 (2 * n)

end

end A055819.P2377845665918961608

namespace A055819

/-- `A006355(2*n)` -/
def P2377845665918961608.Spec : Prop :=
  ∀ n, P2377845665918961608.a n = A055819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2377845665918961608.correct : P2377845665918961608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055819] [A055819.P2377845665918961608.a, A055819.P12981652433304694164.a] [A006355, A006355.P1385237304681338080.a]

end A055819

/-! ## A055819.P17326000059082426951

`A173388(4*n)`
-/

namespace A055819.P17326000059082426951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173388 (4 * n)

end

end A055819.P17326000059082426951

namespace A055819

/-- `A173388(4*n)` -/
def P17326000059082426951.Spec : Prop :=
  ∀ n, P17326000059082426951.a n = A055819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17326000059082426951.correct : P17326000059082426951.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055819] [A055819.P17326000059082426951.a, A055819.P12981652433304694164.a] [A173388, A173388.P11415529211012087862.a]

end A055819

/-! ## A055819.P4316791411554717879

`A163733(Δ[n²])`
-/

namespace A055819.P4316791411554717879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163733 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A055819.P4316791411554717879

namespace A055819

/-- `A163733(Δ[n²])` -/
def P4316791411554717879.Spec : Prop :=
  ∀ n, P4316791411554717879.a n = A055819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4316791411554717879.correct : P4316791411554717879.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055819] [A055819.P4316791411554717879.f1, A055819.P4316791411554717879.a, A055819.P12981652433304694164.a] [A163733, A163733.P10566443872996321996.a]

end A055819

/-! ## A055819.P4456182560213881453

`(A236340(2*n)+1)/2`
-/

namespace A055819.P4456182560213881453
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A236340 (2 * n) + 1 : ℚ) / 2

end

end A055819.P4456182560213881453

namespace A055819

/-- `(A236340(2*n)+1)/2` -/
def P4456182560213881453.Spec : Prop :=
  ∀ n, P4456182560213881453.a n = (A055819 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4456182560213881453.correct : P4456182560213881453.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055819] [A055819.P4456182560213881453.a, A055819.P12981652433304694164.a] [A236340, A236340.P6068744357341425797.a]

end A055819

/-! ## A055819.P7664514712729429031

`A111282(n)+a(n-1)` with `a(0)=1`
-/

namespace A055819.P7664514712729429031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A111282 n + a (n - 1)

end

end A055819.P7664514712729429031

namespace A055819

/-- `A111282(n)+a(n-1)` -/
def P7664514712729429031.Spec : Prop :=
  ∀ n, P7664514712729429031.a n = A055819 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7664514712729429031.correct : P7664514712729429031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055819] [A055819.P7664514712729429031.a, A055819.P12981652433304694164.a] [A111282, A111282.P8020910357550751149.a]

end A055819

/-! ## A055819.P4760638238295218878

`record[(2*A000045(n))^(n%2)]`
-/

namespace A055819.P4760638238295218878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A000045 n) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055819.P4760638238295218878

namespace A055819

/-- `record[(2*A000045(n))^(n%2)]` -/
def P4760638238295218878.Spec : Prop :=
  ∀ n, P4760638238295218878.a n = A055819 n

end A055819

/-! ## A055819.P8356479055750237621

`ceil((ϕ^n)²-A000045(2*n))`
-/

namespace A055819.P8356479055750237621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.goldenRatio ^ n) ^ 2 - (A000045 (2 * n) : ℝ)⌉

end

end A055819.P8356479055750237621

namespace A055819

/-- `ceil((ϕ^n)²-A000045(2*n))` -/
def P8356479055750237621.Spec : Prop :=
  ∀ n, P8356479055750237621.a n = A055819 n

end A055819

/-! ## A055819.P14516352398924010308

`∑{#}[n, C(n, #)*A066983(#+1)]`
-/

namespace A055819.P14516352398924010308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A066983 (k + 1)

end

end A055819.P14516352398924010308

namespace A055819

/-- `∑{#}[n, C(n, #)*A066983(#+1)]` -/
def P14516352398924010308.Spec : Prop :=
  ∀ n, P14516352398924010308.a n = A055819 n

end A055819

/-! ## A055819.P712982147759279839

`ceil(2*A000045(2*n+1)/ϕ²)`
-/

namespace A055819.P712982147759279839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((A000045 (2 * n + 1) : ℝ) / Real.goldenRatio ^ 2)⌉

end

end A055819.P712982147759279839

namespace A055819

/-- `ceil(2*A000045(2*n+1)/ϕ²)` -/
def P712982147759279839.Spec : Prop :=
  ∀ n, P712982147759279839.a n = A055819 n

end A055819

/-! ## A055819.P4188095131435994444

`A055389(A004273(n))`
-/

namespace A055819.P4188095131435994444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055389 (A004273 n).toNat

end

end A055819.P4188095131435994444

namespace A055819

/-- `A055389(A004273(n))` -/
def P4188095131435994444.Spec : Prop :=
  ∀ n, P4188095131435994444.a n = A055819 n

end A055819

/-!
# A055820: a(n) = T(n,n-3), array T as in A055818.

The programs for A055820, the canonical program `A055820.P12047462987284576645` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055820 has offset 3).

The definition of A055820 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055820.P12047462987284576645

`ogf((1+7x-14x^2+9x^3-2x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055820

/-- `ogf((1+7x-14x^2+9x^3-2x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P12047462987284576645.Spec : Prop :=
  ∀ n, P12047462987284576645.a n = A055820 (n + 3)

theorem P12047462987284576645.correct : P12047462987284576645.Spec := by
  intro n
  simp only [A055820, Nat.add_sub_cancel]

end A055820

/-! ## A055820.P9519163429735214206

`a(n-1)+∑[n+3]+1` with `a(0)=1, a(1)=11`
-/

namespace A055820.P9519163429735214206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 11] fun n a =>
  a (n - 1) + (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A055820.P9519163429735214206

namespace A055820

/-- `a(n-1)+∑[n+3]+1` -/
def P9519163429735214206.Spec : Prop :=
  ∀ n, (P9519163429735214206.a n : ℤ) = A055820 (n + 3)

/-- Found by the tactic `generating_function`. -/
theorem P9519163429735214206.correct : P9519163429735214206.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055820, Nat.add_sub_cancel, A055820.P9519163429735214206.f1, A055820.P9519163429735214206.a, A055820.P12047462987284576645.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        try simp only [Finset.sum_range_succ]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055820

/-! ## A055820.P17773709423616929156

`∑[∑[n+3]]-C(2, 2*n+1)+n`
-/

namespace A055820.P17773709423616929156
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose 2 (2 * n + 1) : ℤ) + (n : ℤ)

end

end A055820.P17773709423616929156

namespace A055820

/-- `∑[∑[n+3]]-C(2, 2*n+1)+n` -/
def P17773709423616929156.Spec : Prop :=
  ∀ n, P17773709423616929156.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P2661793221778193548

`∑[∑[n+3]]^((n*(2*n+1))%(n+1))+n`
-/

namespace A055820.P2661793221778193548
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ (n * (2 * n + 1) % (n + 1)) + n

end

end A055820.P2661793221778193548

namespace A055820

/-- `∑[∑[n+3]]^((n*(2*n+1))%(n+1))+n` -/
def P2661793221778193548.Spec : Prop :=
  ∀ n, (P2661793221778193548.a n : ℤ) = A055820 (n + 3)

end A055820

/-! ## A055820.P2549445149809126863

`(∑[∑[n+3]]+n)%A090453(n)`
-/

namespace A055820.P2549445149809126863
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ j ∈ Finset.range (n + 1), f1 j + n : ℕ) : ℤ) (A090453 n)

end

end A055820.P2549445149809126863

namespace A055820

/-- `(∑[∑[n+3]]+n)%A090453(n)` -/
def P2549445149809126863.Spec : Prop :=
  ∀ n, P2549445149809126863.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P6601586281042536763

`A323221(n)+2-A000038(n)`
-/

namespace A055820.P6601586281042536763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323221 n + (2 - A000038 n)

end

end A055820.P6601586281042536763

namespace A055820

/-- `A323221(n)+2-A000038(n)` -/
def P6601586281042536763.Spec : Prop :=
  ∀ n, P6601586281042536763.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P2110935857410815238

`A323221(n)+2*A057427(n)`
-/

namespace A055820.P2110935857410815238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323221 n + 2 * A057427 n

end

end A055820.P2110935857410815238

namespace A055820

/-- `A323221(n)+2*A057427(n)` -/
def P2110935857410815238.Spec : Prop :=
  ∀ n, P2110935857410815238.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P2154586967385907508

`A275874(n+4)+A122553(n)`
-/

namespace A055820.P2154586967385907508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275874 (n + 4) + A122553 n

end

end A055820.P2154586967385907508

namespace A055820

/-- `A275874(n+4)+A122553(n)` -/
def P2154586967385907508.Spec : Prop :=
  ∀ n, P2154586967385907508.a n = A055820 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P2154586967385907508.correct : P2154586967385907508.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055820, Nat.add_sub_cancel, A055820.P2154586967385907508.a, A055820.P12047462987284576645.a, A122553, A122553.P3927573479016407879.a, A275874, A275874.P17292639708143574947.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 7, -14, 9, -2] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 5 - 4 = m + 1 by omega, show m + 6 - 4 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega, show m + 9 - 4 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 2] [1, -1] [1, -3, 3, -1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055820

/-! ## A055820.P4568492938303801161

`A323221(n)-2*A057428(n)`
-/

namespace A055820.P4568492938303801161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323221 n - 2 * A057428 n

end

end A055820.P4568492938303801161

namespace A055820

/-- `A323221(n)-2*A057428(n)` -/
def P4568492938303801161.Spec : Prop :=
  ∀ n, P4568492938303801161.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P14108924594895508653

`A114637(n+1)+A006416(n+2)`
-/

namespace A055820.P14108924594895508653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114637 (n + 1) + A006416 (n + 2)

end

end A055820.P14108924594895508653

namespace A055820

/-- `A114637(n+1)+A006416(n+2)` -/
def P14108924594895508653.Spec : Prop :=
  ∀ n, P14108924594895508653.a n = A055820 (n + 3)

/-- Found by the tactic `common_recurrence`. -/
theorem P14108924594895508653.correct : P14108924594895508653.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055820, Nat.add_sub_cancel, A055820.P14108924594895508653.a, A055820.P12047462987284576645.a, A006416, A006416.P3279485994420315076.a, A114637, A114637.P14184851687716568581.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 7, -14, 9, -2] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 2 = m + 1 by omega, show m + 4 - 2 = m + 2 by omega, show m + 5 - 2 = m + 3 by omega, show m + 6 - 2 = m + 4 by omega, show m + 7 - 2 = m + 5 by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [0, 3, -2] [1, -2, 1] [1, -2, 1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055820

/-! ## A055820.P11491151422088767539

`A008778(n+1)-(A000038(n)+2)`
-/

namespace A055820.P11491151422088767539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008778 (n + 1) - (A000038 n + 2)

end

end A055820.P11491151422088767539

namespace A055820

/-- `A008778(n+1)-(A000038(n)+2)` -/
def P11491151422088767539.Spec : Prop :=
  ∀ n, P11491151422088767539.a n = A055820 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11491151422088767539.correct : P11491151422088767539.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055820] [A055820.P11491151422088767539.a, A055820.P12047462987284576645.a] [A000038, A000038.P13734959004655594922.a, A008778, A008778.P5727098079324999072.a, A000007, A000007.P6599383543502402472.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A055820

/-! ## A055820.P5464776738043303367

`A008778(n+1)-2*A054977(n)`
-/

namespace A055820.P5464776738043303367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008778 (n + 1) - 2 * A054977 n

end

end A055820.P5464776738043303367

namespace A055820

/-- `A008778(n+1)-2*A054977(n)` -/
def P5464776738043303367.Spec : Prop :=
  ∀ n, P5464776738043303367.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P14126206064367532470

`abs(2-A008778((n+1)%A008574(n)))`
-/

namespace A055820.P14126206064367532470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A008778 (Int.tmod (n + 1 : ℤ) (A008574 n)).toNat|

end

end A055820.P14126206064367532470

namespace A055820

/-- `abs(2-A008778((n+1)%A008574(n)))` -/
def P14126206064367532470.Spec : Prop :=
  ∀ n, P14126206064367532470.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P17791350955302986942

`(A008778(n+1)-2)^A066882(A001316(n))`
-/

namespace A055820.P17791350955302986942
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008778 (n + 1) - 2 : ℚ) ^ (A066882 (A001316 n).toNat : ℤ)

end

end A055820.P17791350955302986942

namespace A055820

/-- `(A008778(n+1)-2)^A066882(A001316(n))` -/
def P17791350955302986942.Spec : Prop :=
  ∀ n, P17791350955302986942.a n = (A055820 (n + 3) : ℚ)

end A055820

/-! ## A055820.P11729415798668668744

`A323221(n)+A000038(A000038(n)*A323221(n))`
-/

namespace A055820.P11729415798668668744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323221 n + A000038 (A000038 n * A323221 n).toNat

end

end A055820.P11729415798668668744

namespace A055820

/-- `A323221(n)+A000038(A000038(n)*A323221(n))` -/
def P11729415798668668744.Spec : Prop :=
  ∀ n, P11729415798668668744.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P254819754218121031

`A323221(n)+A000038(A000038(n)/A323221(n))`
-/

namespace A055820.P254819754218121031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323221 n + A000038 (SequenceMachineLib.roundAway ((A000038 n : ℚ) / (A323221 n : ℚ))).toNat

end

end A055820.P254819754218121031

namespace A055820

/-- `A323221(n)+A000038(A000038(n)/A323221(n))` -/
def P254819754218121031.Spec : Prop :=
  ∀ n, P254819754218121031.a n = A055820 (n + 3)

end A055820

/-! ## A055820.P3934897225896289190

`A006503(n+1)-A000038(n)+n`
-/

namespace A055820.P3934897225896289190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 (n + 1) - A000038 n + (n : ℤ)

end

end A055820.P3934897225896289190

namespace A055820

/-- `A006503(n+1)-A000038(n)+n` -/
def P3934897225896289190.Spec : Prop :=
  ∀ n, P3934897225896289190.a n = A055820 (n + 3)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3934897225896289190.correct : P3934897225896289190.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055820] [A055820.P3934897225896289190.a, A055820.P12047462987284576645.a] [A000038, A000038.P13734959004655594922.a, A006503, A006503.P12448017910382800998.a, A000007, A000007.P6599383543502402472.a]

end A055820

/-! ## A055820.P13015182806979053179

`A171463(A171463(n+1))+A323221(n)-A171463(n+1)`
-/

namespace A055820.P13015182806979053179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171463 (A171463 (n + 1)).toNat + (A323221 n - A171463 (n + 1))

end

end A055820.P13015182806979053179

namespace A055820

/-- `A171463(A171463(n+1))+A323221(n)-A171463(n+1)` -/
def P13015182806979053179.Spec : Prop :=
  ∀ n, P13015182806979053179.a n = A055820 (n + 3)

end A055820

/-!
# A055821: a(n) = T(n,n-4), array T as in A055818.

The programs for A055821, the canonical program `A055821.P13778445394197928995` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055821 has offset 4).

The definition of A055821 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055821.P4072421948890187613

`ogf((1+18x-45x^2+42x^3-18x^4+3x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A055821.P4072421948890187613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 18, -45, 42, -18, 3] [1, -5, 10, -10, 5, -1] n

end

end A055821.P4072421948890187613

namespace A055821

/-- `ogf((1+18x-45x^2+42x^3-18x^4+3x^5)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4072421948890187613.Spec : Prop :=
  ∀ n, P4072421948890187613.a n = A055821 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P4072421948890187613.correct : P4072421948890187613.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055821, Nat.add_sub_cancel, A055821.P4072421948890187613.a, A055821.P13778445394197928995.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055821

/-! ## A055821.P13778445394197928995

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=23, a(2)=60, a(3)=122, a(4)=217, a(5)=354`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055821

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P13778445394197928995.Spec : Prop :=
  ∀ n, P13778445394197928995.a n = A055821 (n + 4)

theorem P13778445394197928995.correct : P13778445394197928995.Spec := by
  intro n
  simp only [A055821, Nat.add_sub_cancel]

end A055821

/-! ## A055821.P11679594123211189549

`∑[A111396(n)]+A008589(n)+A040000(n)²`
-/

namespace A055821.P11679594123211189549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (A008589 n + A040000 n ^ 2)

end

end A055821.P11679594123211189549

namespace A055821

/-- `∑[A111396(n)]+A008589(n)+A040000(n)²` -/
def P11679594123211189549.Spec : Prop :=
  ∀ n, P11679594123211189549.a n = A055821 (n + 4)

/-- Found by the tactic `window7_closers_references`. -/
theorem P11679594123211189549.correct : P11679594123211189549.Spec := by
  sequence_tactic Tactics.window7_closers_references [A055821] [A055821.P11679594123211189549.f1, A055821.P11679594123211189549.a, A055821.P13778445394197928995.a] [A008589, A008589.P8963889148823201939.a, A040000, A040000.P13981935369101830614.a, A111396, A111396.P7392532804184819900.a]

end A055821

/-! ## A055821.P3706065416081640458

`A055820(n+3)+∑[A055820(n+3)]%A055822(n+5)`
-/

namespace A055821.P3706065416081640458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055820 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055820 (n + 3) + Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (A055822 (n + 5))

end

end A055821.P3706065416081640458

namespace A055821

/-- `A055820(n+3)+∑[A055820(n+3)]%A055822(n+5)` -/
def P3706065416081640458.Spec : Prop :=
  ∀ n, P3706065416081640458.a n = A055821 (n + 4)

end A055821

/-! ## A055821.P209573249802450061

`A055818(∑[n+5]+5)`
-/

namespace A055821.P209573249802450061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (∑ j ∈ Finset.range (n + 1), f1 j + 5)

end

end A055821.P209573249802450061

namespace A055821

/-- `A055818(∑[n+5]+5)` -/
def P209573249802450061.Spec : Prop :=
  ∀ n, P209573249802450061.a n = A055821 (n + 4)

end A055821

/-! ## A055821.P16850702185430004352

`record[A055818(A052905(A028242(n)))]`
-/

namespace A055821.P16850702185430004352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A052905 (A028242 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055821.P16850702185430004352

namespace A055821

/-- `record[A055818(A052905(A028242(n)))]` -/
def P16850702185430004352.Spec : Prop :=
  ∀ n, P16850702185430004352.a n = A055821 (n + 4)

end A055821

/-! ## A055821.P15188732259338550379

`record[A055818(A052905(A103221(n)))]`
-/

namespace A055821.P15188732259338550379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A052905 (A103221 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055821.P15188732259338550379

namespace A055821

/-- `record[A055818(A052905(A103221(n)))]` -/
def P15188732259338550379.Spec : Prop :=
  ∀ n, P15188732259338550379.a n = A055821 (n + 4)

end A055821

/-! ## A055821.P8190952413582836624

`record[A055818(A052905(A133310(n)))]`
-/

namespace A055821.P8190952413582836624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A052905 (A133310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055821.P8190952413582836624

namespace A055821

/-- `record[A055818(A052905(A133310(n)))]` -/
def P8190952413582836624.Spec : Prop :=
  ∀ n, P8190952413582836624.a n = A055821 (n + 4)

end A055821

/-! ## A055821.P2141802413909525917

`record[A055818(A052905(A141256(n)))]`
-/

namespace A055821.P2141802413909525917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A052905 (A141256 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055821.P2141802413909525917

namespace A055821

/-- `record[A055818(A052905(A141256(n)))]` -/
def P2141802413909525917.Spec : Prop :=
  ∀ n, P2141802413909525917.a n = A055821 (n + 4)

end A055821

/-! ## A055821.P9270692128523503364

`record[A055818(A052905(A286552(n)))]`
-/

namespace A055821.P9270692128523503364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A052905 (A286552 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055821.P9270692128523503364

namespace A055821

/-- `record[A055818(A052905(A286552(n)))]` -/
def P9270692128523503364.Spec : Prop :=
  ∀ n, P9270692128523503364.a n = A055821 (n + 4)

end A055821

/-!
# A055822: a(n) = T(n, n-5), array T as in A055818.

The programs for A055822, the canonical program `A055822.P8974821764710356388` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055822 has offset 5).

The definition of A055822 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055822.P8974821764710356388

`ogf((1+41x-123x^2+149x^3-93x^4+30x^5-4x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055822

/-- `ogf((1+41x-123x^2+149x^3-93x^4+30x^5-4x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P8974821764710356388.Spec : Prop :=
  ∀ n, P8974821764710356388.a n = A055822 (n + 5)

theorem P8974821764710356388.correct : P8974821764710356388.Spec := by
  intro n
  simp only [A055822, Nat.add_sub_cancel]

end A055822

/-! ## A055822.P18265061227267720988

`A055809(n+4)+A055811(n+6)-A055810(n+5)`
-/

namespace A055822.P18265061227267720988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055809 (n + 4) + (A055811 (n + 6) - A055810 (n + 5))

end

end A055822.P18265061227267720988

namespace A055822

/-- `A055809(n+4)+A055811(n+6)-A055810(n+5)` -/
def P18265061227267720988.Spec : Prop :=
  ∀ n, P18265061227267720988.a n = A055822 (n + 5)

/-- Found by the tactic `common_recurrence`. -/
theorem P18265061227267720988.correct : P18265061227267720988.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055822, Nat.add_sub_cancel, A055822.P18265061227267720988.a, A055822.P8974821764710356388.a, A055809, A055809.P17758799225180210004.a, A055810, A055810.P9942999272333412712.a, A055811, A055811.P9677823407181483084.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 41, -123, 149, -93, 30, -4] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 5 - 4 = m + 1 by omega, show m + 6 - 4 = m + 2 by omega, show m + 7 - 4 = m + 3 by omega, show m + 8 - 4 = m + 4 by omega, show m + 9 - 4 = m + 5 by omega, show m + 10 - 4 = m + 6 by omega, show m + 11 - 4 = m + 7 by omega, show m + 6 - 5 = m + 1 by omega, show m + 7 - 5 = m + 2 by omega, show m + 8 - 5 = m + 3 by omega, show m + 9 - 5 = m + 4 by omega, show m + 10 - 5 = m + 5 by omega, show m + 11 - 5 = m + 6 by omega, show m + 12 - 5 = m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 8 - 6 = m + 2 by omega, show m + 9 - 6 = m + 3 by omega, show m + 10 - 6 = m + 4 by omega, show m + 11 - 6 = m + 5 by omega, show m + 12 - 6 = m + 6 by omega, show m + 13 - 6 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 57, -171, 205, -125, 39, -5] [1, -6, 15, -20, 15, -6, 1] [1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 26, -65, 60, -25, 4] [1, -5, 10, -10, 5, -1] [1, -1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, 11, -22, 14, -3] [1, -4, 6, -4, 1] [1, -2, 1] [1, -6, 15, -20, 15, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055822

/-! ## A055822.P17479007300756461280

`A055818(∑[n+6]+9)`
-/

namespace A055822.P17479007300756461280
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (∑ j ∈ Finset.range (n + 1), f1 j + 9)

end

end A055822.P17479007300756461280

namespace A055822

/-- `A055818(∑[n+6]+9)` -/
def P17479007300756461280.Spec : Prop :=
  ∀ n, P17479007300756461280.a n = A055822 (n + 5)

end A055822

/-! ## A055822.P12607460902323387586

`A055818(eq[5, A025581(n)])%A017429(n)`
-/

namespace A055822.P12607460902323387586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A055818 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)) (A017429 n)

end

end A055822.P12607460902323387586

namespace A055822

/-- `A055818(eq[5, A025581(n)])%A017429(n)` -/
def P12607460902323387586.Spec : Prop :=
  ∀ n, P12607460902323387586.a n = A055822 (n + 5)

end A055822

/-!
# A055823: a(n) = T(n,n-6), array T as in A055818.

The programs for A055823, the canonical program `A055823.P1363822894849248031` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055823 has offset 6).

The definition of A055823 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055823.P1363822894849248031

`ogf((1+88x-308x^2+456x^3-370x^4+174x^5-45x^6+5x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055823

/-- `ogf((1+88x-308x^2+456x^3-370x^4+174x^5-45x^6+5x^7)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P1363822894849248031.Spec : Prop :=
  ∀ n, P1363822894849248031.a n = A055823 (n + 6)

theorem P1363822894849248031.correct : P1363822894849248031.Spec := by
  intro n
  simp only [A055823, Nat.add_sub_cancel]

end A055823

/-! ## A055823.P8639068938423359877

`A055811(n+6)+∑[A055811(n+6)-A055810(n+5)]`
-/

namespace A055823.P8639068938423359877
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055811 (n + 6) - A055810 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055811 (n + 6) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055823.P8639068938423359877

namespace A055823

/-- `A055811(n+6)+∑[A055811(n+6)-A055810(n+5)]` -/
def P8639068938423359877.Spec : Prop :=
  ∀ n, P8639068938423359877.a n = A055823 (n + 6)

end A055823

/-! ## A055823.P8832394724054681248

`A055818(eq[7, A193739(n)])`
-/

namespace A055823.P8832394724054681248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055823.P8832394724054681248

namespace A055823

/-- `A055818(eq[7, A193739(n)])` -/
def P8832394724054681248.Spec : Prop :=
  ∀ n, P8832394724054681248.a n = A055823 (n + 6)

end A055823

/-!
# A055824: a(n) = T(2*n,n), array T as in A055818.

The programs for A055824, the canonical program `A055824.P786412163102531384` is in `Seq.B006.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055824 has offset 0).

The definition of A055824 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 133 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055824.P786412163102531384

`A050146(n)+A002002(n)`

The canonical program, it is in `Seq.B006.C000`.
-/

namespace A055824

/-- `A050146(n)+A002002(n)` -/
def P786412163102531384.Spec : Prop :=
  ∀ n, P786412163102531384.a n = A055824 n

theorem P786412163102531384.correct : P786412163102531384.Spec := by
  intro n
  simp only [A055824]

end A055824

/-! ## A055824.P5599263464189316425

`A050146(n)+A262607(n)-A006318(n)`
-/

namespace A055824.P5599263464189316425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050146 n + (A262607 n - A006318 n)

end

end A055824.P5599263464189316425

namespace A055824

/-- `A050146(n)+A262607(n)-A006318(n)` -/
def P5599263464189316425.Spec : Prop :=
  ∀ n, P5599263464189316425.a n = A055824 n

end A055824

/-! ## A055824.P17266446975237214341

`A050146(n+1)+A050146(n)-A001850(n)`
-/

namespace A055824.P17266446975237214341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050146 (n + 1) + (A050146 n - A001850 n)

end

end A055824.P17266446975237214341

namespace A055824

/-- `A050146(n+1)+A050146(n)-A001850(n)` -/
def P17266446975237214341.Spec : Prop :=
  ∀ n, P17266446975237214341.a n = A055824 n

end A055824

/-! ## A055824.P1965857833157516691

`A050146(n)+A050146(n+1)-A026003(2*n)`
-/

namespace A055824.P1965857833157516691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050146 n + (A050146 (n + 1) - A026003 (2 * n))

end

end A055824.P1965857833157516691

namespace A055824

/-- `A050146(n)+A050146(n+1)-A026003(2*n)` -/
def P1965857833157516691.Spec : Prop :=
  ∀ n, P1965857833157516691.a n = A055824 n

end A055824

/-! ## A055824.P3110652518677314062

`A055818(∑[4*n])`
-/

namespace A055824.P3110652518677314062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055824.P3110652518677314062

namespace A055824

/-- `A055818(∑[4*n])` -/
def P3110652518677314062.Spec : Prop :=
  ∀ n, P3110652518677314062.a n = A055824 n

end A055824

/-! ## A055824.P12335011759992964818

`record[A055818(n*A008619(n))]`
-/

namespace A055824.P12335011759992964818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 ((n : ℤ) * A008619 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055824.P12335011759992964818

namespace A055824

/-- `record[A055818(n*A008619(n))]` -/
def P12335011759992964818.Spec : Prop :=
  ∀ n, P12335011759992964818.a n = A055824 n

end A055824

/-! ## A055824.P3876953986193689327

`record[gcd(A037012(n), A055818(n))]`
-/

namespace A055824.P3876953986193689327
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 n) (A055818 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055824.P3876953986193689327

namespace A055824

/-- `record[gcd(A037012(n), A055818(n))]` -/
def P3876953986193689327.Spec : Prop :=
  ∀ n, (P3876953986193689327.a n : ℤ) = A055824 n

end A055824

/-! ## A055824.P16789004528223544032

`record[A055818(gcd(n, A061579(n)))]`
-/

namespace A055824.P16789004528223544032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (Int.gcd (n : ℤ) (A061579 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055824.P16789004528223544032

namespace A055824

/-- `record[A055818(gcd(n, A061579(n)))]` -/
def P16789004528223544032.Spec : Prop :=
  ∀ n, P16789004528223544032.a n = A055824 n

end A055824

/-! ## A055824.P10355444931696668084

`record[A055818(n*A110654(n+1))]`
-/

namespace A055824.P10355444931696668084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 ((n : ℤ) * A110654 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055824.P10355444931696668084

namespace A055824

/-- `record[A055818(n*A110654(n+1))]` -/
def P10355444931696668084.Spec : Prop :=
  ∀ n, P10355444931696668084.a n = A055824 n

end A055824

/-! ## A055824.P101912025264068103

`record[A055818(A028242(n²))]`
-/

namespace A055824.P101912025264068103
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A028242 (n ^ 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055824.P101912025264068103

namespace A055824

/-- `record[A055818(A028242(n²))]` -/
def P101912025264068103.Spec : Prop :=
  ∀ n, P101912025264068103.a n = A055824 n

end A055824

/-!
# A055825: a(n) = T(2n+1,n), array T as in A055818.

The programs for A055825, the canonical program `A055825.P5370810076605827676` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055825 has offset 0).

The definition of A055825 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055825.P5370810076605827676

`Δ[A002002(n)]+n*A155069(n)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A055825

/-- `Δ[A002002(n)]+n*A155069(n)` -/
def P5370810076605827676.Spec : Prop :=
  ∀ n, P5370810076605827676.a n = A055825 n

theorem P5370810076605827676.correct : P5370810076605827676.Spec := by
  intro n
  simp only [A055825]

end A055825

/-! ## A055825.P14236484848104378088

`Δ[A002002(n)]-n*A086456(n)`
-/

namespace A055825.P14236484848104378088
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n : ℤ) * A086456 n

end

end A055825.P14236484848104378088

namespace A055825

/-- `Δ[A002002(n)]-n*A086456(n)` -/
def P14236484848104378088.Spec : Prop :=
  ∀ n, P14236484848104378088.a n = A055825 n

end A055825

/-! ## A055825.P5202119255475556831

`A104550(n+1)+n*A155069(n)`
-/

namespace A055825.P5202119255475556831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104550 (n + 1) + (n : ℤ) * A155069 n

end

end A055825.P5202119255475556831

namespace A055825

/-- `A104550(n+1)+n*A155069(n)` -/
def P5202119255475556831.Spec : Prop :=
  ∀ n, P5202119255475556831.a n = A055825 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5202119255475556831.correct : P5202119255475556831.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055825] [A055825.P5202119255475556831.a, A055825.P5370810076605827676.f1, A055825.P5370810076605827676.a] []

end A055825

/-! ## A055825.P14647872241905209212

`Δ[A002003(n)]-(A086456(n)+A002003(n))`
-/

namespace A055825.P14647872241905209212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002003 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A086456 n + A002003 n)

end

end A055825.P14647872241905209212

namespace A055825

/-- `Δ[A002003(n)]-(A086456(n)+A002003(n))` -/
def P14647872241905209212.Spec : Prop :=
  ∀ n, P14647872241905209212.a n = A055825 n

end A055825

/-! ## A055825.P11582372993043785239

`A104550(n+1)+A050146(n)-A000007(n)`
-/

namespace A055825.P11582372993043785239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104550 (n + 1) + (A050146 n - A000007 n)

end

end A055825.P11582372993043785239

namespace A055825

/-- `A104550(n+1)+A050146(n)-A000007(n)` -/
def P11582372993043785239.Spec : Prop :=
  ∀ n, P11582372993043785239.a n = A055825 n

end A055825

/-! ## A055825.P2196618402912999833

`A050148(n+2)+A050146(n)-A050147(n+1)`
-/

namespace A055825.P2196618402912999833
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050148 (n + 2) + (A050146 n - A050147 (n + 1))

end

end A055825.P2196618402912999833

namespace A055825

/-- `A050148(n+2)+A050146(n)-A050147(n+1)` -/
def P2196618402912999833.Spec : Prop :=
  ∀ n, P2196618402912999833.a n = A055825 n

end A055825

/-! ## A055825.P14597360720505636224

`A055818(2*(n+1)²-1)`
-/

namespace A055825.P14597360720505636224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (2 * (n + 1) ^ 2 - 1)

end

end A055825.P14597360720505636224

namespace A055825

/-- `A055818(2*(n+1)²-1)` -/
def P14597360720505636224.Spec : Prop :=
  ∀ n, P14597360720505636224.a n = A055825 n

end A055825

/-! ## A055825.P3028523627216916361

`record[A055818(A079326(n+2))]`
-/

namespace A055825.P3028523627216916361
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A079326 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055825.P3028523627216916361

namespace A055825

/-- `record[A055818(A079326(n+2))]` -/
def P3028523627216916361.Spec : Prop :=
  ∀ n, P3028523627216916361.a n = A055825 n

end A055825

/-! ## A055825.P13316570606037994587

`record[A055818(gcd(1-n, A061579(n)))]`
-/

namespace A055825.P13316570606037994587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (Int.gcd (1 - (n : ℤ)) (A061579 n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055825.P13316570606037994587

namespace A055825

/-- `record[A055818(gcd(1-n, A061579(n)))]` -/
def P13316570606037994587.Spec : Prop :=
  ∀ n, P13316570606037994587.a n = A055825 n

end A055825

/-!
# A055826: a(n) = T(2n+2,n), array T as in A055818.

The programs for A055826, the canonical program `A055826.P15083806696418632290` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055826 has offset 0).

The definition of A055826 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 132 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055826.P15083806696418632290

`A050147(n+1)+A050149(n+3)-A050148(n+2)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A055826

/-- `A050147(n+1)+A050149(n+3)-A050148(n+2)` -/
def P15083806696418632290.Spec : Prop :=
  ∀ n, P15083806696418632290.a n = A055826 n

theorem P15083806696418632290.correct : P15083806696418632290.Spec := by
  intro n
  simp only [A055826]

end A055826

/-! ## A055826.P8750921658776546337

`A055818(A090288(n)+1)`
-/

namespace A055826.P8750921658776546337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A090288 n + 1).toNat

end

end A055826.P8750921658776546337

namespace A055826

/-- `A055818(A090288(n)+1)` -/
def P8750921658776546337.Spec : Prop :=
  ∀ n, P8750921658776546337.a n = A055826 n

end A055826

/-! ## A055826.P11357849324195586332

`record[gcd(A037012(n+1), A055818(n))]`
-/

namespace A055826.P11357849324195586332
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A037012 (n + 1)) (A055818 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055826.P11357849324195586332

namespace A055826

/-- `record[gcd(A037012(n+1), A055818(n))]` -/
def P11357849324195586332.Spec : Prop :=
  ∀ n, (P11357849324195586332.a n : ℤ) = A055826 n

end A055826

/-!
# A055827: a(n) = T(2n+3,n), array T as in A055818.

The programs for A055827, there is no canonical definition to state claims against.
-/

/-! ## A055827.P17903987743823082965

`A055818(∑[4*n+6])`
-/

namespace A055827.P17903987743823082965
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055827.P17903987743823082965

/-! ## A055827.P15140057306525019076

`record[A055818((n+1)*A052938(n))]`
-/

namespace A055827.P15140057306525019076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 ((n + 1 : ℤ) * A052938 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055827.P15140057306525019076

/-! ## A055827.P15969181021327565684

`record[A055818((n+3)*A123108(n))]`
-/

namespace A055827.P15969181021327565684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 ((n + 3 : ℤ) * A123108 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055827.P15969181021327565684

/-!
# A055828: a(n) = T(2n+4,n), array T as in A055818.

The programs for A055828, there is no canonical definition to state claims against.
-/

/-! ## A055828.P8701949598107735804

`A055818(A090288(n+1))`
-/

namespace A055828.P8701949598107735804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A090288 (n + 1)).toNat

end

end A055828.P8701949598107735804

/-!
# A055829: a(n) = T(2n+5,n), array T as in A055818.

The programs for A055829, there is no canonical definition to state claims against.
-/

/-! ## A055829.P11716284480449166671

`A055818(A268581(n+1))`
-/

namespace A055829.P11716284480449166671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055818 (A268581 (n + 1)).toNat

end

end A055829.P11716284480449166671

/-!
# A055830: Triangle T read by rows: diagonal differences of triangle A037027.

The programs for A055830, the canonical program `A055830.P330965441625135501` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055830 has offset 0).

The definition of A055830 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055830.P330965441625135501

`T(n-1,k-1)+T(n-1,k)+T(n-2,k)` with `a(0)=1, a(1)=1, a(2)=0`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055830

/-- `T(n-1,k-1)+T(n-1,k)+T(n-2,k)` -/
def P330965441625135501.Spec : Prop :=
  ∀ n, (P330965441625135501.a n : ℤ) = A055830 n

theorem P330965441625135501.correct : P330965441625135501.Spec := by
  intro n
  simp only [A055830]

end A055830

/-! ## A055830.P10526938854402215726

`A037027(n)-A155161(A028310(n))`
-/

namespace A055830.P10526938854402215726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 n - A155161 (A028310 n).toNat

end

end A055830.P10526938854402215726

namespace A055830

/-- `A037027(n)-A155161(A028310(n))` -/
def P10526938854402215726.Spec : Prop :=
  ∀ n, P10526938854402215726.a n = A055830 n

end A055830

/-! ## A055830.P2224641524737782435

`A000007(n)+A037027(n)-A155161(n)`
-/

namespace A055830.P2224641524737782435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A037027 n - A155161 n)

end

end A055830.P2224641524737782435

namespace A055830

/-- `A000007(n)+A037027(n)-A155161(n)` -/
def P2224641524737782435.Spec : Prop :=
  ∀ n, P2224641524737782435.a n = A055830 n

end A055830

/-! ## A055830.P6878289856050887446

`A038137(A061579(n))-A155161(A028310(n))`
-/

namespace A055830.P6878289856050887446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038137 (A061579 n).toNat - A155161 (A028310 n).toNat

end

end A055830.P6878289856050887446

namespace A055830

/-- `A038137(A061579(n))-A155161(A028310(n))` -/
def P6878289856050887446.Spec : Prop :=
  ∀ n, P6878289856050887446.a n = A055830 n

end A055830

/-! ## A055830.P8789828845902323817

`A037027(n)-A155161(A066182(n+1))`
-/

namespace A055830.P8789828845902323817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 n - A155161 (A066182 (n + 1)).toNat

end

end A055830.P8789828845902323817

namespace A055830

/-- `A037027(n)-A155161(A066182(n+1))` -/
def P8789828845902323817.Spec : Prop :=
  ∀ n, P8789828845902323817.a n = A055830 n

end A055830

/-! ## A055830.P12763172009877447993

`A038137(A061579(n))-A155161(A066182(n+1))`
-/

namespace A055830.P12763172009877447993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038137 (A061579 n).toNat - A155161 (A066182 (n + 1)).toNat

end

end A055830.P12763172009877447993

namespace A055830

/-- `A038137(A061579(n))-A155161(A066182(n+1))` -/
def P12763172009877447993.Spec : Prop :=
  ∀ n, P12763172009877447993.a n = A055830 n

end A055830

/-! ## A055830.P5237849358232402936

`A155161(A014132(n+1))-A155161(A066182(n+1))`
-/

namespace A055830.P5237849358232402936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155161 (A014132 (n + 1)).toNat - A155161 (A066182 (n + 1)).toNat

end

end A055830.P5237849358232402936

namespace A055830

/-- `A155161(A014132(n+1))-A155161(A066182(n+1))` -/
def P5237849358232402936.Spec : Prop :=
  ∀ n, P5237849358232402936.a n = A055830 n

end A055830

/-! ## A055830.P10870786696775412164

`A037027(n)-A155161(n)%A000079(n)`
-/

namespace A055830.P10870786696775412164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037027 n - Int.tmod (A155161 n) (A000079 n)

end

end A055830.P10870786696775412164

namespace A055830

/-- `A037027(n)-A155161(n)%A000079(n)` -/
def P10870786696775412164.Spec : Prop :=
  ∀ n, P10870786696775412164.a n = A055830 n

end A055830

/-! ## A055830.P7194404496554265208

`A122075(n)-A193737(n)%A187829(n+1)`
-/

namespace A055830.P7194404496554265208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 n - Int.tmod (A193737 n) (A187829 (n + 1))

end

end A055830.P7194404496554265208

namespace A055830

/-- `A122075(n)-A193737(n)%A187829(n+1)` -/
def P7194404496554265208.Spec : Prop :=
  ∀ n, P7194404496554265208.a n = A055830 n

end A055830

/-!
# A055831: T(n,n-4), where T is the array in A055830.

The programs for A055831, the canonical program `A055831.P14520623811707840446` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055831 has offset 4).

The definition of A055831 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055831.P14520623811707840446

`ogf((5-5x+x^2)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055831

/-- `ogf((5-5x+x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P14520623811707840446.Spec : Prop :=
  ∀ n, P14520623811707840446.a n = A055831 (n + 4)

theorem P14520623811707840446.correct : P14520623811707840446.Spec := by
  intro n
  simp only [A055831, Nat.add_sub_cancel]

end A055831

/-! ## A055831.P6289015173941229877

`(n+1)*((n+4)²+6*(n+4)-10)/6`
-/

namespace A055831.P6289015173941229877
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * (((n + 4) ^ 2 + 6 * (n + 4) : ℤ) - 10) : ℚ) / 6

end

end A055831.P6289015173941229877

namespace A055831

/-- `(n+1)*((n+4)²+6*(n+4)-10)/6` -/
def P6289015173941229877.Spec : Prop :=
  ∀ n, P6289015173941229877.a n = (A055831 (n + 4) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P6289015173941229877.correct : P6289015173941229877.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055831, Nat.add_sub_cancel, A055831.P6289015173941229877.a, A055831.P14520623811707840446.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055831

/-! ## A055831.P2244714220607311572

`∑[C(5+n, 2)-5]`
-/

namespace A055831.P2244714220607311572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (5 + n) 2 : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P2244714220607311572

namespace A055831

/-- `∑[C(5+n, 2)-5]` -/
def P2244714220607311572.Spec : Prop :=
  ∀ n, P2244714220607311572.a n = A055831 (n + 4)

/-- Found by the tactic `generating_function`. -/
theorem P2244714220607311572.correct : P2244714220607311572.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055831, Nat.add_sub_cancel, A055831.P2244714220607311572.f1, A055831.P2244714220607311572.a, A055831.P14520623811707840446.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A055831

/-! ## A055831.P4559937555927373864

`∑[abs(xor(∑[n+4], -1))]`
-/

namespace A055831.P4559937555927373864
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) (-1)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P4559937555927373864

namespace A055831

/-- `∑[abs(xor(∑[n+4], -1))]` -/
def P4559937555927373864.Spec : Prop :=
  ∀ n, P4559937555927373864.a n = A055831 (n + 4)

end A055831

/-! ## A055831.P18116786270129695567

`∑[-xor(∑[n+4], -1)]`
-/

namespace A055831.P18116786270129695567
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) (-1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P18116786270129695567

namespace A055831

/-- `∑[-xor(∑[n+4], -1)]` -/
def P18116786270129695567.Spec : Prop :=
  ∀ n, P18116786270129695567.a n = A055831 (n + 4)

end A055831

/-! ## A055831.P655912180434866766

`∑[1+∑[3-xor(n, -1)]]`
-/

namespace A055831.P655912180434866766
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - Int.xor (n : ℤ) (-1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P655912180434866766

namespace A055831

/-- `∑[1+∑[3-xor(n, -1)]]` -/
def P655912180434866766.Spec : Prop :=
  ∀ n, P655912180434866766.a n = A055831 (n + 4)

end A055831

/-! ## A055831.P804090645827072347

`and(∑[∑[n+5]-n], -1)`
-/

namespace A055831.P804090645827072347
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (∑ j ∈ Finset.range (n + 1), f1 j) (-1)

end

end A055831.P804090645827072347

namespace A055831

/-- `and(∑[∑[n+5]-n], -1)` -/
def P804090645827072347.Spec : Prop :=
  ∀ n, P804090645827072347.a n = A055831 (n + 4)

end A055831

/-! ## A055831.P3845498809392321774

`∑[∑[1+a(n-1)]]` with `a(0)=5, a(1)=5`
-/

namespace A055831.P3845498809392321774
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [5, 5] fun n f2 =>
  1 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P3845498809392321774

namespace A055831

/-- `∑[∑[1+a(n-1)]]` -/
def P3845498809392321774.Spec : Prop :=
  ∀ n, (P3845498809392321774.a n : ℤ) = A055831 (n + 4)

/-- Found by the tactic `offset_window_closers`. -/
theorem P3845498809392321774.correct : P3845498809392321774.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055831] [A055831.P3845498809392321774.f2, A055831.P3845498809392321774.f1, A055831.P3845498809392321774.a, A055831.P14520623811707840446.a] []

end A055831

/-! ## A055831.P13741498831507641526

`∑[5*(n+1)+C(n, 2)]`
-/

namespace A055831.P13741498831507641526
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (n + 1) + Nat.choose n 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P13741498831507641526

namespace A055831

/-- `∑[5*(n+1)+C(n, 2)]` -/
def P13741498831507641526.Spec : Prop :=
  ∀ n, (P13741498831507641526.a n : ℤ) = A055831 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P13741498831507641526.correct : P13741498831507641526.Spec := by
  sequence_tactic Tactics.keepers_merged [A055831] [A055831.P13741498831507641526.f1, A055831.P13741498831507641526.a, A055831.P14520623811707840446.a] []

end A055831

/-! ## A055831.P8186351918758611346

`∑[∑[ogf((5-5x+x^2)/(1-2x+x^2))]]`
-/

namespace A055831.P8186351918758611346
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -5, 1] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P8186351918758611346

namespace A055831

/-- `∑[∑[ogf((5-5x+x^2)/(1-2x+x^2))]]` -/
def P8186351918758611346.Spec : Prop :=
  ∀ n, P8186351918758611346.a n = A055831 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P8186351918758611346.correct : P8186351918758611346.Spec := by
  sequence_tactic Tactics.keepers_merged [A055831] [A055831.P8186351918758611346.f2, A055831.P8186351918758611346.f1, A055831.P8186351918758611346.a, A055831.P14520623811707840446.a] []

end A055831

/-! ## A055831.P5508553062145610435

`∑[1-∑[a(n-1)-1]]` with `a(0)=-4`
-/

namespace A055831.P5508553062145610435
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [-4] fun n f2 =>
  f2 (n - 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P5508553062145610435

namespace A055831

/-- `∑[1-∑[a(n-1)-1]]` -/
def P5508553062145610435.Spec : Prop :=
  ∀ n, P5508553062145610435.a n = A055831 (n + 4)

/-- Found by the tactic `keepers_merged`. -/
theorem P5508553062145610435.correct : P5508553062145610435.Spec := by
  sequence_tactic Tactics.keepers_merged [A055831] [A055831.P5508553062145610435.f2, A055831.P5508553062145610435.f1, A055831.P5508553062145610435.a, A055831.P14520623811707840446.a] []

end A055831

/-! ## A055831.P10115567137010654444

`record[C(n+2, 3)-5*(n-1)]`
-/

namespace A055831.P10115567137010654444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 2) 3 : ℤ) - 5 * ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055831.P10115567137010654444

namespace A055831

/-- `record[C(n+2, 3)-5*(n-1)]` -/
def P10115567137010654444.Spec : Prop :=
  ∀ n, P10115567137010654444.a n = A055831 (n + 4)

end A055831

/-! ## A055831.P3870046457815394061

`record[2*a(n-1)+n-a(n-2)]` with `a(0)=5, a(1)=1`
-/

namespace A055831.P3870046457815394061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [5, 1] fun n f1 =>
  2 * f1 (n - 1) + (n : ℤ) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055831.P3870046457815394061

namespace A055831

/-- `record[2*a(n-1)+n-a(n-2)]` -/
def P3870046457815394061.Spec : Prop :=
  ∀ n, P3870046457815394061.a n = A055831 (n + 4)

end A055831

/-! ## A055831.P13304090597057752106

`∑[A155212(n)+3]`
-/

namespace A055831.P13304090597057752106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P13304090597057752106

namespace A055831

/-- `∑[A155212(n)+3]` -/
def P13304090597057752106.Spec : Prop :=
  ∀ n, P13304090597057752106.a n = A055831 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P13304090597057752106.correct : P13304090597057752106.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055831, Nat.add_sub_cancel, A055831.P13304090597057752106.f1, A055831.P13304090597057752106.a, A055831.P14520623811707840446.a, A155212, A155212.P18289356943293586603.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [5, -5, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055831

/-! ## A055831.P8259518554484074605

`∑[A056000(n)+5]`
-/

namespace A055831.P8259518554484074605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056000 n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055831.P8259518554484074605

namespace A055831

/-- `∑[A056000(n)+5]` -/
def P8259518554484074605.Spec : Prop :=
  ∀ n, P8259518554484074605.a n = A055831 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8259518554484074605.correct : P8259518554484074605.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055831] [A055831.P8259518554484074605.f1, A055831.P8259518554484074605.a, A055831.P14520623811707840446.a] [A056000, A056000.P2824900671301424584.a]

end A055831

/-! ## A055831.P16131611440685796926

`A096941(n)-∑[n]`
-/

namespace A055831.P16131611440685796926
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096941 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A055831.P16131611440685796926

namespace A055831

/-- `A096941(n)-∑[n]` -/
def P16131611440685796926.Spec : Prop :=
  ∀ n, P16131611440685796926.a n = A055831 (n + 4)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16131611440685796926.correct : P16131611440685796926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055831] [A055831.P16131611440685796926.f1, A055831.P16131611440685796926.a, A055831.P14520623811707840446.a] [A096941, A096941.P2913443636160933883.a]

end A055831

/-! ## A055831.P4276397240886028329

`A264443(n)+5-n`
-/

namespace A055831.P4276397240886028329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n + (5 - (n : ℤ))

end

end A055831.P4276397240886028329

namespace A055831

/-- `A264443(n)+5-n` -/
def P4276397240886028329.Spec : Prop :=
  ∀ n, P4276397240886028329.a n = A055831 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P4276397240886028329.correct : P4276397240886028329.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055831, Nat.add_sub_cancel, A055831.P4276397240886028329.a, A055831.P14520623811707840446.a, A264443, A264443.P17305780701701451161.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [5, -5, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055831

/-! ## A055831.P8077382653704645640

`A005286(n)+(n+2)²`
-/

namespace A055831.P8077382653704645640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005286 n + ((n + 2) ^ 2 : ℤ)

end

end A055831.P8077382653704645640

namespace A055831

/-- `A005286(n)+(n+2)²` -/
def P8077382653704645640.Spec : Prop :=
  ∀ n, P8077382653704645640.a n = A055831 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P8077382653704645640.correct : P8077382653704645640.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055831, Nat.add_sub_cancel, A055831.P8077382653704645640.a, A055831.P14520623811707840446.a, A005286, A005286.P17547056377097703813.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [5, -5, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055831

/-! ## A055831.P18111671731552479075

`A096957(n)-(n+1)²`
-/

namespace A055831.P18111671731552479075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096957 n - ((n + 1) ^ 2 : ℤ)

end

end A055831.P18111671731552479075

namespace A055831

/-- `A096957(n)-(n+1)²` -/
def P18111671731552479075.Spec : Prop :=
  ∀ n, P18111671731552479075.a n = A055831 (n + 4)

/-- Found by the tactic `common_recurrence`. -/
theorem P18111671731552479075.correct : P18111671731552479075.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055831, Nat.add_sub_cancel, A055831.P18111671731552479075.a, A055831.P14520623811707840446.a, A096957, A096957.P6581323205033692975.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [5, -5, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055831

/-! ## A055831.P6051439469757136566

`Δ[A387204(n)]-(n+1)`
-/

namespace A055831.P6051439469757136566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387204 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n + 1 : ℤ)

end

end A055831.P6051439469757136566

namespace A055831

/-- `Δ[A387204(n)]-(n+1)` -/
def P6051439469757136566.Spec : Prop :=
  ∀ n, P6051439469757136566.a n = A055831 (n + 4)

end A055831

/-!
# A055832: T(n,n-5), where T is the array in A055830.

The programs for A055832, the canonical program `A055832.P6129426049561191465` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055832 has offset 5).

The definition of A055832 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055832.P6129426049561191465

`ogf((8-10x+3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055832

/-- `ogf((8-10x+3x^2)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P6129426049561191465.Spec : Prop :=
  ∀ n, P6129426049561191465.a n = A055832 (n + 5)

theorem P6129426049561191465.correct : P6129426049561191465.Spec := by
  intro n
  simp only [A055832, Nat.add_sub_cancel]

end A055832

/-! ## A055832.P16156197065834879017

`(n+2)*(n+1)*((n+5)²+13*(n+5)+6)/24`
-/

namespace A055832.P16156197065834879017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 2) * (n + 1) * ((n + 5) ^ 2 + 13 * (n + 5) + 6) : ℚ) / 24

end

end A055832.P16156197065834879017

namespace A055832

/-- `(n+2)*(n+1)*((n+5)²+13*(n+5)+6)/24` -/
def P16156197065834879017.Spec : Prop :=
  ∀ n, P16156197065834879017.a n = (A055832 (n + 5) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P16156197065834879017.correct : P16156197065834879017.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055832, Nat.add_sub_cancel, A055832.P16156197065834879017.a, A055832.P6129426049561191465.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055832

/-! ## A055832.P7885974453360693841

`∑[∑[C(n+6, 2)-7]]`
-/

namespace A055832.P7885974453360693841
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 6) 2 : ℤ) - 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P7885974453360693841

namespace A055832

/-- `∑[∑[C(n+6, 2)-7]]` -/
def P7885974453360693841.Spec : Prop :=
  ∀ n, P7885974453360693841.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P3490926853689667359

`∑[∑[∑[1+a(n-1)]]]` with `a(0)=8, a(1)=6`
-/

namespace A055832.P3490926853689667359
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [8, 6] fun n f3 =>
  1 + f3 (n - 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P3490926853689667359

namespace A055832

/-- `∑[∑[∑[1+a(n-1)]]]` -/
def P3490926853689667359.Spec : Prop :=
  ∀ n, (P3490926853689667359.a n : ℤ) = A055832 (n + 5)

end A055832

/-! ## A055832.P14871377211081806512

`∑[(n+12)*C(n+2, 2)/3]+(n+12)*C(n+2, 2)/3`
-/

namespace A055832.P14871377211081806512
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 12) * Nat.choose (n + 2) 2 : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n + 12) * Nat.choose (n + 2) 2 : ℚ) / 3

end

end A055832.P14871377211081806512

namespace A055832

/-- `∑[(n+12)*C(n+2, 2)/3]+(n+12)*C(n+2, 2)/3` -/
def P14871377211081806512.Spec : Prop :=
  ∀ n, P14871377211081806512.a n = (A055832 (n + 5) : ℚ)

end A055832

/-! ## A055832.P1586704494536357604

`∑[∑[A056115(n)+8]]`
-/

namespace A055832.P1586704494536357604
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056115 n + 8

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P1586704494536357604

namespace A055832

/-- `∑[∑[A056115(n)+8]]` -/
def P1586704494536357604.Spec : Prop :=
  ∀ n, P1586704494536357604.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P1435929142048808779

`∑[A023551(n+1)-(n+1)]`
-/

namespace A055832.P1435929142048808779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023551 (n + 1) - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P1435929142048808779

namespace A055832

/-- `∑[A023551(n+1)-(n+1)]` -/
def P1435929142048808779.Spec : Prop :=
  ∀ n, P1435929142048808779.a n = A055832 (n + 5)

/-- Found by the tactic `common_recurrence`. -/
theorem P1435929142048808779.correct : P1435929142048808779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055832, Nat.add_sub_cancel, A055832.P1435929142048808779.f1, A055832.P1435929142048808779.a, A055832.P6129426049561191465.a, A023551, A023551.P3194234628190305665.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [8, -10, 3] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [9, -12, 4] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055832

/-! ## A055832.P12121242404214804581

`A101854(n+1)+(n+1)*(n+2)`
-/

namespace A055832.P12121242404214804581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101854 (n + 1) + ((n + 1) * (n + 2) : ℤ)

end

end A055832.P12121242404214804581

namespace A055832

/-- `A101854(n+1)+(n+1)*(n+2)` -/
def P12121242404214804581.Spec : Prop :=
  ∀ n, P12121242404214804581.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P7505506518889744826

`A095667(n)+A060488(n+3)`
-/

namespace A055832.P7505506518889744826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095667 n + A060488 (n + 3)

end

end A055832.P7505506518889744826

namespace A055832

/-- `A095667(n)+A060488(n+3)` -/
def P7505506518889744826.Spec : Prop :=
  ∀ n, P7505506518889744826.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P1771678473234355401

`A167541(n+6)+A096958(n)`
-/

namespace A055832.P1771678473234355401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167541 (n + 6) + A096958 n

end

end A055832.P1771678473234355401

namespace A055832

/-- `A167541(n+6)+A096958(n)` -/
def P1771678473234355401.Spec : Prop :=
  ∀ n, P1771678473234355401.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P16580115580725050704

`∑[∑[A155212(n+1)+1]]`
-/

namespace A055832.P16580115580725050704
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 (n + 1) + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P16580115580725050704

namespace A055832

/-- `∑[∑[A155212(n+1)+1]]` -/
def P16580115580725050704.Spec : Prop :=
  ∀ n, P16580115580725050704.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P15981987392370798189

`Δ[A022816(n+1)]-(n+2)`
-/

namespace A055832.P15981987392370798189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022816 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (n + 2 : ℤ)

end

end A055832.P15981987392370798189

namespace A055832

/-- `Δ[A022816(n+1)]-(n+2)` -/
def P15981987392370798189.Spec : Prop :=
  ∀ n, P15981987392370798189.a n = A055832 (n + 5)

/-- Found by the tactic `common_recurrence`. -/
theorem P15981987392370798189.correct : P15981987392370798189.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055832, Nat.add_sub_cancel, A055832.P15981987392370798189.f1, A055832.P15981987392370798189.a, A055832.P6129426049561191465.a, A022816, A022816.P2935762536579594168.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [8, -10, 3] [1, -5, 10, -10, 5, -1] [1, -6, 15, -20, 15, -6, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega, show m + 12 - 1 = m + 11 by omega, show m + 13 - 1 = m + 12 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 5, -7, 2] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1, 5, -7, 2] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055832

/-! ## A055832.P3242589744204355406

`A006504(n+1)+A006503(n+1)`
-/

namespace A055832.P3242589744204355406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006504 (n + 1) + A006503 (n + 1)

end

end A055832.P3242589744204355406

namespace A055832

/-- `A006504(n+1)+A006503(n+1)` -/
def P3242589744204355406.Spec : Prop :=
  ∀ n, P3242589744204355406.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P14322843633842794709

`A267370(n+1)+A005582(n+1)`
-/

namespace A055832.P14322843633842794709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267370 (n + 1) + A005582 (n + 1)

end

end A055832.P14322843633842794709

namespace A055832

/-- `A267370(n+1)+A005582(n+1)` -/
def P14322843633842794709.Spec : Prop :=
  ∀ n, P14322843633842794709.a n = A055832 (n + 5)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14322843633842794709.correct : P14322843633842794709.Spec := by
  sequence_tactic Tactics.window7_closers_references [A055832] [A055832.P14322843633842794709.a, A055832.P6129426049561191465.a] [A005582, A005582.P2745663949563023269.a, A267370, A267370.P17383826425187002967.a, A002411, A002411.P3000284336972342338.a, A028895, A028895.P13551597639118349483.a]

end A055832

/-! ## A055832.P18175303846614573707

`A000292(n+1)+A006504(n+1)+A002378(n+1)`
-/

namespace A055832.P18175303846614573707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000292 (n + 1) + (A006504 (n + 1) + A002378 (n + 1))

end

end A055832.P18175303846614573707

namespace A055832

/-- `A000292(n+1)+A006504(n+1)+A002378(n+1)` -/
def P18175303846614573707.Spec : Prop :=
  ∀ n, P18175303846614573707.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P13735831644008176134

`∑[∑[A055999(n+2)-1]]`
-/

namespace A055832.P13735831644008176134
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055999 (n + 2) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P13735831644008176134

namespace A055832

/-- `∑[∑[A055999(n+2)-1]]` -/
def P13735831644008176134.Spec : Prop :=
  ∀ n, P13735831644008176134.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P14862042114081093116

`∑[∑[A052905(n+2)-2]]`
-/

namespace A055832.P14862042114081093116
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052905 (n + 2) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055832.P14862042114081093116

namespace A055832

/-- `∑[∑[A052905(n+2)-2]]` -/
def P14862042114081093116.Spec : Prop :=
  ∀ n, P14862042114081093116.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P2478636047197008633

`A387204(n+1)+A005581(n+2)`
-/

namespace A055832.P2478636047197008633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387204 (n + 1) + A005581 (n + 2)

end

end A055832.P2478636047197008633

namespace A055832

/-- `A387204(n+1)+A005581(n+2)` -/
def P2478636047197008633.Spec : Prop :=
  ∀ n, P2478636047197008633.a n = A055832 (n + 5)

end A055832

/-! ## A055832.P5634161666421144157

`A095667(n+1)-A055999(n+2)`
-/

namespace A055832.P5634161666421144157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095667 (n + 1) - A055999 (n + 2)

end

end A055832.P5634161666421144157

namespace A055832

/-- `A095667(n+1)-A055999(n+2)` -/
def P5634161666421144157.Spec : Prop :=
  ∀ n, P5634161666421144157.a n = A055832 (n + 5)

end A055832

/-!
# A055833: T(n,n-6), where T is the array in A055830.

The programs for A055833, the canonical program `A055833.P10119057632315006702` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055833 has offset 6).

The definition of A055833 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055833.P10119057632315006702

`ogf((13-20x+9x^2-x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055833

/-- `ogf((13-20x+9x^2-x^3)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P10119057632315006702.Spec : Prop :=
  ∀ n, P10119057632315006702.a n = A055833 (n + 6)

theorem P10119057632315006702.correct : P10119057632315006702.Spec := by
  intro n
  simp only [A055833, Nat.add_sub_cancel]

end A055833

/-! ## A055833.P9686072866505572318

`(n+1)*(n+2)*((n+6)^3+19*(n+6)²+6*(n+6)-156)/120`
-/

namespace A055833.P9686072866505572318
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (n + 2) : ℤ) * (((n + 6) ^ 3 + 19 * (n + 6) ^ 2 + 6 * (n + 6) : ℤ) - 156) : ℚ) / 120

end

end A055833.P9686072866505572318

namespace A055833

/-- `(n+1)*(n+2)*((n+6)^3+19*(n+6)²+6*(n+6)-156)/120` -/
def P9686072866505572318.Spec : Prop :=
  ∀ n, P9686072866505572318.a n = (A055833 (n + 6) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P9686072866505572318.correct : P9686072866505572318.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055833, Nat.add_sub_cancel, A055833.P9686072866505572318.a, A055833.P10119057632315006702.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A055833

/-! ## A055833.P12246477899520889012

`A139798(n+1)+A006504(n+1)`
-/

namespace A055833.P12246477899520889012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139798 (n + 1) + A006504 (n + 1)

end

end A055833.P12246477899520889012

namespace A055833

/-- `A139798(n+1)+A006504(n+1)` -/
def P12246477899520889012.Spec : Prop :=
  ∀ n, P12246477899520889012.a n = A055833 (n + 6)

end A055833

/-! ## A055833.P17584459522590494159

`Δ[A022817(n+1)]-1`
-/

namespace A055833.P17584459522590494159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022817 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A055833.P17584459522590494159

namespace A055833

/-- `Δ[A022817(n+1)]-1` -/
def P17584459522590494159.Spec : Prop :=
  ∀ n, P17584459522590494159.a n = A055833 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P17584459522590494159.correct : P17584459522590494159.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055833, Nat.add_sub_cancel, A055833.P17584459522590494159.f1, A055833.P17584459522590494159.a, A055833.P10119057632315006702.a, A022817, A022817.P2226787753547198950.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [13, -20, 9, -1] [1, -6, 15, -20, 15, -6, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega, show m + 12 - 1 = m + 11 by omega, show m + 13 - 1 = m + 12 by omega, show m + 14 - 1 = m + 13 by omega, show m + 15 - 1 = m + 14 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, 8, -10, -1, 4, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 8, -10, -1, 4, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055833

/-! ## A055833.P5796961444239949115

`∑[∑[A101853(n+2)-4]-(n+1)]`
-/

namespace A055833.P5796961444239949115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101853 (n + 2) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055833.P5796961444239949115

namespace A055833

/-- `∑[∑[A101853(n+2)-4]-(n+1)]` -/
def P5796961444239949115.Spec : Prop :=
  ∀ n, P5796961444239949115.a n = A055833 (n + 6)

end A055833

/-! ## A055833.P4446360307132231578

`∑[∑[A060488(n+4)+A055999(n)]]`
-/

namespace A055833.P4446360307132231578
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060488 (n + 4) + A055999 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055833.P4446360307132231578

namespace A055833

/-- `∑[∑[A060488(n+4)+A055999(n)]]` -/
def P4446360307132231578.Spec : Prop :=
  ∀ n, P4446360307132231578.a n = A055833 (n + 6)

end A055833

/-! ## A055833.P2730218155144885642

`A022817(n+2)-(A022817(n+1)+1)`
-/

namespace A055833.P2730218155144885642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022817 (n + 2) - (A022817 (n + 1) + 1)

end

end A055833.P2730218155144885642

namespace A055833

/-- `A022817(n+2)-(A022817(n+1)+1)` -/
def P2730218155144885642.Spec : Prop :=
  ∀ n, P2730218155144885642.a n = A055833 (n + 6)

/-- Found by the tactic `common_recurrence`. -/
theorem P2730218155144885642.correct : P2730218155144885642.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055833, Nat.add_sub_cancel, A055833.P2730218155144885642.a, A055833.P10119057632315006702.a, A022817, A022817.P2226787753547198950.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 13 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [13, -20, 9, -1] [1, -6, 15, -20, 15, -6, 1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega, show m + 11 - 1 = m + 10 by omega, show m + 12 - 1 = m + 11 by omega, show m + 13 - 1 = m + 12 by omega, show m + 14 - 1 = m + 13 by omega, show m + 15 - 1 = m + 14 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [1, 8, -10, -1, 4, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 13) [1, 8, -10, -1, 4, -1] [1, -7, 21, -35, 35, -21, 7, -1] [1, -6, 15, -20, 15, -6, 1] [1, -13, 78, -286, 715, -1287, 1716, -1716, 1287, -715, 286, -78, 13, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 13 - 1 = m + 12 by omega, show m + 13 - 2 = m + 11 by omega, show m + 13 - 3 = m + 10 by omega, show m + 13 - 4 = m + 9 by omega, show m + 13 - 5 = m + 8 by omega, show m + 13 - 6 = m + 7 by omega, show m + 13 - 7 = m + 6 by omega, show m + 13 - 8 = m + 5 by omega, show m + 13 - 9 = m + 4 by omega, show m + 13 - 10 = m + 3 by omega, show m + 13 - 11 = m + 2 by omega, show m + 13 - 12 = m + 1 by omega, show m + 13 - 13 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055833

/-! ## A055833.P7484464650777905038

`∑[∑[A051937(n+6)-6]]`
-/

namespace A055833.P7484464650777905038
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051937 (n + 6) - 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055833.P7484464650777905038

namespace A055833

/-- `∑[∑[A051937(n+6)-6]]` -/
def P7484464650777905038.Spec : Prop :=
  ∀ n, P7484464650777905038.a n = A055833 (n + 6)

end A055833

/-! ## A055833.P3774377592475955029

`∑[∑[∑[A155212(n+2)]-n]]`
-/

namespace A055833.P3774377592475955029
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155212 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j - (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055833.P3774377592475955029

namespace A055833

/-- `∑[∑[∑[A155212(n+2)]-n]]` -/
def P3774377592475955029.Spec : Prop :=
  ∀ n, P3774377592475955029.a n = A055833 (n + 6)

end A055833

/-! ## A055833.P12006122090697455412

`∑[∑[∑[A167614(n+3)]+n²]]`
-/

namespace A055833.P12006122090697455412
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167614 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + (n ^ 2 : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055833.P12006122090697455412

namespace A055833

/-- `∑[∑[∑[A167614(n+3)]+n²]]` -/
def P12006122090697455412.Spec : Prop :=
  ∀ n, P12006122090697455412.a n = A055833 (n + 6)

end A055833

/-!
# A055834: a(n) = T(2n,n), where T is the array in A055830.

The programs for A055834, the canonical program `A055834.P8816821777106061828` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055834 has offset 0).

The definition of A055834 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055834.P8816821777106061828

`ceil(A330793(n)/2)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055834

/-- `ceil(A330793(n)/2)` -/
def P8816821777106061828.Spec : Prop :=
  ∀ n, P8816821777106061828.a n = A055834 n

theorem P8816821777106061828.correct : P8816821777106061828.Spec := by
  intro n
  simp only [A055834]

end A055834

/-! ## A055834.P8596006735648001846

`ceil(A055835(n)/3)`
-/

namespace A055834.P8596006735648001846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A055835 n : ℚ) / 3⌉

end

end A055834.P8596006735648001846

namespace A055834

/-- `ceil(A055835(n)/3)` -/
def P8596006735648001846.Spec : Prop :=
  ∀ n, P8596006735648001846.a n = A055834 n

end A055834

/-! ## A055834.P13249931392831411886

`A330793(A028310(n))/2`
-/

namespace A055834.P13249931392831411886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 (A028310 n).toNat : ℚ) / 2

end

end A055834.P13249931392831411886

namespace A055834

/-- `A330793(A028310(n))/2` -/
def P13249931392831411886.Spec : Prop :=
  ∀ n, P13249931392831411886.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P5016977271395457906

`A330793(n)/A040000(n)`
-/

namespace A055834.P5016977271395457906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A040000 n : ℚ)

end

end A055834.P5016977271395457906

namespace A055834

/-- `A330793(n)/A040000(n)` -/
def P5016977271395457906.Spec : Prop :=
  ∀ n, P5016977271395457906.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P3939866019944891968

`A330793(n)/dr(A010008(n))`
-/

namespace A055834.P3939866019944891968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (SequenceMachineLib.digitalRoot (A010008 n) : ℚ)

end

end A055834.P3939866019944891968

namespace A055834

/-- `A330793(n)/dr(A010008(n))` -/
def P3939866019944891968.Spec : Prop :=
  ∀ n, P3939866019944891968.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P1343744485794740188

`A330793(n)/A036453(n+1)`
-/

namespace A055834.P1343744485794740188
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A036453 (n + 1) : ℚ)

end

end A055834.P1343744485794740188

namespace A055834

/-- `A330793(n)/A036453(n+1)` -/
def P1343744485794740188.Spec : Prop :=
  ∀ n, P1343744485794740188.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P5215131826683580873

`A330793(n)/A020639(A000132(n))`
-/

namespace A055834.P5215131826683580873
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A020639 (A000132 n).toNat : ℚ)

end

end A055834.P5215131826683580873

namespace A055834

/-- `A330793(n)/A020639(A000132(n))` -/
def P5215131826683580873.Spec : Prop :=
  ∀ n, P5215131826683580873.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P4359676275420289651

`A330793(n)/A020639(A103517(n))`
-/

namespace A055834.P4359676275420289651
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A020639 (A103517 n).toNat : ℚ)

end

end A055834.P4359676275420289651

namespace A055834

/-- `A330793(n)/A020639(A103517(n))` -/
def P4359676275420289651.Spec : Prop :=
  ∀ n, P4359676275420289651.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P7013969361065467791

`A330793(n)/A020639(A013916(n+1))`
-/

namespace A055834.P7013969361065467791
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A020639 (A013916 (n + 1)).toNat : ℚ)

end

end A055834.P7013969361065467791

namespace A055834

/-- `A330793(n)/A020639(A013916(n+1))` -/
def P7013969361065467791.Spec : Prop :=
  ∀ n, P7013969361065467791.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P3414546623145650650

`A330793(n)/A007947(A061142(n+1))`
-/

namespace A055834.P3414546623145650650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A007947 (A061142 (n + 1)).toNat : ℚ)

end

end A055834.P3414546623145650650

namespace A055834

/-- `A330793(n)/A007947(A061142(n+1))` -/
def P3414546623145650650.Spec : Prop :=
  ∀ n, P3414546623145650650.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P7198884170054311485

`A330793(n)/A130335(A130335(n+1))`
-/

namespace A055834.P7198884170054311485
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A130335 (A130335 (n + 1)).toNat : ℚ)

end

end A055834.P7198884170054311485

namespace A055834

/-- `A330793(n)/A130335(A130335(n+1))` -/
def P7198884170054311485.Spec : Prop :=
  ∀ n, P7198884170054311485.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P4725842921816039835

`A011782(n)/A011782(n+1)*A330793(n)`
-/

namespace A055834.P4725842921816039835
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 n : ℚ) / (A011782 (n + 1) : ℚ) * (A330793 n : ℚ)

end

end A055834.P4725842921816039835

namespace A055834

/-- `A011782(n)/A011782(n+1)*A330793(n)` -/
def P4725842921816039835.Spec : Prop :=
  ∀ n, P4725842921816039835.a n = (A055834 n : ℚ)

end A055834

/-! ## A055834.P12700233439342817526

`A330793(n)/A130335(n²+1)`
-/

namespace A055834.P12700233439342817526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A330793 n : ℚ) / (A130335 (n ^ 2 + 1) : ℚ)

end

end A055834.P12700233439342817526

namespace A055834

/-- `A330793(n)/A130335(n²+1)` -/
def P12700233439342817526.Spec : Prop :=
  ∀ n, P12700233439342817526.a n = (A055834 n : ℚ)

end A055834

/-!
# A055835: T(2n+1,n), where T is the array in A055830.

The programs for A055835, the canonical program `A055835.P12544012147194711532` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055835 has offset 0).

The definition of A055835 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 139 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055835.P12544012147194711532

`floor(3*A330793(n)/2)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055835

/-- `floor(3*A330793(n)/2)` -/
def P12544012147194711532.Spec : Prop :=
  ∀ n, P12544012147194711532.a n = A055835 n

theorem P12544012147194711532.correct : P12544012147194711532.Spec := by
  intro n
  simp only [A055835]

end A055835

/-! ## A055835.P9504349984457569916

`(n+1)/2*A400582(n+1)`
-/

namespace A055835.P9504349984457569916
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A400582 (n + 1) : ℚ)

end

end A055835.P9504349984457569916

namespace A055835

/-- `(n+1)/2*A400582(n+1)` -/
def P9504349984457569916.Spec : Prop :=
  ∀ n, P9504349984457569916.a n = (A055835 n : ℚ)

end A055835

/-! ## A055835.P8702440210025195699

`A122075(∑[4*n])`
-/

namespace A055835.P8702440210025195699
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055835.P8702440210025195699

namespace A055835

/-- `A122075(∑[4*n])` -/
def P8702440210025195699.Spec : Prop :=
  ∀ n, P8702440210025195699.a n = A055835 n

end A055835

/-! ## A055835.P5994180573229331324

`A208337((n+1)²+n²)`
-/

namespace A055835.P5994180573229331324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208337 ((n + 1) ^ 2 + n ^ 2)

end

end A055835.P5994180573229331324

namespace A055835

/-- `A208337((n+1)²+n²)` -/
def P5994180573229331324.Spec : Prop :=
  ∀ n, P5994180573229331324.a n = A055835 n

end A055835

/-! ## A055835.P6866690175113657645

`A055830(A056220(n+1))`
-/

namespace A055835.P6866690175113657645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (A056220 (n + 1)).toNat

end

end A055835.P6866690175113657645

namespace A055835

/-- `A055830(A056220(n+1))` -/
def P6866690175113657645.Spec : Prop :=
  ∀ n, P6866690175113657645.a n = A055835 n

end A055835

/-!
# A055836: T(2n+2, n), where T is the array in A055830.

The programs for A055836, the canonical program `A055836.P11324778939690355313` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055836 has offset 0).

The definition of A055836 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 138 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055836.P11324778939690355313

`A213684(1+n)+A038112(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055836

/-- `A213684(1+n)+A038112(n)` -/
def P11324778939690355313.Spec : Prop :=
  ∀ n, P11324778939690355313.a n = A055836 n

theorem P11324778939690355313.correct : P11324778939690355313.Spec := by
  intro n
  simp only [A055836]

end A055836

/-! ## A055836.P2994262185621950785

`A038112(n+1)+A038112(n)-A055834(n+1)`
-/

namespace A055836.P2994262185621950785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038112 (n + 1) + (A038112 n - A055834 (n + 1))

end

end A055836.P2994262185621950785

namespace A055836

/-- `A038112(n+1)+A038112(n)-A055834(n+1)` -/
def P2994262185621950785.Spec : Prop :=
  ∀ n, P2994262185621950785.a n = A055836 n

end A055836

/-! ## A055836.P16160073570699857349

`A038137(2*(1+n)²)+A038112(n)`
-/

namespace A055836.P16160073570699857349
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038137 (2 * (1 + n) ^ 2) + A038112 n

end

end A055836.P16160073570699857349

namespace A055836

/-- `A038137(2*(1+n)²)+A038112(n)` -/
def P16160073570699857349.Spec : Prop :=
  ∀ n, P16160073570699857349.a n = A055836 n

end A055836

/-! ## A055836.P5152475469401317107

`A055830(∑[4*n+3]+n)`
-/

namespace A055836.P5152475469401317107
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A055836.P5152475469401317107

namespace A055836

/-- `A055830(∑[4*n+3]+n)` -/
def P5152475469401317107.Spec : Prop :=
  ∀ n, P5152475469401317107.a n = A055836 n

end A055836

/-! ## A055836.P15009500323303536311

`A122075(4*n+2*n²+1)`
-/

namespace A055836.P15009500323303536311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (4 * n + 2 * n ^ 2 + 1)

end

end A055836.P15009500323303536311

namespace A055836

/-- `A122075(4*n+2*n²+1)` -/
def P15009500323303536311.Spec : Prop :=
  ∀ n, P15009500323303536311.a n = A055836 n

end A055836

/-! ## A055836.P11714557743089408507

`A208337(A058331(n+1))`
-/

namespace A055836.P11714557743089408507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208337 (A058331 (n + 1)).toNat

end

end A055836.P11714557743089408507

namespace A055836

/-- `A208337(A058331(n+1))` -/
def P11714557743089408507.Spec : Prop :=
  ∀ n, P11714557743089408507.a n = A055836 n

end A055836

/-!
# A055837: T(2n+3,n), where T is the array in A055830.

The programs for A055837, there is no canonical definition to state claims against.
-/

/-! ## A055837.P14729727789352573848

`A122075(A090288(n)+1)`
-/

namespace A055837.P14729727789352573848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (A090288 n + 1).toNat

end

end A055837.P14729727789352573848

/-! ## A055837.P10039646114510667966

`A208337(A001844(n+1)+1)`
-/

namespace A055837.P10039646114510667966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208337 (A001844 (n + 1) + 1).toNat

end

end A055837.P10039646114510667966

/-! ## A055837.P6966056148994710101

`A055830(2*(n+1)*(n+3))`
-/

namespace A055837.P6966056148994710101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (2 * ((n + 1) * (n + 3)))

end

end A055837.P6966056148994710101

/-! ## A055837.P573976452256619851

`A209599(A081270(n))`
-/

namespace A055837.P573976452256619851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209599 (A081270 n).toNat

end

end A055837.P573976452256619851

/-! ## A055837.P11578113030360736523

`A236076(A022267(n+1))`
-/

namespace A055837.P11578113030360736523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236076 (A022267 (n + 1)).toNat

end

end A055837.P11578113030360736523

/-!
# A055838: T(2n+4,n), where T is the array in A055830.

The programs for A055838, there is no canonical definition to state claims against.
-/

/-! ## A055838.P7519601797264113603

`A122075(2*(n+1)*(n+3))`
-/

namespace A055838.P7519601797264113603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (2 * ((n + 1) * (n + 3)))

end

end A055838.P7519601797264113603

/-! ## A055838.P15022038941340523292

`A208337((n+1)²+(n+3)²)`
-/

namespace A055838.P15022038941340523292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208337 ((n + 1) ^ 2 + (n + 3) ^ 2)

end

end A055838.P15022038941340523292

/-! ## A055838.P8623158556412452788

`A055830(A090288(n+1))`
-/

namespace A055838.P8623158556412452788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (A090288 (n + 1)).toNat

end

end A055838.P8623158556412452788

/-! ## A055838.P487467470433290557

`A122950(A064226(n+1))`
-/

namespace A055838.P487467470433290557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122950 (A064226 (n + 1)).toNat

end

end A055838.P487467470433290557

/-! ## A055838.P2879103554627739708

`A236076(A081267(n+1))`
-/

namespace A055838.P2879103554627739708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236076 (A081267 (n + 1)).toNat

end

end A055838.P2879103554627739708

/-!
# A055839: T(2n+5,n), where T is the array in A055830.

The programs for A055839, there is no canonical definition to state claims against.
-/

/-! ## A055839.P12242741406169124352

`A122075(A090288(n+1))`
-/

namespace A055839.P12242741406169124352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (A090288 (n + 1)).toNat

end

end A055839.P12242741406169124352

/-! ## A055839.P1531955250305219222

`A055830(A268581(n+1))`
-/

namespace A055839.P1531955250305219222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (A268581 (n + 1)).toNat

end

end A055839.P1531955250305219222

/-! ## A055839.P9332378634994269248

`A236076(A064226(n+1))`
-/

namespace A055839.P9332378634994269248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236076 (A064226 (n + 1)).toNat

end

end A055839.P9332378634994269248

/-!
# A055840: T(2n+6,n), where T is the array in A055830.

The programs for A055840, there is no canonical definition to state claims against.
-/

/-! ## A055840.P6442944104423607653

`A122075(A268581(1+n))`
-/

namespace A055840.P6442944104423607653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122075 (A268581 (1 + n)).toNat

end

end A055840.P6442944104423607653

/-! ## A055840.P6237329149942169466

`A055830(A059993(n+2))`
-/

namespace A055840.P6237329149942169466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055830 (A059993 (n + 2)).toNat

end

end A055840.P6237329149942169466

/-! ## A055840.P18374104844262844550

`A236076(A006137(n+2))`
-/

namespace A055840.P18374104844262844550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236076 (A006137 (n + 2)).toNat

end

end A055840.P18374104844262844550

/-! ## A055840.P2944293449649675127

`A209599(A081270(n+1)-1)`
-/

namespace A055840.P2944293449649675127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209599 (A081270 (n + 1) - 1).toNat

end

end A055840.P2944293449649675127

/-!
# A055841: Number of compositions of n into 3*j-1 kinds of j's for all j >= 1.

The programs for A055841, the canonical program `A055841.P13781602304579062682` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055841 has offset 0).

The definition of A055841 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055841.P13087526415533454631

`ogf((1-2x+x^2)/(1-4x))`
-/

namespace A055841.P13087526415533454631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -4] n

end

end A055841.P13087526415533454631

namespace A055841

/-- `ogf((1-2x+x^2)/(1-4x))` -/
def P13087526415533454631.Spec : Prop :=
  ∀ n, P13087526415533454631.a n = A055841 n

/-- Found by the tactic `generating_function`. -/
theorem P13087526415533454631.correct : P13087526415533454631.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055841, Nat.add_sub_cancel, A055841.P13087526415533454631.a, A055841.P13781602304579062682.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055841

/-! ## A055841.P13781602304579062682

`4*a(n-1)` with `a(0)=1, a(1)=2, a(2)=9`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055841

/-- `4*a(n-1)` -/
def P13781602304579062682.Spec : Prop :=
  ∀ n, (P13781602304579062682.a n : ℤ) = A055841 n

theorem P13781602304579062682.correct : P13781602304579062682.Spec := by
  intro n
  simp only [A055841]

end A055841

/-! ## A055841.P16509285071372308859

`∑{#}[n, A201780(C(n+1, 2)+#)*2^#]`
-/

namespace A055841.P16509285071372308859
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A201780 (Nat.choose (n + 1) 2 + k) * (2 ^ k : ℤ)

end

end A055841.P16509285071372308859

namespace A055841

/-- `∑{#}[n, A201780(C(n+1, 2)+#)*2^#]` -/
def P16509285071372308859.Spec : Prop :=
  ∀ n, P16509285071372308859.a n = A055841 n

end A055841

/-! ## A055841.P4437069589320237912

`record[4*T(n-1,k-1)]` with `a(0)=1, a(1)=2, a(2)=9`
-/

namespace A055841.P4437069589320237912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 9] fun n f1 =>
  4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055841.P4437069589320237912

namespace A055841

/-- `record[4*T(n-1,k-1)]` -/
def P4437069589320237912.Spec : Prop :=
  ∀ n, (P4437069589320237912.a n : ℤ) = A055841 n

end A055841

/-! ## A055841.P17325922436350297344

`round(9*4^(n-2))`
-/

namespace A055841.P17325922436350297344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (9 * (4 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A055841.P17325922436350297344

namespace A055841

/-- `round(9*4^(n-2))` -/
def P17325922436350297344.Spec : Prop :=
  ∀ n, P17325922436350297344.a n = A055841 n

end A055841

/-! ## A055841.P16973361984200308356

`a(n-1)/(1/2)²` with `a(0)=1, a(1)=2, a(2)=9`
-/

namespace A055841.P16973361984200308356
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 9] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2

end

end A055841.P16973361984200308356

namespace A055841

/-- `a(n-1)/(1/2)²` -/
def P16973361984200308356.Spec : Prop :=
  ∀ n, P16973361984200308356.a n = (A055841 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16973361984200308356.correct : P16973361984200308356.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055841] [A055841.P16973361984200308356.a, A055841.P13781602304579062682.a] []

end A055841

/-! ## A055841.P13847750468008663677

`floor(a(n-1))/(1-3/4)` with `a(0)=1, a(1)=2, a(2)=9`

`floor` is left out, it is the identity on integers.
-/

namespace A055841.P13847750468008663677
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2, 9] fun n a =>
  (⌊a (n - 1)⌋ : ℚ) / (1 - (3 : ℚ) / 4)

end

end A055841.P13847750468008663677

namespace A055841

/-- `floor(a(n-1))/(1-3/4)` -/
def P13847750468008663677.Spec : Prop :=
  ∀ n, P13847750468008663677.a n = (A055841 n : ℚ)

end A055841

/-! ## A055841.P5388766418008797858

`∑[A056120(n)]`
-/

namespace A055841.P5388766418008797858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055841.P5388766418008797858

namespace A055841

/-- `∑[A056120(n)]` -/
def P5388766418008797858.Spec : Prop :=
  ∀ n, P5388766418008797858.a n = A055841 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5388766418008797858.correct : P5388766418008797858.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055841] [A055841.P5388766418008797858.f1, A055841.P5388766418008797858.a, A055841.P13781602304579062682.a] [A056120, A056120.P13204565458633931208.a]

end A055841

/-! ## A055841.P14931756604066728799

`∑[∑[A118265(n)]]`
-/

namespace A055841.P14931756604066728799
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118265 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055841.P14931756604066728799

namespace A055841

/-- `∑[∑[A118265(n)]]` -/
def P14931756604066728799.Spec : Prop :=
  ∀ n, P14931756604066728799.a n = A055841 n

end A055841

/-! ## A055841.P105584336012979426

`floor((A042950(n)/2)²)`
-/

namespace A055841.P105584336012979426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A042950 n : ℚ) / 2) ^ 2⌋

end

end A055841.P105584336012979426

namespace A055841

/-- `floor((A042950(n)/2)²)` -/
def P105584336012979426.Spec : Prop :=
  ∀ n, P105584336012979426.a n = A055841 n

end A055841

/-! ## A055841.P11973284259252204627

`floor(Δ[A003945(n)/2]²)`
-/

namespace A055841.P11973284259252204627
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003945 n : ℚ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n) ^ 2⌋

end

end A055841.P11973284259252204627

namespace A055841

/-- `floor(Δ[A003945(n)/2]²)` -/
def P11973284259252204627.Spec : Prop :=
  ∀ n, P11973284259252204627.a n = A055841 n

end A055841

/-! ## A055841.P1083722050891003095

`Δ[Δ[or(n, A166444(n)²)]]`
-/

namespace A055841.P1083722050891003095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A166444 n ^ 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055841.P1083722050891003095

namespace A055841

/-- `Δ[Δ[or(n, A166444(n)²)]]` -/
def P1083722050891003095.Spec : Prop :=
  ∀ n, P1083722050891003095.a n = A055841 n

end A055841

/-! ## A055841.P7872710844609988730

`floor((A110164(n+1)/2)²)`
-/

namespace A055841.P7872710844609988730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A110164 (n + 1) : ℚ) / 2) ^ 2⌋

end

end A055841.P7872710844609988730

namespace A055841

/-- `floor((A110164(n+1)/2)²)` -/
def P7872710844609988730.Spec : Prop :=
  ∀ n, P7872710844609988730.a n = A055841 n

end A055841

/-! ## A055841.P1199033680326227394

`char[1]+A122391(n+1)²`
-/

namespace A055841.P1199033680326227394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + A122391 (n + 1) ^ 2

end

end A055841.P1199033680326227394

namespace A055841

/-- `char[1]+A122391(n+1)²` -/
def P1199033680326227394.Spec : Prop :=
  ∀ n, P1199033680326227394.a n = A055841 n

end A055841

/-! ## A055841.P15107832252485420216

`Δ[Δ[floor((A131577(n)/2)²)]]`
-/

namespace A055841.P15107832252485420216
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A131577 n : ℚ) / 2) ^ 2⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055841.P15107832252485420216

namespace A055841

/-- `Δ[Δ[floor((A131577(n)/2)²)]]` -/
def P15107832252485420216.Spec : Prop :=
  ∀ n, P15107832252485420216.a n = A055841 n

end A055841

/-! ## A055841.P11491668458996041650

`or(floor(4^(n-2)), A081294(n))`
-/

namespace A055841.P11491668458996041650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(4 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋ (A081294 n)

end

end A055841.P11491668458996041650

namespace A055841

/-- `or(floor(4^(n-2)), A081294(n))` -/
def P11491668458996041650.Spec : Prop :=
  ∀ n, P11491668458996041650.a n = A055841 n

end A055841

/-! ## A055841.P145220974576913838

`record[A029744(n+1)^gcd(2, n)]`
-/

namespace A055841.P145220974576913838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 1) ^ Nat.gcd 2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055841.P145220974576913838

namespace A055841

/-- `record[A029744(n+1)^gcd(2, n)]` -/
def P145220974576913838.Spec : Prop :=
  ∀ n, P145220974576913838.a n = A055841 n

end A055841

/-! ## A055841.P2177348546532650498

`A131577(2*n)+A034008(n)²`
-/

namespace A055841.P2177348546532650498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131577 (2 * n) + A034008 n ^ 2

end

end A055841.P2177348546532650498

namespace A055841

/-- `A131577(2*n)+A034008(n)²` -/
def P2177348546532650498.Spec : Prop :=
  ∀ n, P2177348546532650498.a n = A055841 n

end A055841

/-! ## A055841.P1117175414211793050

`A110164(n)²-and(2, A290859(n))`
-/

namespace A055841.P1117175414211793050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110164 n ^ 2 - Int.land 2 (A290859 n)

end

end A055841.P1117175414211793050

namespace A055841

/-- `A110164(n)²-and(2, A290859(n))` -/
def P1117175414211793050.Spec : Prop :=
  ∀ n, P1117175414211793050.a n = A055841 n

end A055841

/-! ## A055841.P14906652771528607999

`∑[A122391(n)]*A122391(n+1)`
-/

namespace A055841.P14906652771528607999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122391 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A122391 (n + 1)

end

end A055841.P14906652771528607999

namespace A055841

/-- `∑[A122391(n)]*A122391(n+1)` -/
def P14906652771528607999.Spec : Prop :=
  ∀ n, P14906652771528607999.a n = A055841 n

end A055841

/-!
# A055842: Expansion of (1-x)^2/(1-5*x).

The programs for A055842, the canonical program `A055842.P7979007620525639741` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055842 has offset 0).

The definition of A055842 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x+x^2)/(1-5x))` (program `A055842.P7979007620525639741`, by `A055842.P7979007620525639741.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055842.P7979007620525639741

`ogf((1-2x+x^2)/(1-5x))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055842

/-- `ogf((1-2x+x^2)/(1-5x))` -/
def P7979007620525639741.Spec : Prop :=
  ∀ n, P7979007620525639741.a n = A055842 n

theorem P7979007620525639741.correct : P7979007620525639741.Spec := by
  intro n
  simp only [A055842]

end A055842

/-! ## A055842.P2009830918531012792

`5*a(n-1)` with `a(0)=1, a(1)=3, a(2)=16`
-/

namespace A055842.P2009830918531012792
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 16] fun n a =>
  5 * a (n - 1)

end

end A055842.P2009830918531012792

namespace A055842

/-- `5*a(n-1)` -/
def P2009830918531012792.Spec : Prop :=
  ∀ n, (P2009830918531012792.a n : ℤ) = A055842 n

/-- Found by the tactic `generating_function`. -/
theorem P2009830918531012792.correct : P2009830918531012792.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055842, Nat.add_sub_cancel, A055842.P2009830918531012792.a, A055842.P7979007620525639741.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055842

/-! ## A055842.P8790084881035736223

`∑{#}[n, A201780(C(n+1, 2)+#)*3^#]`
-/

namespace A055842.P8790084881035736223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A201780 (Nat.choose (n + 1) 2 + k) * (3 ^ k : ℤ)

end

end A055842.P8790084881035736223

namespace A055842

/-- `∑{#}[n, A201780(C(n+1, 2)+#)*3^#]` -/
def P8790084881035736223.Spec : Prop :=
  ∀ n, P8790084881035736223.a n = A055842 n

end A055842

/-! ## A055842.P11256346333555517238

`record[5*T(n-1,k)]` with `a(0)=1, a(1)=3, a(2)=16`
-/

namespace A055842.P11256346333555517238
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 16] fun n f1 =>
  5 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055842.P11256346333555517238

namespace A055842

/-- `record[5*T(n-1,k)]` -/
def P11256346333555517238.Spec : Prop :=
  ∀ n, (P11256346333555517238.a n : ℤ) = A055842 n

end A055842

/-! ## A055842.P5458571627146997602

`round(16*5^(n-2))`
-/

namespace A055842.P5458571627146997602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (16 * (5 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A055842.P5458571627146997602

namespace A055842

/-- `round(16*5^(n-2))` -/
def P5458571627146997602.Spec : Prop :=
  ∀ n, P5458571627146997602.a n = A055842 n

end A055842

/-! ## A055842.P7568121256204863446

`abs(Δ[a(n-1)/(1-4/5)])` with `a(0)=2, a(1)=1, a(2)=4`
-/

namespace A055842.P7568121256204863446
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 1, 4] fun n f1 =>
  f1 (n - 1) / (1 - (4 : ℚ) / 5)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A055842.P7568121256204863446

namespace A055842

/-- `abs(Δ[a(n-1)/(1-4/5)])` -/
def P7568121256204863446.Spec : Prop :=
  ∀ n, P7568121256204863446.a n = (A055842 n : ℚ)

end A055842

/-! ## A055842.P16749224618741945257

`∑[∑[∑[A118266(n)]]]`
-/

namespace A055842.P16749224618741945257
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118266 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055842.P16749224618741945257

namespace A055842

/-- `∑[∑[∑[A118266(n)]]]` -/
def P16749224618741945257.Spec : Prop :=
  ∀ n, P16749224618741945257.a n = A055842 n

end A055842

/-! ## A055842.P7643149613848320096

`A005054(n)-round(A005054(n)/5)`
-/

namespace A055842.P7643149613848320096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005054 n - SequenceMachineLib.roundAway ((A005054 n : ℚ) / 5)

end

end A055842.P7643149613848320096

namespace A055842

/-- `A005054(n)-round(A005054(n)/5)` -/
def P7643149613848320096.Spec : Prop :=
  ∀ n, P7643149613848320096.a n = A055842 n

end A055842

/-! ## A055842.P2018432499647747472

`floor(A005054(n)/A000351(n)*A005054(n))`
-/

namespace A055842.P2018432499647747472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A005054 n : ℚ) / (A000351 n : ℚ) * (A005054 n : ℚ)⌋

end

end A055842.P2018432499647747472

namespace A055842

/-- `floor(A005054(n)/A000351(n)*A005054(n))` -/
def P2018432499647747472.Spec : Prop :=
  ∀ n, P2018432499647747472.a n = A055842 n

end A055842

/-! ## A055842.P5035152930638495550

`ceil(A264273(n+1)/16)`
-/

namespace A055842.P5035152930638495550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A264273 (n + 1) : ℚ) / 16⌉

end

end A055842.P5035152930638495550

namespace A055842

/-- `ceil(A264273(n+1)/16)` -/
def P5035152930638495550.Spec : Prop :=
  ∀ n, P5035152930638495550.a n = A055842 n

end A055842

/-!
# A055843: Expansion of (1+3*x)/(1-x)^10.

The programs for A055843, the canonical program `A055843.P217237794766383187` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055843 has offset 0).

The definition of A055843 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+3x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` (program `A055843.P217237794766383187`, by `A055843.P217237794766383187.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055843.P11795092254426439602

`(4*n+9)*C(n+8, 8)/9`
-/

namespace A055843.P11795092254426439602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((4 * n + 9) * Nat.choose (n + 8) 8 : ℚ) / 9

end

end A055843.P11795092254426439602

namespace A055843

/-- `(4*n+9)*C(n+8, 8)/9` -/
def P11795092254426439602.Spec : Prop :=
  ∀ n, P11795092254426439602.a n = (A055843 n : ℚ)

end A055843

/-! ## A055843.P13673213389990630587

`4*C(n+9, 9)-3*C(n+8, 8)`
-/

namespace A055843.P13673213389990630587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.choose (n + 9) 9 : ℤ) - (3 * Nat.choose (n + 8) 8 : ℤ)

end

end A055843.P13673213389990630587

namespace A055843

/-- `4*C(n+9, 9)-3*C(n+8, 8)` -/
def P13673213389990630587.Spec : Prop :=
  ∀ n, P13673213389990630587.a n = A055843 n

end A055843

/-! ## A055843.P217237794766383187

`ogf((1+3x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055843

/-- `ogf((1+3x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P217237794766383187.Spec : Prop :=
  ∀ n, P217237794766383187.a n = A055843 n

theorem P217237794766383187.correct : P217237794766383187.Spec := by
  intro n
  simp only [A055843]

end A055843

/-! ## A055843.P1917631043895173519

`∑[(n/2+1)*C(n+7, 7)]`
-/

namespace A055843.P1917631043895173519
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2 + 1) * (Nat.choose (n + 7) 7 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055843.P1917631043895173519

namespace A055843

/-- `∑[(n/2+1)*C(n+7, 7)]` -/
def P1917631043895173519.Spec : Prop :=
  ∀ n, P1917631043895173519.a n = (A055843 n : ℚ)

end A055843

/-! ## A055843.P5882146147000410687

`∑[∑[∑[∑[∑[(n+1)*C(n+3, 3)]]]]]`
-/

namespace A055843.P5882146147000410687
noncomputable section

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 3) 3

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055843.P5882146147000410687

namespace A055843

/-- `∑[∑[∑[∑[∑[(n+1)*C(n+3, 3)]]]]]` -/
def P5882146147000410687.Spec : Prop :=
  ∀ n, (P5882146147000410687.a n : ℤ) = A055843 n

end A055843

/-! ## A055843.P259586002802308416

`∑[∑[∑[∑[∑[(n+1)*∑[∑[n+1]]]]]]]`
-/

namespace A055843.P259586002802308416
noncomputable section

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f7 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f6 j)

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055843.P259586002802308416

namespace A055843

/-- `∑[∑[∑[∑[∑[(n+1)*∑[∑[n+1]]]]]]]` -/
def P259586002802308416.Spec : Prop :=
  ∀ n, (P259586002802308416.a n : ℤ) = A055843 n

end A055843

/-! ## A055843.P81291607467918242

`∑[7*A052181(n)]/7`
-/

namespace A055843.P81291607467918242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 * A052181 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 7

end

end A055843.P81291607467918242

namespace A055843

/-- `∑[7*A052181(n)]/7` -/
def P81291607467918242.Spec : Prop :=
  ∀ n, P81291607467918242.a n = (A055843 n : ℚ)

end A055843

/-! ## A055843.P4049572882367735170

`∑[(n+1)/2*A027818(n+1)]/7`
-/

namespace A055843.P4049572882367735170
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A027818 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) / 7

end

end A055843.P4049572882367735170

namespace A055843

/-- `∑[(n+1)/2*A027818(n+1)]/7` -/
def P4049572882367735170.Spec : Prop :=
  ∀ n, P4049572882367735170.a n = (A055843 n : ℚ)

end A055843

/-! ## A055843.P17614801564555329873

`2*A053310(n)-A054333(n)`
-/

namespace A055843.P17614801564555329873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053310 n - A054333 n

end

end A055843.P17614801564555329873

namespace A055843

/-- `2*A053310(n)-A054333(n)` -/
def P17614801564555329873.Spec : Prop :=
  ∀ n, P17614801564555329873.a n = A055843 n

end A055843

/-! ## A055843.P17201667120436753433

`2*A055844(n)-A055848(n)`
-/

namespace A055843.P17201667120436753433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055844 n - A055848 n

end

end A055843.P17201667120436753433

namespace A055843

/-- `2*A055844(n)-A055848(n)` -/
def P17201667120436753433.Spec : Prop :=
  ∀ n, P17201667120436753433.a n = A055843 n

end A055843

/-! ## A055843.P632755295283009609

`2*A054333(n)-A000581(n+8)`
-/

namespace A055843.P632755295283009609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054333 n - A000581 (n + 8)

end

end A055843.P632755295283009609

namespace A055843

/-- `2*A054333(n)-A000581(n+8)` -/
def P632755295283009609.Spec : Prop :=
  ∀ n, P632755295283009609.a n = A055843 n

end A055843

/-! ## A055843.P4170732596036638950

`∑[2*A053347(n)]-A000581(n+8)`
-/

namespace A055843.P4170732596036638950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053347 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000581 (n + 8)

end

end A055843.P4170732596036638950

namespace A055843

/-- `∑[2*A053347(n)]-A000581(n+8)` -/
def P4170732596036638950.Spec : Prop :=
  ∀ n, P4170732596036638950.a n = A055843 n

end A055843

/-!
# A055844: a(n) = (5*n + 9)*binomial(n+8, 8)/9.

The programs for A055844, the canonical program `A055844.P3977546084257467032` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055844 has offset 0).

The definition of A055844 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(5*n+9)*C(n+8, 8)/9` (program `A055844.P4427112042378294572`, by `A055844.P4427112042378294572.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055844.P4427112042378294572

`(5*n+9)*C(n+8, 8)/9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A055844.P4427112042378294572
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((5 * n + 9) * Nat.choose (n + 8) 8 : ℚ) / 9

end

end A055844.P4427112042378294572

namespace A055844

/-- `(5*n+9)*C(n+8, 8)/9` -/
def P4427112042378294572.Spec : Prop :=
  ∀ n, P4427112042378294572.a n = (A055844 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P4427112042378294572.correct : P4427112042378294572.Spec := by
  intro n
  simp only [A055844, Nat.add_sub_cancel, A055844.P4427112042378294572.a, A055844.P3977546084257467032.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055844

/-! ## A055844.P3977546084257467032

`5*C(n+9, 9)-4*C(n+8, 8)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055844

/-- `5*C(n+9, 9)-4*C(n+8, 8)` -/
def P3977546084257467032.Spec : Prop :=
  ∀ n, P3977546084257467032.a n = A055844 n

theorem P3977546084257467032.correct : P3977546084257467032.Spec := by
  intro n
  simp only [A055844]

end A055844

/-! ## A055844.P285963300788801010

`ogf((1+4x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`
-/

namespace A055844.P285963300788801010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -10, 45, -120, 210, -252, 210, -120, 45, -10, 1] n

end

end A055844.P285963300788801010

namespace A055844

/-- `ogf((1+4x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P285963300788801010.Spec : Prop :=
  ∀ n, P285963300788801010.a n = A055844 n

end A055844

/-! ## A055844.P2117747079876987675

`∑[∑[∑[∑[(n+1)*C(n+4, 4)]]]]`
-/

namespace A055844.P2117747079876987675
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 4) 4

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055844.P2117747079876987675

namespace A055844

/-- `∑[∑[∑[∑[(n+1)*C(n+4, 4)]]]]` -/
def P2117747079876987675.Spec : Prop :=
  ∀ n, (P2117747079876987675.a n : ℤ) = A055844 n

end A055844

/-! ## A055844.P18420583439219673401

`∑[∑[∑[∑[(n+1)*∑[∑[∑[n+1]]]]]]]`
-/

namespace A055844.P18420583439219673401
noncomputable section

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f7 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f5 j)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055844.P18420583439219673401

namespace A055844

/-- `∑[∑[∑[∑[(n+1)*∑[∑[∑[n+1]]]]]]]` -/
def P18420583439219673401.Spec : Prop :=
  ∀ n, (P18420583439219673401.a n : ℤ) = A055844 n

end A055844

/-! ## A055844.P8462089331117548307

`A052255(n)+a(n-1)` with `a(0)=1`
-/

namespace A055844.P8462089331117548307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A052255 n + a (n - 1)

end

end A055844.P8462089331117548307

namespace A055844

/-- `A052255(n)+a(n-1)` -/
def P8462089331117548307.Spec : Prop :=
  ∀ n, P8462089331117548307.a n = A055844 n

end A055844

/-! ## A055844.P11216810665830257080

`2*A055843(n)-A053310(n)`
-/

namespace A055844.P11216810665830257080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055843 n - A053310 n

end

end A055844.P11216810665830257080

namespace A055844

/-- `2*A055843(n)-A053310(n)` -/
def P11216810665830257080.Spec : Prop :=
  ∀ n, P11216810665830257080.a n = A055844 n

end A055844

/-! ## A055844.P15157160172319916367

`(A055994(n)+A053310(n))/2`
-/

namespace A055844.P15157160172319916367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055994 n + A053310 n : ℚ) / 2

end

end A055844.P15157160172319916367

namespace A055844

/-- `(A055994(n)+A053310(n))/2` -/
def P15157160172319916367.Spec : Prop :=
  ∀ n, P15157160172319916367.a n = (A055844 n : ℚ)

end A055844

/-! ## A055844.P1072095481020025390

`(A055848(n)+A055843(n))/2`
-/

namespace A055844.P1072095481020025390
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055848 n + A055843 n : ℚ) / 2

end

end A055844.P1072095481020025390

namespace A055844

/-- `(A055848(n)+A055843(n))/2` -/
def P1072095481020025390.Spec : Prop :=
  ∀ n, P1072095481020025390.a n = (A055844 n : ℚ)

end A055844

/-! ## A055844.P2604175359458939376

`2*A055994(n)-A056003(n)`
-/

namespace A055844.P2604175359458939376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055994 n - A056003 n

end

end A055844.P2604175359458939376

namespace A055844

/-- `2*A055994(n)-A056003(n)` -/
def P2604175359458939376.Spec : Prop :=
  ∀ n, P2604175359458939376.a n = A055844 n

end A055844

/-! ## A055844.P485051639876421839

`(A056003(n)+A000582(n+9))/2`
-/

namespace A055844.P485051639876421839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A056003 n + A000582 (n + 9) : ℚ) / 2

end

end A055844.P485051639876421839

namespace A055844

/-- `(A056003(n)+A000582(n+9))/2` -/
def P485051639876421839.Spec : Prop :=
  ∀ n, P485051639876421839.a n = (A055844 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P485051639876421839.correct : P485051639876421839.Spec := by
  intro n
  simp only [A055844, Nat.add_sub_cancel, A055844.P485051639876421839.a, A055844.P3977546084257467032.a, A000582, A000582.P5339973766427948568.a, A056003, A056003.P10626259169423566965.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055844

/-! ## A055844.P16413520617476237321

`5*A000582(n+9)-4*A000581(n+8)`
-/

namespace A055844.P16413520617476237321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A000582 (n + 9) - 4 * A000581 (n + 8)

end

end A055844.P16413520617476237321

namespace A055844

/-- `5*A000582(n+9)-4*A000581(n+8)` -/
def P16413520617476237321.Spec : Prop :=
  ∀ n, P16413520617476237321.a n = A055844 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16413520617476237321.correct : P16413520617476237321.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055844] [A055844.P16413520617476237321.a, A055844.P3977546084257467032.a] []

end A055844

/-! ## A055844.P2677502890161680536

`A093562(A133263(n+10)-(n+3))`
-/

namespace A055844.P2677502890161680536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093562 (A133263 (n + 10) - (n + 3 : ℤ)).toNat

end

end A055844.P2677502890161680536

namespace A055844

/-- `A093562(A133263(n+10)-(n+3))` -/
def P2677502890161680536.Spec : Prop :=
  ∀ n, P2677502890161680536.a n = A055844 n

end A055844

/-! ## A055844.P14142880861821637726

`A096940(A056000(n+6))`
-/

namespace A055844.P14142880861821637726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096940 (A056000 (n + 6)).toNat

end

end A055844.P14142880861821637726

namespace A055844

/-- `A096940(A056000(n+6))` -/
def P14142880861821637726.Spec : Prop :=
  ∀ n, P14142880861821637726.a n = A055844 n

end A055844

/-!
# A055845: a(n) = 4*a(n-1) - a(n-2) with a(0)=1, a(1)=8.

The programs for A055845, the canonical program `A055845.P16576345818623768086` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055845 has offset 0).

The definition of A055845 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*a(n-1)-a(n-2)` (program `A055845.P16576345818623768086`, by `A055845.P16576345818623768086.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055845.P1592788245868165603

`ogf((1+4x)/(1-4x+x^2))`
-/

namespace A055845.P1592788245868165603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 4] [1, -4, 1] n

end

end A055845.P1592788245868165603

namespace A055845

/-- `ogf((1+4x)/(1-4x+x^2))` -/
def P1592788245868165603.Spec : Prop :=
  ∀ n, P1592788245868165603.a n = A055845 n

/-- Found by the tactic `generating_function`. -/
theorem P1592788245868165603.correct : P1592788245868165603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055845, Nat.add_sub_cancel, A055845.P1592788245868165603.a, A055845.P16576345818623768086.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A055845

/-! ## A055845.P16576345818623768086

`4*a(n-1)-a(n-2)` with `a(0)=1, a(1)=8`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055845

/-- `4*a(n-1)-a(n-2)` -/
def P16576345818623768086.Spec : Prop :=
  ∀ n, P16576345818623768086.a n = A055845 n

theorem P16576345818623768086.correct : P16576345818623768086.Spec := by
  intro n
  simp only [A055845]

end A055845

/-! ## A055845.P2548951672269159852

`record[abs(T(n-2,k)-2*2*T(n-1,k))]` with `a(0)=1, a(1)=8`
-/

namespace A055845.P2548951672269159852
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n f1 =>
  |SequenceMachineLib.triUp2 f1 n - 2 * (2 * SequenceMachineLib.triUp f1 n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055845.P2548951672269159852

namespace A055845

/-- `record[abs(T(n-2,k)-2*2*T(n-1,k))]` -/
def P2548951672269159852.Spec : Prop :=
  ∀ n, P2548951672269159852.a n = A055845 n

end A055845

/-! ## A055845.P17953130227717885000

`a(n-1)/(1/2)²-a(n-2)` with `a(0)=1, a(1)=8`
-/

namespace A055845.P17953130227717885000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 8] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - a (n - 2)

end

end A055845.P17953130227717885000

namespace A055845

/-- `a(n-1)/(1/2)²-a(n-2)` -/
def P17953130227717885000.Spec : Prop :=
  ∀ n, P17953130227717885000.a n = (A055845 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17953130227717885000.correct : P17953130227717885000.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055845] [A055845.P17953130227717885000.a, A055845.P16576345818623768086.a] []

end A055845

/-! ## A055845.P713991975354705465

`A005320(n)+A001834(n)`
-/

namespace A055845.P713991975354705465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005320 n + A001834 n

end

end A055845.P713991975354705465

namespace A055845

/-- `A005320(n)+A001834(n)` -/
def P713991975354705465.Spec : Prop :=
  ∀ n, P713991975354705465.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P713991975354705465.correct : P713991975354705465.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P713991975354705465.a, A055845.P16576345818623768086.a] [A001834, A001834.P9583742377851660408.a, A005320, A005320.P13982231631067851633.a]

end A055845

/-! ## A055845.P15908587365422583298

`A054485(n)+A001353(n)`
-/

namespace A055845.P15908587365422583298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054485 n + A001353 n

end

end A055845.P15908587365422583298

namespace A055845

/-- `A054485(n)+A001353(n)` -/
def P15908587365422583298.Spec : Prop :=
  ∀ n, P15908587365422583298.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15908587365422583298.correct : P15908587365422583298.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P15908587365422583298.a, A055845.P16576345818623768086.a] [A001353, A001353.P13512861713370832559.a, A054485, A054485.P7681277805820408975.a]

end A055845

/-! ## A055845.P7757143982198047610

`A054491(n)+A052530(n)`
-/

namespace A055845.P7757143982198047610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054491 n + A052530 n

end

end A055845.P7757143982198047610

namespace A055845

/-- `A054491(n)+A052530(n)` -/
def P7757143982198047610.Spec : Prop :=
  ∀ n, P7757143982198047610.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7757143982198047610.correct : P7757143982198047610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P7757143982198047610.a, A055845.P16576345818623768086.a] [A052530, A052530.P4486985900610601816.a, A054491, A054491.P5284808898361570194.a]

end A055845

/-! ## A055845.P11719626402298547980

`A077234(n)-A001835(n)`
-/

namespace A055845.P11719626402298547980
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077234 n - A001835 n

end

end A055845.P11719626402298547980

namespace A055845

/-- `A077234(n)-A001835(n)` -/
def P11719626402298547980.Spec : Prop :=
  ∀ n, P11719626402298547980.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11719626402298547980.correct : P11719626402298547980.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P11719626402298547980.a, A055845.P16576345818623768086.a] [A001835, A001835.P17952656133348368422.a, A077234, A077234.P12622536269084861417.a]

end A055845

/-! ## A055845.P10782495954093491996

`A054485(n)-A106707(n)`
-/

namespace A055845.P10782495954093491996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054485 n - A106707 n

end

end A055845.P10782495954093491996

namespace A055845

/-- `A054485(n)-A106707(n)` -/
def P10782495954093491996.Spec : Prop :=
  ∀ n, P10782495954093491996.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10782495954093491996.correct : P10782495954093491996.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P10782495954093491996.a, A055845.P16576345818623768086.a] [A054485, A054485.P7681277805820408975.a, A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A055845

/-! ## A055845.P12579689666655332117

`A231896(n)+A001353(n+1)`
-/

namespace A055845.P12579689666655332117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231896 n + A001353 (n + 1)

end

end A055845.P12579689666655332117

namespace A055845

/-- `A231896(n)+A001353(n+1)` -/
def P12579689666655332117.Spec : Prop :=
  ∀ n, P12579689666655332117.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12579689666655332117.correct : P12579689666655332117.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P12579689666655332117.a, A055845.P16576345818623768086.a] [A001353, A001353.P13512861713370832559.a, A231896, A231896.P4337462992292041080.a]

end A055845

/-! ## A055845.P9984665389980092641

`A231896(n)-A106707(n+1)`
-/

namespace A055845.P9984665389980092641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231896 n - A106707 (n + 1)

end

end A055845.P9984665389980092641

namespace A055845

/-- `A231896(n)-A106707(n+1)` -/
def P9984665389980092641.Spec : Prop :=
  ∀ n, P9984665389980092641.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9984665389980092641.correct : P9984665389980092641.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P9984665389980092641.a, A055845.P16576345818623768086.a] [A106707, A106707.P467990136795639028.a, A231896, A231896.P4337462992292041080.a, A001353, A001353.P13512861713370832559.a]

end A055845

/-! ## A055845.P7420623201229805860

`A079935(n+2)-A144720(n)`
-/

namespace A055845.P7420623201229805860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079935 (n + 2) - A144720 n

end

end A055845.P7420623201229805860

namespace A055845

/-- `A079935(n+2)-A144720(n)` -/
def P7420623201229805860.Spec : Prop :=
  ∀ n, P7420623201229805860.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7420623201229805860.correct : P7420623201229805860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P7420623201229805860.a, A055845.P16576345818623768086.a] [A079935, A079935.P8837609554070530735.a, A144720, A144720.P16312110491340689107.a]

end A055845

/-! ## A055845.P5815772691097487571

`A001075(n)+2*A005320(n)`
-/

namespace A055845.P5815772691097487571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n + 2 * A005320 n

end

end A055845.P5815772691097487571

namespace A055845

/-- `A001075(n)+2*A005320(n)` -/
def P5815772691097487571.Spec : Prop :=
  ∀ n, P5815772691097487571.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5815772691097487571.correct : P5815772691097487571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P5815772691097487571.a, A055845.P16576345818623768086.a] [A001075, A001075.P11337327749206570882.a, A005320, A005320.P13982231631067851633.a]

end A055845

/-! ## A055845.P7941180189218074083

`A054491(n)+2*A001353(n)`
-/

namespace A055845.P7941180189218074083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054491 n + 2 * A001353 n

end

end A055845.P7941180189218074083

namespace A055845

/-- `A054491(n)+2*A001353(n)` -/
def P7941180189218074083.Spec : Prop :=
  ∀ n, P7941180189218074083.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7941180189218074083.correct : P7941180189218074083.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P7941180189218074083.a, A055845.P16576345818623768086.a] [A001353, A001353.P13512861713370832559.a, A054491, A054491.P5284808898361570194.a]

end A055845

/-! ## A055845.P14574067776180418497

`2*A001834(n)-A001075(n)`
-/

namespace A055845.P14574067776180418497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001834 n - A001075 n

end

end A055845.P14574067776180418497

namespace A055845

/-- `2*A001834(n)-A001075(n)` -/
def P14574067776180418497.Spec : Prop :=
  ∀ n, P14574067776180418497.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14574067776180418497.correct : P14574067776180418497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P14574067776180418497.a, A055845.P16576345818623768086.a] [A001075, A001075.P11337327749206570882.a, A001834, A001834.P9583742377851660408.a]

end A055845

/-! ## A055845.P6765042288350362131

`A001834(n)+3*A001353(n)`
-/

namespace A055845.P6765042288350362131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n + 3 * A001353 n

end

end A055845.P6765042288350362131

namespace A055845

/-- `A001834(n)+3*A001353(n)` -/
def P6765042288350362131.Spec : Prop :=
  ∀ n, P6765042288350362131.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6765042288350362131.correct : P6765042288350362131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P6765042288350362131.a, A055845.P16576345818623768086.a] [A001353, A001353.P13512861713370832559.a, A001834, A001834.P9583742377851660408.a]

end A055845

/-! ## A055845.P12984840605272366280

`A054491(n)-2*A106707(n)`
-/

namespace A055845.P12984840605272366280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054491 n - 2 * A106707 n

end

end A055845.P12984840605272366280

namespace A055845

/-- `A054491(n)-2*A106707(n)` -/
def P12984840605272366280.Spec : Prop :=
  ∀ n, P12984840605272366280.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12984840605272366280.correct : P12984840605272366280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P12984840605272366280.a, A055845.P16576345818623768086.a] [A054491, A054491.P5284808898361570194.a, A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A055845

/-! ## A055845.P15589385553360009079

`A005320(n)+A002531(2*n+1)`
-/

namespace A055845.P15589385553360009079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005320 n + A002531 (2 * n + 1)

end

end A055845.P15589385553360009079

namespace A055845

/-- `A005320(n)+A002531(2*n+1)` -/
def P15589385553360009079.Spec : Prop :=
  ∀ n, P15589385553360009079.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15589385553360009079.correct : P15589385553360009079.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P15589385553360009079.a, A055845.P16576345818623768086.a] [A002531, A002531.P4762918667796212619.a, A005320, A005320.P13982231631067851633.a]

end A055845

/-! ## A055845.P977692358735498024

`A077234(n)-A122573(2*(n+1))`
-/

namespace A055845.P977692358735498024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077234 n - A122573 (2 * (n + 1))

end

end A055845.P977692358735498024

namespace A055845

/-- `A077234(n)-A122573(2*(n+1))` -/
def P977692358735498024.Spec : Prop :=
  ∀ n, P977692358735498024.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P977692358735498024.correct : P977692358735498024.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P977692358735498024.a, A055845.P16576345818623768086.a] [A077234, A077234.P12622536269084861417.a, A122573, A122573.P15973186930101598619.a]

end A055845

/-! ## A055845.P12465398217857795938

`A321119(2*n+1)-A001075(n)`
-/

namespace A055845.P12465398217857795938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321119 (2 * n + 1) - A001075 n

end

end A055845.P12465398217857795938

namespace A055845

/-- `A321119(2*n+1)-A001075(n)` -/
def P12465398217857795938.Spec : Prop :=
  ∀ n, P12465398217857795938.a n = A055845 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12465398217857795938.correct : P12465398217857795938.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055845] [A055845.P12465398217857795938.a, A055845.P16576345818623768086.a] [A001075, A001075.P11337327749206570882.a, A321119, A321119.P4966666294206585193.a]

end A055845

/-!
# A055846: a(n) = 25*6^(n-2), with a(0)=1 and a(1)=4.

The programs for A055846, the canonical program `A055846.P6509116479688583169` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055846 has offset 0).

The definition of A055846 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055846.P6367923322539377481

`ogf((1-2x+x^2)/(1-6x))`
-/

namespace A055846.P6367923322539377481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -6] n

end

end A055846.P6367923322539377481

namespace A055846

/-- `ogf((1-2x+x^2)/(1-6x))` -/
def P6367923322539377481.Spec : Prop :=
  ∀ n, P6367923322539377481.a n = A055846 n

/-- Found by the tactic `generating_function`. -/
theorem P6367923322539377481.correct : P6367923322539377481.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055846, Nat.add_sub_cancel, A055846.P6367923322539377481.a, A055846.P6509116479688583169.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055846

/-! ## A055846.P6509116479688583169

`6*a(n-1)` with `a(0)=1, a(1)=4, a(2)=25`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055846

/-- `6*a(n-1)` -/
def P6509116479688583169.Spec : Prop :=
  ∀ n, (P6509116479688583169.a n : ℤ) = A055846 n

theorem P6509116479688583169.correct : P6509116479688583169.Spec := by
  intro n
  simp only [A055846]

end A055846

/-! ## A055846.P12906188542122390644

`∑{#}[n, A201780(C(n+1, 2)+#)*4^#]`
-/

namespace A055846.P12906188542122390644
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A201780 (Nat.choose (n + 1) 2 + k) * (4 ^ k : ℤ)

end

end A055846.P12906188542122390644

namespace A055846

/-- `∑{#}[n, A201780(C(n+1, 2)+#)*4^#]` -/
def P12906188542122390644.Spec : Prop :=
  ∀ n, P12906188542122390644.a n = A055846 n

end A055846

/-! ## A055846.P9272030490746584918

`record[6*T(n-1,k)]` with `a(0)=1, a(1)=4, a(2)=25`
-/

namespace A055846.P9272030490746584918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 25] fun n f1 =>
  6 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055846.P9272030490746584918

namespace A055846

/-- `record[6*T(n-1,k)]` -/
def P9272030490746584918.Spec : Prop :=
  ∀ n, (P9272030490746584918.a n : ℤ) = A055846 n

end A055846

/-! ## A055846.P9375475720345031887

`Δ[Δ[floor(6^(n-2))]]`
-/

namespace A055846.P9375475720345031887
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(6 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055846.P9375475720345031887

namespace A055846

/-- `Δ[Δ[floor(6^(n-2))]]` -/
def P9375475720345031887.Spec : Prop :=
  ∀ n, P9375475720345031887.a n = A055846 n

end A055846

/-!
# A055847: a(n) = 49*8^(n-2) if n>=2; a(0)=1, a(1)=6.

The programs for A055847, the canonical program `A055847.P7468228781556491487` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055847 has offset 0).

The definition of A055847 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055847.P2871021629172510150

`ogf((1-2x+x^2)/(1-8x))`
-/

namespace A055847.P2871021629172510150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -8] n

end

end A055847.P2871021629172510150

namespace A055847

/-- `ogf((1-2x+x^2)/(1-8x))` -/
def P2871021629172510150.Spec : Prop :=
  ∀ n, P2871021629172510150.a n = A055847 n

/-- Found by the tactic `generating_function`. -/
theorem P2871021629172510150.correct : P2871021629172510150.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055847, Nat.add_sub_cancel, A055847.P2871021629172510150.a, A055847.P7468228781556491487.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A055847

/-! ## A055847.P7468228781556491487

`8*a(n-1)` with `a(0)=1, a(1)=6, a(2)=49`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055847

/-- `8*a(n-1)` -/
def P7468228781556491487.Spec : Prop :=
  ∀ n, (P7468228781556491487.a n : ℤ) = A055847 n

theorem P7468228781556491487.correct : P7468228781556491487.Spec := by
  intro n
  simp only [A055847]

end A055847

/-! ## A055847.P6815962243711523915

`∑{#}[n, A201780(C(n+1, 2)+#)*6^#]`
-/

namespace A055847.P6815962243711523915
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A201780 (Nat.choose (n + 1) 2 + k) * (6 ^ k : ℤ)

end

end A055847.P6815962243711523915

namespace A055847

/-- `∑{#}[n, A201780(C(n+1, 2)+#)*6^#]` -/
def P6815962243711523915.Spec : Prop :=
  ∀ n, P6815962243711523915.a n = A055847 n

end A055847

/-! ## A055847.P1119366195263660516

`Δ[Δ[floor(8^(n-2))]]`
-/

namespace A055847.P1119366195263660516
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(8 : ℚ) ^ ((n : ℤ) - 2 : ℤ)⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055847.P1119366195263660516

namespace A055847

/-- `Δ[Δ[floor(8^(n-2))]]` -/
def P1119366195263660516.Spec : Prop :=
  ∀ n, P1119366195263660516.a n = A055847 n

end A055847

/-! ## A055847.P10668861768421146629

`a(n-1)/(1/2)^3` with `a(0)=1, a(1)=6, a(2)=49`
-/

namespace A055847.P10668861768421146629
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 6, 49] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 3

end

end A055847.P10668861768421146629

namespace A055847

/-- `a(n-1)/(1/2)^3` -/
def P10668861768421146629.Spec : Prop :=
  ∀ n, P10668861768421146629.a n = (A055847 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10668861768421146629.correct : P10668861768421146629.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055847] [A055847.P10668861768421146629.a, A055847.P7468228781556491487.a] []

end A055847

/-! ## A055847.P7266369021938830609

`∑[A365062(n+1)]*A365062(2*n)`
-/

namespace A055847.P7266369021938830609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365062 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A365062 (2 * n)

end

end A055847.P7266369021938830609

namespace A055847

/-- `∑[A365062(n+1)]*A365062(2*n)` -/
def P7266369021938830609.Spec : Prop :=
  ∀ n, P7266369021938830609.a n = A055847 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7266369021938830609.correct : P7266369021938830609.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055847] [A055847.P7266369021938830609.f1, A055847.P7266369021938830609.a, A055847.P7468228781556491487.a] [A365062, A365062.P8489107577493160946.a]

end A055847

/-! ## A055847.P6745553657666485964

`round(Δ[A055274(n)/8])`
-/

namespace A055847.P6745553657666485964
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055274 n : ℚ) / 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (f1 (n + 1) - f1 n)

end

end A055847.P6745553657666485964

namespace A055847

/-- `round(Δ[A055274(n)/8])` -/
def P6745553657666485964.Spec : Prop :=
  ∀ n, P6745553657666485964.a n = A055847 n

end A055847

/-!
# A055848: Expansion of (1+5*x)/(1-x)^10.

The programs for A055848, the canonical program `A055848.P7626584214704576524` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055848 has offset 0).

The definition of A055848 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+5x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` (program `A055848.P7626584214704576524`, by `A055848.P7626584214704576524.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055848.P10662965797777263582

`(2*n+3)*C(n+8, 8)/3`
-/

namespace A055848.P10662965797777263582
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n + 3) * Nat.choose (n + 8) 8 : ℚ) / 3

end

end A055848.P10662965797777263582

namespace A055848

/-- `(2*n+3)*C(n+8, 8)/3` -/
def P10662965797777263582.Spec : Prop :=
  ∀ n, P10662965797777263582.a n = (A055848 n : ℚ)

end A055848

/-! ## A055848.P7626584214704576524

`ogf((1+5x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055848

/-- `ogf((1+5x)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P7626584214704576524.Spec : Prop :=
  ∀ n, P7626584214704576524.a n = A055848 n

theorem P7626584214704576524.correct : P7626584214704576524.Spec := by
  intro n
  simp only [A055848]

end A055848

/-! ## A055848.P17890021124380122455

`∑[∑[∑[(n+1)*C(n+5, 5)]]]`
-/

namespace A055848.P17890021124380122455
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 5) 5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055848.P17890021124380122455

namespace A055848

/-- `∑[∑[∑[(n+1)*C(n+5, 5)]]]` -/
def P17890021124380122455.Spec : Prop :=
  ∀ n, (P17890021124380122455.a n : ℤ) = A055848 n

end A055848

/-! ## A055848.P16407193230605705183

`∑[∑[∑[(n+1)*∑[∑[∑[∑[n+1]]]]]]]`
-/

namespace A055848.P16407193230605705183
noncomputable section

def f7 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f6 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f7 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f6 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (∑ j ∈ Finset.range (n + 1), f4 j)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055848.P16407193230605705183

namespace A055848

/-- `∑[∑[∑[(n+1)*∑[∑[∑[∑[n+1]]]]]]]` -/
def P16407193230605705183.Spec : Prop :=
  ∀ n, (P16407193230605705183.a n : ℤ) = A055848 n

end A055848

/-! ## A055848.P3314455586941988234

`(2*n+3)*A000581(n+8)/3`
-/

namespace A055848.P3314455586941988234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n + 3 : ℚ) * ((A000581 (n + 8) : ℚ) / 3)

end

end A055848.P3314455586941988234

namespace A055848

/-- `(2*n+3)*A000581(n+8)/3` -/
def P3314455586941988234.Spec : Prop :=
  ∀ n, P3314455586941988234.a n = (A055848 n : ℚ)

end A055848

/-! ## A055848.P2823076572629004949

`2*A055844(n)-A055843(n)`
-/

namespace A055848.P2823076572629004949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055844 n - A055843 n

end

end A055848.P2823076572629004949

namespace A055848

/-- `2*A055844(n)-A055843(n)` -/
def P2823076572629004949.Spec : Prop :=
  ∀ n, P2823076572629004949.a n = A055848 n

end A055848

/-! ## A055848.P6679526134090838208

`2*A053310(n)-A000581(n+8)`
-/

namespace A055848.P6679526134090838208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A053310 n - A000581 (n + 8)

end

end A055848.P6679526134090838208

namespace A055848

/-- `2*A053310(n)-A000581(n+8)` -/
def P6679526134090838208.Spec : Prop :=
  ∀ n, P6679526134090838208.a n = A055848 n

end A055848

/-! ## A055848.P12016994206943161972

`A096956(A056000(n+6))`
-/

namespace A055848.P12016994206943161972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096956 (A056000 (n + 6)).toNat

end

end A055848.P12016994206943161972

namespace A055848

/-- `A096956(A056000(n+6))` -/
def P12016994206943161972.Spec : Prop :=
  ∀ n, P12016994206943161972.a n = A055848 n

end A055848

/-!
# A055849: a(n) = 3*a(n-1) - a(n-2) with a(0)=1, a(1)=9.

The programs for A055849, the canonical program `A055849.P9206024204874854685` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055849 has offset 0).

The definition of A055849 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-a(n-2)` (program `A055849.P9206024204874854685`, by `A055849.P9206024204874854685.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055849.P15535472315021094428

`ogf((1+6x)/(1-3x+x^2))`
-/

namespace A055849.P15535472315021094428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6] [1, -3, 1] n

end

end A055849.P15535472315021094428

namespace A055849

/-- `ogf((1+6x)/(1-3x+x^2))` -/
def P15535472315021094428.Spec : Prop :=
  ∀ n, P15535472315021094428.a n = A055849 n

/-- Found by the tactic `generating_function`. -/
theorem P15535472315021094428.correct : P15535472315021094428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055849, Nat.add_sub_cancel, A055849.P15535472315021094428.a, A055849.P9206024204874854685.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A055849

/-! ## A055849.P9206024204874854685

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=9`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055849

/-- `3*a(n-1)-a(n-2)` -/
def P9206024204874854685.Spec : Prop :=
  ∀ n, P9206024204874854685.a n = A055849 n

theorem P9206024204874854685.correct : P9206024204874854685.Spec := by
  intro n
  simp only [A055849]

end A055849

/-! ## A055849.P8675958997485883716

`A000045(2*n+2)+6*A000045(2*n)`
-/

namespace A055849.P8675958997485883716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 2) + 6 * A000045 (2 * n)

end

end A055849.P8675958997485883716

namespace A055849

/-- `A000045(2*n+2)+6*A000045(2*n)` -/
def P8675958997485883716.Spec : Prop :=
  ∀ n, P8675958997485883716.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8675958997485883716.correct : P8675958997485883716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P8675958997485883716.a, A055849.P9206024204874854685.a] [A000045, A000045.P11838749114346432762.a]

end A055849

/-! ## A055849.P14270366887412990516

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=-7, a(2)=1`
-/

namespace A055849.P14270366887412990516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -7, 1] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055849.P14270366887412990516

namespace A055849

/-- `record[a(n-2)-a(n-1)]` -/
def P14270366887412990516.Spec : Prop :=
  ∀ n, P14270366887412990516.a n = A055849 n

end A055849

/-! ## A055849.P4392336500508079675

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=9`
-/

namespace A055849.P4392336500508079675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 9] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A055849.P4392336500508079675

namespace A055849

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P4392336500508079675.Spec : Prop :=
  ∀ n, P4392336500508079675.a n = A055849 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4392336500508079675.correct : P4392336500508079675.Spec := by
  intro n
  simp only [A055849, Nat.add_sub_cancel, A055849.P4392336500508079675.a, A055849.P9206024204874854685.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055849

/-! ## A055849.P624020365677788994

`A022098(2*n)`
-/

namespace A055849.P624020365677788994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022098 (2 * n)

end

end A055849.P624020365677788994

namespace A055849

/-- `A022098(2*n)` -/
def P624020365677788994.Spec : Prop :=
  ∀ n, P624020365677788994.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P624020365677788994.correct : P624020365677788994.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P624020365677788994.a, A055849.P9206024204874854685.a] [A022098, A022098.P1510917254586767225.a]

end A055849

/-! ## A055849.P18376823531739488898

`A022312(2*n)+1`
-/

namespace A055849.P18376823531739488898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022312 (2 * n) + 1

end

end A055849.P18376823531739488898

namespace A055849

/-- `A022312(2*n)+1` -/
def P18376823531739488898.Spec : Prop :=
  ∀ n, P18376823531739488898.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18376823531739488898.correct : P18376823531739488898.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P18376823531739488898.a, A055849.P9206024204874854685.a] [A022312, A022312.P1500921371825493792.a]

end A055849

/-! ## A055849.P6565194889384646512

`A022370(2*n)/2`
-/

namespace A055849.P6565194889384646512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022370 (2 * n) : ℚ) / 2

end

end A055849.P6565194889384646512

namespace A055849

/-- `A022370(2*n)/2` -/
def P6565194889384646512.Spec : Prop :=
  ∀ n, P6565194889384646512.a n = (A055849 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6565194889384646512.correct : P6565194889384646512.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P6565194889384646512.a, A055849.P9206024204874854685.a] [A022370, A022370.P10782743781689353041.a, A022098, A022098.P1510917254586767225.a]

end A055849

/-! ## A055849.P13790097879248721309

`A055273(n)+A001906(n)`
-/

namespace A055849.P13790097879248721309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055273 n + A001906 n

end

end A055849.P13790097879248721309

namespace A055849

/-- `A055273(n)+A001906(n)` -/
def P13790097879248721309.Spec : Prop :=
  ∀ n, P13790097879248721309.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13790097879248721309.correct : P13790097879248721309.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P13790097879248721309.a, A055849.P9206024204874854685.a] [A001906, A001906.P15149022156944616941.a, A055273, A055273.P13873923246246996682.a]

end A055849

/-! ## A055849.P12020822208695655018

`A055850(n)-A001906(n)`
-/

namespace A055849.P12020822208695655018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055850 n - A001906 n

end

end A055849.P12020822208695655018

namespace A055849

/-- `A055850(n)-A001906(n)` -/
def P12020822208695655018.Spec : Prop :=
  ∀ n, P12020822208695655018.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12020822208695655018.correct : P12020822208695655018.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P12020822208695655018.a, A055849.P9206024204874854685.a] [A001906, A001906.P15149022156944616941.a, A055850, A055850.P7822503836280289901.a]

end A055849

/-! ## A055849.P15494957356158813895

`A201157(n+1)+A002878(n)`
-/

namespace A055849.P15494957356158813895
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201157 (n + 1) + A002878 n

end

end A055849.P15494957356158813895

namespace A055849

/-- `A201157(n+1)+A002878(n)` -/
def P15494957356158813895.Spec : Prop :=
  ∀ n, P15494957356158813895.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15494957356158813895.correct : P15494957356158813895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P15494957356158813895.a, A055849.P9206024204874854685.a] [A002878, A002878.P5799880328717481799.a, A201157, A201157.P16464963827805204860.a]

end A055849

/-! ## A055849.P6802371726808382169

`A055273(n)+A000045(2*n)`
-/

namespace A055849.P6802371726808382169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055273 n + A000045 (2 * n)

end

end A055849.P6802371726808382169

namespace A055849

/-- `A055273(n)+A000045(2*n)` -/
def P6802371726808382169.Spec : Prop :=
  ∀ n, P6802371726808382169.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6802371726808382169.correct : P6802371726808382169.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P6802371726808382169.a, A055849.P9206024204874854685.a] [A000045, A000045.P11838749114346432762.a, A055273, A055273.P13873923246246996682.a]

end A055849

/-! ## A055849.P14926446870017769806

`A055267(n)+2*A001906(n)`
-/

namespace A055849.P14926446870017769806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055267 n + 2 * A001906 n

end

end A055849.P14926446870017769806

namespace A055849

/-- `A055267(n)+2*A001906(n)` -/
def P14926446870017769806.Spec : Prop :=
  ∀ n, P14926446870017769806.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14926446870017769806.correct : P14926446870017769806.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P14926446870017769806.a, A055849.P9206024204874854685.a] [A001906, A001906.P15149022156944616941.a, A055267, A055267.P8018522581386044527.a]

end A055849

/-! ## A055849.P12751814156927963080

`A097136(n)+A022309(2*n)`
-/

namespace A055849.P12751814156927963080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097136 n + A022309 (2 * n)

end

end A055849.P12751814156927963080

namespace A055849

/-- `A097136(n)+A022309(2*n)` -/
def P12751814156927963080.Spec : Prop :=
  ∀ n, P12751814156927963080.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12751814156927963080.correct : P12751814156927963080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P12751814156927963080.a, A055849.P9206024204874854685.a] [A022309, A022309.P16069793036239963023.a, A097136, A097136.P11289545139189861540.a, A000045, A000045.P11838749114346432762.a]

end A055849

/-! ## A055849.P16129299200316337365

`A203976(2*n)+A002878(n)`
-/

namespace A055849.P16129299200316337365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203976 (2 * n) + A002878 n

end

end A055849.P16129299200316337365

namespace A055849

/-- `A203976(2*n)+A002878(n)` -/
def P16129299200316337365.Spec : Prop :=
  ∀ n, P16129299200316337365.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16129299200316337365.correct : P16129299200316337365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P16129299200316337365.a, A055849.P9206024204874854685.a] [A002878, A002878.P5799880328717481799.a, A203976, A203976.P1281983472835691840.a]

end A055849

/-! ## A055849.P3031155723100417904

`A055850(n)-A000045(2*n)`
-/

namespace A055849.P3031155723100417904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055850 n - A000045 (2 * n)

end

end A055849.P3031155723100417904

namespace A055849

/-- `A055850(n)-A000045(2*n)` -/
def P3031155723100417904.Spec : Prop :=
  ∀ n, P3031155723100417904.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3031155723100417904.correct : P3031155723100417904.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P3031155723100417904.a, A055849.P9206024204874854685.a] [A000045, A000045.P11838749114346432762.a, A055850, A055850.P7822503836280289901.a]

end A055849

/-! ## A055849.P1507019200793372854

`2*A054486(n)-A001519(n)`
-/

namespace A055849.P1507019200793372854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A054486 n - A001519 n

end

end A055849.P1507019200793372854

namespace A055849

/-- `2*A054486(n)-A001519(n)` -/
def P1507019200793372854.Spec : Prop :=
  ∀ n, P1507019200793372854.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1507019200793372854.correct : P1507019200793372854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P1507019200793372854.a, A055849.P9206024204874854685.a] [A001519, A001519.P3024448327137573148.a, A054486, A054486.P3700426217166027429.a]

end A055849

/-! ## A055849.P1756672537145655340

`A056123(n)-2*A001906(n)`
-/

namespace A055849.P1756672537145655340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056123 n - 2 * A001906 n

end

end A055849.P1756672537145655340

namespace A055849

/-- `A056123(n)-2*A001906(n)` -/
def P1756672537145655340.Spec : Prop :=
  ∀ n, P1756672537145655340.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1756672537145655340.correct : P1756672537145655340.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P1756672537145655340.a, A055849.P9206024204874854685.a] [A001906, A001906.P15149022156944616941.a, A056123, A056123.P331084418412359786.a]

end A055849

/-! ## A055849.P4823974231406071642

`A192908(n+1)+A022310(2*n)`
-/

namespace A055849.P4823974231406071642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192908 (n + 1) + A022310 (2 * n)

end

end A055849.P4823974231406071642

namespace A055849

/-- `A192908(n+1)+A022310(2*n)` -/
def P4823974231406071642.Spec : Prop :=
  ∀ n, P4823974231406071642.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4823974231406071642.correct : P4823974231406071642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P4823974231406071642.a, A055849.P9206024204874854685.a] [A022310, A022310.P13553319970620797841.a, A192908, A192908.P4007311795250061469.a]

end A055849

/-! ## A055849.P17862789860075361231

`A022114(2*n)-A001519(n+1)`
-/

namespace A055849.P17862789860075361231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 (2 * n) - A001519 (n + 1)

end

end A055849.P17862789860075361231

namespace A055849

/-- `A022114(2*n)-A001519(n+1)` -/
def P17862789860075361231.Spec : Prop :=
  ∀ n, P17862789860075361231.a n = A055849 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17862789860075361231.correct : P17862789860075361231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055849] [A055849.P17862789860075361231.a, A055849.P9206024204874854685.a] [A001519, A001519.P3024448327137573148.a, A022114, A022114.P15720088611097492502.a]

end A055849

/-!
# A055850: a(n) = 3*a(n-1) - a(n-2) with a(0)=1, a(1)=10.

The programs for A055850, the canonical program `A055850.P7822503836280289901` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055850 has offset 0).

The definition of A055850 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-a(n-2)` (program `A055850.P7822503836280289901`, by `A055850.P7822503836280289901.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055850.P10205055823132778973

`ogf((1+7x)/(1-3x+x^2))`
-/

namespace A055850.P10205055823132778973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7] [1, -3, 1] n

end

end A055850.P10205055823132778973

namespace A055850

/-- `ogf((1+7x)/(1-3x+x^2))` -/
def P10205055823132778973.Spec : Prop :=
  ∀ n, P10205055823132778973.a n = A055850 n

/-- Found by the tactic `generating_function`. -/
theorem P10205055823132778973.correct : P10205055823132778973.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055850, Nat.add_sub_cancel, A055850.P10205055823132778973.a, A055850.P7822503836280289901.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A055850

/-! ## A055850.P7822503836280289901

`3*a(n-1)-a(n-2)` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055850

/-- `3*a(n-1)-a(n-2)` -/
def P7822503836280289901.Spec : Prop :=
  ∀ n, P7822503836280289901.a n = A055850 n

theorem P7822503836280289901.correct : P7822503836280289901.Spec := by
  intro n
  simp only [A055850]

end A055850

/-! ## A055850.P2963056791448259669

`A000032(2*n+1)+6*A000045(2*n)`
-/

namespace A055850.P2963056791448259669
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (2 * n + 1) + 6 * A000045 (2 * n)

end

end A055850.P2963056791448259669

namespace A055850

/-- `A000032(2*n+1)+6*A000045(2*n)` -/
def P2963056791448259669.Spec : Prop :=
  ∀ n, P2963056791448259669.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2963056791448259669.correct : P2963056791448259669.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P2963056791448259669.a, A055850.P7822503836280289901.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A055850

/-! ## A055850.P17842655280916536522

`A000045(2*n+2)+7*A000045(2*n)`
-/

namespace A055850.P17842655280916536522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n + 2) + 7 * A000045 (2 * n)

end

end A055850.P17842655280916536522

namespace A055850

/-- `A000045(2*n+2)+7*A000045(2*n)` -/
def P17842655280916536522.Spec : Prop :=
  ∀ n, P17842655280916536522.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17842655280916536522.correct : P17842655280916536522.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P17842655280916536522.a, A055850.P7822503836280289901.a] [A000045, A000045.P11838749114346432762.a]

end A055850

/-! ## A055850.P6807065304751751154

`record[a(n-2)-a(n-1)]` with `a(0)=1, a(1)=-9`
-/

namespace A055850.P6807065304751751154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -9] fun n f1 =>
  f1 (n - 2) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055850.P6807065304751751154

namespace A055850

/-- `record[a(n-2)-a(n-1)]` -/
def P6807065304751751154.Spec : Prop :=
  ∀ n, P6807065304751751154.a n = A055850 n

end A055850

/-! ## A055850.P3169056401015393511

`lcm(3, a(n-1))-a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A055850.P3169056401015393511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - a (n - 2)

end

end A055850.P3169056401015393511

namespace A055850

/-- `lcm(3, a(n-1))-a(n-2)` -/
def P3169056401015393511.Spec : Prop :=
  ∀ n, P3169056401015393511.a n = A055850 n

end A055850

/-! ## A055850.P12454013992039623410

`a(n-1)+a(n-1)+a(n-1)-a(n-2)` with `a(0)=1, a(1)=10`
-/

namespace A055850.P12454013992039623410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - a (n - 2)))

end

end A055850.P12454013992039623410

namespace A055850

/-- `a(n-1)+a(n-1)+a(n-1)-a(n-2)` -/
def P12454013992039623410.Spec : Prop :=
  ∀ n, P12454013992039623410.a n = A055850 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12454013992039623410.correct : P12454013992039623410.Spec := by
  intro n
  simp only [A055850, Nat.add_sub_cancel, A055850.P12454013992039623410.a, A055850.P7822503836280289901.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055850

/-! ## A055850.P16551068024702211001

`a(n-1)-(a(n-2)-a(n-1)-a(n-1))` with `a(0)=1, a(1)=10`
-/

namespace A055850.P16551068024702211001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 10] fun n a =>
  a (n - 1) - (a (n - 2) - a (n - 1) - a (n - 1))

end

end A055850.P16551068024702211001

namespace A055850

/-- `a(n-1)-(a(n-2)-a(n-1)-a(n-1))` -/
def P16551068024702211001.Spec : Prop :=
  ∀ n, P16551068024702211001.a n = A055850 n

/-- Found by the tactic `unfold_ring`. -/
theorem P16551068024702211001.correct : P16551068024702211001.Spec := by
  intro n
  simp only [A055850, Nat.add_sub_cancel, A055850.P16551068024702211001.a, A055850.P7822503836280289901.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055850

/-! ## A055850.P12930685777902496040

`A022099(2*n)`
-/

namespace A055850.P12930685777902496040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022099 (2 * n)

end

end A055850.P12930685777902496040

namespace A055850

/-- `A022099(2*n)` -/
def P12930685777902496040.Spec : Prop :=
  ∀ n, P12930685777902496040.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12930685777902496040.correct : P12930685777902496040.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P12930685777902496040.a, A055850.P7822503836280289901.a] [A022099, A022099.P12234569651380880048.a]

end A055850

/-! ## A055850.P16548208765671512476

`A022313(2*n)+1`
-/

namespace A055850.P16548208765671512476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022313 (2 * n) + 1

end

end A055850.P16548208765671512476

namespace A055850

/-- `A022313(2*n)+1` -/
def P16548208765671512476.Spec : Prop :=
  ∀ n, P16548208765671512476.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16548208765671512476.correct : P16548208765671512476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P16548208765671512476.a, A055850.P7822503836280289901.a] [A022313, A022313.P12092447351323080129.a]

end A055850

/-! ## A055850.P4184942549540305808

`A022371(2*n)/2`
-/

namespace A055850.P4184942549540305808
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022371 (2 * n) : ℚ) / 2

end

end A055850.P4184942549540305808

namespace A055850

/-- `A022371(2*n)/2` -/
def P4184942549540305808.Spec : Prop :=
  ∀ n, P4184942549540305808.a n = (A055850 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4184942549540305808.correct : P4184942549540305808.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P4184942549540305808.a, A055850.P7822503836280289901.a] [A022371, A022371.P497849754708652778.a, A022099, A022099.P12234569651380880048.a]

end A055850

/-! ## A055850.P4654817320058010578

`A055849(n)+A001906(n)`
-/

namespace A055850.P4654817320058010578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055849 n + A001906 n

end

end A055850.P4654817320058010578

namespace A055850

/-- `A055849(n)+A001906(n)` -/
def P4654817320058010578.Spec : Prop :=
  ∀ n, P4654817320058010578.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4654817320058010578.correct : P4654817320058010578.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P4654817320058010578.a, A055850.P7822503836280289901.a] [A001906, A001906.P15149022156944616941.a, A055849, A055849.P9206024204874854685.a]

end A055850

/-! ## A055850.P15402716642976314666

`A056123(n)-A001906(n)`
-/

namespace A055850.P15402716642976314666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056123 n - A001906 n

end

end A055850.P15402716642976314666

namespace A055850

/-- `A056123(n)-A001906(n)` -/
def P15402716642976314666.Spec : Prop :=
  ∀ n, P15402716642976314666.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15402716642976314666.correct : P15402716642976314666.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P15402716642976314666.a, A055850.P7822503836280289901.a] [A001906, A001906.P15149022156944616941.a, A056123, A056123.P331084418412359786.a]

end A055850

/-! ## A055850.P7183578306728899455

`A201157(n+1)+A054486(n)`
-/

namespace A055850.P7183578306728899455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201157 (n + 1) + A054486 n

end

end A055850.P7183578306728899455

namespace A055850

/-- `A201157(n+1)+A054486(n)` -/
def P7183578306728899455.Spec : Prop :=
  ∀ n, P7183578306728899455.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7183578306728899455.correct : P7183578306728899455.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P7183578306728899455.a, A055850.P7822503836280289901.a] [A054486, A054486.P3700426217166027429.a, A201157, A201157.P16464963827805204860.a]

end A055850

/-! ## A055850.P3809215916868728235

`A055849(n)+A000045(2*n)`
-/

namespace A055850.P3809215916868728235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055849 n + A000045 (2 * n)

end

end A055850.P3809215916868728235

namespace A055850

/-- `A055849(n)+A000045(2*n)` -/
def P3809215916868728235.Spec : Prop :=
  ∀ n, P3809215916868728235.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3809215916868728235.correct : P3809215916868728235.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P3809215916868728235.a, A055850.P7822503836280289901.a] [A000045, A000045.P11838749114346432762.a, A055849, A055849.P9206024204874854685.a]

end A055850

/-! ## A055850.P11196886912515252520

`A055273(n)+2*A001906(n)`
-/

namespace A055850.P11196886912515252520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055273 n + 2 * A001906 n

end

end A055850.P11196886912515252520

namespace A055850

/-- `A055273(n)+2*A001906(n)` -/
def P11196886912515252520.Spec : Prop :=
  ∀ n, P11196886912515252520.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11196886912515252520.correct : P11196886912515252520.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P11196886912515252520.a, A055850.P7822503836280289901.a] [A001906, A001906.P15149022156944616941.a, A055273, A055273.P13873923246246996682.a]

end A055850

/-! ## A055850.P12461674639134375926

`A097136(n)+A022310(2*n)`
-/

namespace A055850.P12461674639134375926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097136 n + A022310 (2 * n)

end

end A055850.P12461674639134375926

namespace A055850

/-- `A097136(n)+A022310(2*n)` -/
def P12461674639134375926.Spec : Prop :=
  ∀ n, P12461674639134375926.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12461674639134375926.correct : P12461674639134375926.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P12461674639134375926.a, A055850.P7822503836280289901.a] [A022310, A022310.P13553319970620797841.a, A097136, A097136.P11289545139189861540.a, A000045, A000045.P11838749114346432762.a]

end A055850

/-! ## A055850.P7523000051340652098

`A022114(2*n)-A001519(n)`
-/

namespace A055850.P7523000051340652098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022114 (2 * n) - A001519 n

end

end A055850.P7523000051340652098

namespace A055850

/-- `A022114(2*n)-A001519(n)` -/
def P7523000051340652098.Spec : Prop :=
  ∀ n, P7523000051340652098.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7523000051340652098.correct : P7523000051340652098.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P7523000051340652098.a, A055850.P7822503836280289901.a] [A001519, A001519.P3024448327137573148.a, A022114, A022114.P15720088611097492502.a]

end A055850

/-! ## A055850.P3304742951493150344

`A022124(2*n)-A025169(n)`
-/

namespace A055850.P3304742951493150344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022124 (2 * n) - A025169 n

end

end A055850.P3304742951493150344

namespace A055850

/-- `A022124(2*n)-A025169(n)` -/
def P3304742951493150344.Spec : Prop :=
  ∀ n, P3304742951493150344.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3304742951493150344.correct : P3304742951493150344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P3304742951493150344.a, A055850.P7822503836280289901.a] [A022124, A022124.P8741293578488218331.a, A025169, A025169.P17253545654404444570.a, A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a]

end A055850

/-! ## A055850.P17418869375124000934

`A056123(n)-A000045(2*n)`
-/

namespace A055850.P17418869375124000934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056123 n - A000045 (2 * n)

end

end A055850.P17418869375124000934

namespace A055850

/-- `A056123(n)-A000045(2*n)` -/
def P17418869375124000934.Spec : Prop :=
  ∀ n, P17418869375124000934.a n = A055850 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17418869375124000934.correct : P17418869375124000934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055850] [A055850.P17418869375124000934.a, A055850.P7822503836280289901.a] [A000045, A000045.P11838749114346432762.a, A056123, A056123.P331084418412359786.a]

end A055850

/-!
# A055851: a(n) and floor(a(n)/6) are both squares; i.e., squares that remain squares when written in base 6 and last digit is removed.

The programs for A055851, the canonical program `A055851.P9279442280682401618` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055851 has offset 1).

The definition of A055851 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055851.P9279442280682401618

`A204518(n+1)²`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055851

/-- `A204518(n+1)²` -/
def P9279442280682401618.Spec : Prop :=
  ∀ n, P9279442280682401618.a n = A055851 (n + 1)

theorem P9279442280682401618.correct : P9279442280682401618.Spec := by
  intro n
  simp only [A055851, Nat.add_sub_cancel]

end A055851

/-! ## A055851.P769664973310845334

`ogf((x+4x^2+9x^3-74x^4-296x^5-162x^6+25x^7+100x^8+9x^9)/(1-99x^3+99x^6-x^9))`
-/

namespace A055851.P769664973310845334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 9, -74, -296, -162, 25, 100, 9] [1, 0, 0, -99, 0, 0, 99, 0, 0, -1] n

end

end A055851.P769664973310845334

namespace A055851

/-- `ogf((x+4x^2+9x^3-74x^4-296x^5-162x^6+25x^7+100x^8+9x^9)/(1-99x^3+99x^6-x^9))` -/
def P769664973310845334.Spec : Prop :=
  ∀ n, P769664973310845334.a n = A055851 (n + 1)

end A055851

/-! ## A055851.P10567833131624992108

`A204518(A000027(n+1))^2`
-/

namespace A055851.P10567833131624992108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204518 (A000027 (n + 1)).toNat ^ 2

end

end A055851.P10567833131624992108

namespace A055851

/-- `A204518(A000027(n+1))^2` -/
def P10567833131624992108.Spec : Prop :=
  ∀ n, P10567833131624992108.a n = A055851 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10567833131624992108.correct : P10567833131624992108.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055851] [A055851.P10567833131624992108.a, A055851.P9279442280682401618.a] [A000027, A000027.P10331202704469894836.a, A204518, A204518.P9686896175947858475.a]

end A055851

/-! ## A055851.P18312841744811612873

`A204518(n+1)^A040000(n)!`
-/

namespace A055851.P18312841744811612873
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204518 (n + 1) ^ Nat.factorial (A040000 n).toNat

end

end A055851.P18312841744811612873

namespace A055851

/-- `A204518(n+1)^A040000(n)!` -/
def P18312841744811612873.Spec : Prop :=
  ∀ n, P18312841744811612873.a n = A055851 (n + 1)

end A055851

/-! ## A055851.P14368733064310580951

`A204518(A006370(2*(n+1)))^2`
-/

namespace A055851.P14368733064310580951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204518 (A006370 (2 * (n + 1))).toNat ^ 2

end

end A055851.P14368733064310580951

namespace A055851

/-- `A204518(A006370(2*(n+1)))^2` -/
def P14368733064310580951.Spec : Prop :=
  ∀ n, P14368733064310580951.a n = A055851 (n + 1)

end A055851

/-! ## A055851.P15438782838156780887

`A204518(n+1)^(A000038(n)+2)`
-/

namespace A055851.P15438782838156780887
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A204518 (n + 1) : ℚ) ^ (A000038 n + 2 : ℤ)

end

end A055851.P15438782838156780887

namespace A055851

/-- `A204518(n+1)^(A000038(n)+2)` -/
def P15438782838156780887.Spec : Prop :=
  ∀ n, P15438782838156780887.a n = (A055851 (n + 1) : ℚ)

end A055851

/-!
# A055852: Convolution of A055589 with A011782.

The programs for A055852, the canonical program `A055852.P12315049202673008591` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055852 has offset 0).

The definition of A055852 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055852.P12315049202673008591

`ogf((x-5x^2+10x^3-10x^4+5x^5-x^6)/(1-12x+60x^2-160x^3+240x^4-192x^5+64x^6))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055852

/-- `ogf((x-5x^2+10x^3-10x^4+5x^5-x^6)/(1-12x+60x^2-160x^3+240x^4-192x^5+64x^6))` -/
def P12315049202673008591.Spec : Prop :=
  ∀ n, P12315049202673008591.a n = A055852 n

theorem P12315049202673008591.correct : P12315049202673008591.Spec := by
  intro n
  simp only [A055852]

end A055852

/-! ## A055852.P10528364190642794885

`A169793(n)-A169792(n)`
-/

namespace A055852.P10528364190642794885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169793 n - A169792 n

end

end A055852.P10528364190642794885

namespace A055852

/-- `A169793(n)-A169792(n)` -/
def P10528364190642794885.Spec : Prop :=
  ∀ n, P10528364190642794885.a n = A055852 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10528364190642794885.correct : P10528364190642794885.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055852, Nat.add_sub_cancel, A055852.P10528364190642794885.a, A055852.P12315049202673008591.a, A169792, A169792.P12941910783712671954.a, A169793, A169793.P17565352310909537445.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1, -5, 10, -10, 5, -1] [1, -12, 60, -160, 240, -192, 64] [1] [1, -12, 60, -160, 240, -192, 64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -6, 15, -20, 15, -6, 1] [1, -12, 60, -160, 240, -192, 64] [1] [1, -12, 60, -160, 240, -192, 64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1, -5, 10, -10, 5, -1] [1, -10, 40, -80, 80, -32] [1, -2] [1, -12, 60, -160, 240, -192, 64] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055852

/-! ## A055852.P9560554807504625433

`∑[A169793(n)]-A169793(n%(n+1))`
-/

namespace A055852.P9560554807504625433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169793 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A169793 (n % (n + 1))

end

end A055852.P9560554807504625433

namespace A055852

/-- `∑[A169793(n)]-A169793(n%(n+1))` -/
def P9560554807504625433.Spec : Prop :=
  ∀ n, P9560554807504625433.a n = A055852 n

end A055852

/-! ## A055852.P2010501837732011528

`2*A055853(n)-∑[A055853(n)]`
-/

namespace A055852.P2010501837732011528
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055853 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055853 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055852.P2010501837732011528

namespace A055852

/-- `2*A055853(n)-∑[A055853(n)]` -/
def P2010501837732011528.Spec : Prop :=
  ∀ n, P2010501837732011528.a n = A055852 n

end A055852

/-! ## A055852.P17905196886432076244

`∑[A062110(A166136(n+4))]`
-/

namespace A055852.P17905196886432076244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (A166136 (n + 4)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055852.P17905196886432076244

namespace A055852

/-- `∑[A062110(A166136(n+4))]` -/
def P17905196886432076244.Spec : Prop :=
  ∀ n, P17905196886432076244.a n = A055852 n

end A055852

/-! ## A055852.P16319522350603858530

`∑[A062110(A056115(n)+21)]`
-/

namespace A055852.P16319522350603858530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (A056115 n + 21).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055852.P16319522350603858530

namespace A055852

/-- `∑[A062110(A056115(n)+21)]` -/
def P16319522350603858530.Spec : Prop :=
  ∀ n, P16319522350603858530.a n = A055852 n

end A055852

/-! ## A055852.P13671786564436047686

`∑[A062110(Δ[A264443(n)]+10)]`
-/

namespace A055852.P13671786564436047686
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (f2 (n + 1) - f2 n + 10).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055852.P13671786564436047686

namespace A055852

/-- `∑[A062110(Δ[A264443(n)]+10)]` -/
def P13671786564436047686.Spec : Prop :=
  ∀ n, P13671786564436047686.a n = A055852 n

end A055852

/-! ## A055852.P10248101709229088563

`∑[A062110(A056000(n+1)+16)]`
-/

namespace A055852.P10248101709229088563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (A056000 (n + 1) + 16).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055852.P10248101709229088563

namespace A055852

/-- `∑[A062110(A056000(n+1)+16)]` -/
def P10248101709229088563.Spec : Prop :=
  ∀ n, P10248101709229088563.a n = A055852 n

end A055852

/-! ## A055852.P10825168406146433755

`(1-A000007(n))*A106195(A155212(n)+13)`
-/

namespace A055852.P10825168406146433755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A000007 n) * A106195 (A155212 n + 13).toNat

end

end A055852.P10825168406146433755

namespace A055852

/-- `(1-A000007(n))*A106195(A155212(n)+13)` -/
def P10825168406146433755.Spec : Prop :=
  ∀ n, P10825168406146433755.a n = A055852 n

end A055852

/-! ## A055852.P9858949925071395462

`A049600((n+4)²-∑[n+1])`
-/

namespace A055852.P9858949925071395462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049600 ((n + 4) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055852.P9858949925071395462

namespace A055852

/-- `A049600((n+4)²-∑[n+1])` -/
def P9858949925071395462.Spec : Prop :=
  ∀ n, P9858949925071395462.a n = A055852 n

end A055852

/-!
# A055853: Convolution of A055852 with A011782.

The programs for A055853, the canonical program `A055853.P10777228224231160385` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055853 has offset 0).

The definition of A055853 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055853.P10777228224231160385

`ogf((x-6x^2+15x^3-20x^4+15x^5-6x^6+x^7)/(1-14x+84x^2-280x^3+560x^4-672x^5+448x^6-128x^7))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055853

/-- `ogf((x-6x^2+15x^3-20x^4+15x^5-6x^6+x^7)/(1-14x+84x^2-280x^3+560x^4-672x^5+448x^6-128x^7))` -/
def P10777228224231160385.Spec : Prop :=
  ∀ n, P10777228224231160385.a n = A055853 n

theorem P10777228224231160385.correct : P10777228224231160385.Spec := by
  intro n
  simp only [A055853]

end A055853

/-! ## A055853.P8555987633964613114

`A169794(n)-A169793(n)`
-/

namespace A055853.P8555987633964613114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169794 n - A169793 n

end

end A055853.P8555987633964613114

namespace A055853

/-- `A169794(n)-A169793(n)` -/
def P8555987633964613114.Spec : Prop :=
  ∀ n, P8555987633964613114.a n = A055853 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8555987633964613114.correct : P8555987633964613114.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A055853, Nat.add_sub_cancel, A055853.P8555987633964613114.a, A055853.P10777228224231160385.a, A169793, A169793.P17565352310909537445.a, A169794, A169794.P14832407738460534553.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, -6, 15, -20, 15, -6, 1] [1, -14, 84, -280, 560, -672, 448, -128] [1] [1, -14, 84, -280, 560, -672, 448, -128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -7, 21, -35, 35, -21, 7, -1] [1, -14, 84, -280, 560, -672, 448, -128] [1] [1, -14, 84, -280, 560, -672, 448, -128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1, -6, 15, -20, 15, -6, 1] [1, -12, 60, -160, 240, -192, 64] [1, -2] [1, -14, 84, -280, 560, -672, 448, -128] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A055853

/-! ## A055853.P4562584107416617954

`2*A055854(n)-∑[A055854(n)]`
-/

namespace A055853.P4562584107416617954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055854 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055853.P4562584107416617954

namespace A055853

/-- `2*A055854(n)-∑[A055854(n)]` -/
def P4562584107416617954.Spec : Prop :=
  ∀ n, P4562584107416617954.a n = A055853 n

end A055853

/-! ## A055853.P10793398423674710684

`∑[A062110(A167499(n+5)+2)]`
-/

namespace A055853.P10793398423674710684
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (A167499 (n + 5) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055853.P10793398423674710684

namespace A055853

/-- `∑[A062110(A167499(n+5)+2)]` -/
def P10793398423674710684.Spec : Prop :=
  ∀ n, P10793398423674710684.a n = A055853 n

end A055853

/-! ## A055853.P2000831751778785919

`∑[A062110(A000096(n+5)+8)]`
-/

namespace A055853.P2000831751778785919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (A000096 (n + 5) + 8).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055853.P2000831751778785919

namespace A055853

/-- `∑[A062110(A000096(n+5)+8)]` -/
def P2000831751778785919.Spec : Prop :=
  ∀ n, P2000831751778785919.a n = A055853 n

end A055853

/-! ## A055853.P11361712227229111161

`∑[A062110(A000217(n+6)+7)]`
-/

namespace A055853.P11361712227229111161
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062110 (A000217 (n + 6) + 7).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055853.P11361712227229111161

namespace A055853

/-- `∑[A062110(A000217(n+6)+7)]` -/
def P11361712227229111161.Spec : Prop :=
  ∀ n, P11361712227229111161.a n = A055853 n

end A055853

/-! ## A055853.P3336103179264102661

`A049600(A000217(n+7)-7)`
-/

namespace A055853.P3336103179264102661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049600 (A000217 (n + 7) - 7).toNat

end

end A055853.P3336103179264102661

namespace A055853

/-- `A049600(A000217(n+7)-7)` -/
def P3336103179264102661.Spec : Prop :=
  ∀ n, P3336103179264102661.a n = A055853 n

end A055853

/-!
# A055854: Convolution of A055853 with A011782.

The programs for A055854, the canonical program `A055854.P9274498058994177470` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055854 has offset 0).

The definition of A055854 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 295 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055854.P9274498058994177470

`A169795(n)-A169794(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055854

/-- `A169795(n)-A169794(n)` -/
def P9274498058994177470.Spec : Prop :=
  ∀ n, P9274498058994177470.a n = A055854 n

theorem P9274498058994177470.correct : P9274498058994177470.Spec := by
  intro n
  simp only [A055854]

end A055854

/-! ## A055854.P15180041257108949563

`2*A055855(n)-∑[A055855(n)]`
-/

namespace A055854.P15180041257108949563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055855 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A055855 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055854.P15180041257108949563

namespace A055854

/-- `2*A055855(n)-∑[A055855(n)]` -/
def P15180041257108949563.Spec : Prop :=
  ∀ n, P15180041257108949563.a n = A055854 n

end A055854

/-! ## A055854.P9693795773732424316

`A049600(eq[7, A025581(n)])`
-/

namespace A055854.P9693795773732424316
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049600 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A055854.P9693795773732424316

namespace A055854

/-- `A049600(eq[7, A025581(n)])` -/
def P9693795773732424316.Spec : Prop :=
  ∀ n, P9693795773732424316.a n = A055854 n

end A055854

/-!
# A055855: Convolution of A055854 with A011782.

The programs for A055855, the canonical program `A055855.P10322185169537738496` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055855 has offset 0).

The definition of A055855 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 291 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055855.P10322185169537738496

`A169796(n)-A169795(n)`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055855

/-- `A169796(n)-A169795(n)` -/
def P10322185169537738496.Spec : Prop :=
  ∀ n, P10322185169537738496.a n = A055855 n

theorem P10322185169537738496.correct : P10322185169537738496.Spec := by
  intro n
  simp only [A055855]

end A055855

/-! ## A055855.P14454791030083705407

`A049600(A027379(n+7)-6)`
-/

namespace A055855.P14454791030083705407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049600 (A027379 (n + 7) - 6).toNat

end

end A055855.P14454791030083705407

namespace A055855

/-- `A049600(A027379(n+7)-6)` -/
def P14454791030083705407.Spec : Prop :=
  ∀ n, P14454791030083705407.a n = A055855 n

end A055855

/-!
# A055856: Susceptibility series H_4 for 2-dimensional Ising model (divided by 2).

The programs for A055856, the canonical program `A055856.P6626144267043191372` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055856 has offset 0).

The definition of A055856 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055856.P6626144267043191372

`ogf((1+15x+71x^2+192x^3+326x^4+388x^5+326x^6+192x^7+71x^8+15x^9+x^10)/(1-x-3x^2+2x^3+4x^4-4x^6-2x^7+3x^8+x^9-x^10))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055856

/-- `ogf((1+15x+71x^2+192x^3+326x^4+388x^5+326x^6+192x^7+71x^8+15x^9+x^10)/(1-x-3x^2+2x^3+4x^4-4x^6-2x^7+3x^8+x^9-x^10))` -/
def P6626144267043191372.Spec : Prop :=
  ∀ n, P6626144267043191372.a n = A055856 n

theorem P6626144267043191372.correct : P6626144267043191372.Spec := by
  intro n
  simp only [A055856]

end A055856

/-! ## A055856.P760023367651381517

`A068385(A007840(n))+A055920(n)`
-/

namespace A055856.P760023367651381517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068385 (A007840 n).toNat + A055920 n

end

end A055856.P760023367651381517

namespace A055856

/-- `A068385(A007840(n))+A055920(n)` -/
def P760023367651381517.Spec : Prop :=
  ∀ n, P760023367651381517.a n = A055856 n

end A055856

/-!
# A055859: a(n) and floor(a(n)/7) are both squares; i.e., squares which remain squares when written in base 7 and last digit is removed.

The programs for A055859, the canonical program `A055859.P1916596322861852179` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055859 has offset 1).

The definition of A055859 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055859.P1916596322861852179

`A204516(n+1)²`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055859

/-- `A204516(n+1)²` -/
def P1916596322861852179.Spec : Prop :=
  ∀ n, P1916596322861852179.a n = A055859 (n + 1)

theorem P1916596322861852179.correct : P1916596322861852179.Spec := by
  intro n
  simp only [A055859, Nat.add_sub_cancel]

end A055859

/-! ## A055859.P4271251710776977115

`ogf((x+4x^2+9x^3-191x^4-764x^5-270x^6+64x^7+256x^8+9x^9)/(1-255x^3+255x^6-x^9))`
-/

namespace A055859.P4271251710776977115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 9, -191, -764, -270, 64, 256, 9] [1, 0, 0, -255, 0, 0, 255, 0, 0, -1] n

end

end A055859.P4271251710776977115

namespace A055859

/-- `ogf((x+4x^2+9x^3-191x^4-764x^5-270x^6+64x^7+256x^8+9x^9)/(1-255x^3+255x^6-x^9))` -/
def P4271251710776977115.Spec : Prop :=
  ∀ n, P4271251710776977115.a n = A055859 (n + 1)

end A055859

/-! ## A055859.P5606136677528816284

`record[A204516(A351085(n))²]`
-/

namespace A055859.P5606136677528816284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204516 (A351085 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055859.P5606136677528816284

namespace A055859

/-- `record[A204516(A351085(n))²]` -/
def P5606136677528816284.Spec : Prop :=
  ∀ n, P5606136677528816284.a n = A055859 (n + 1)

end A055859

/-! ## A055859.P4212286593195580365

`A204516(A000027(n+1))^2`
-/

namespace A055859.P4212286593195580365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204516 (A000027 (n + 1)).toNat ^ 2

end

end A055859.P4212286593195580365

namespace A055859

/-- `A204516(A000027(n+1))^2` -/
def P4212286593195580365.Spec : Prop :=
  ∀ n, P4212286593195580365.a n = A055859 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4212286593195580365.correct : P4212286593195580365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055859] [A055859.P4212286593195580365.a, A055859.P1916596322861852179.a] [A000027, A000027.P10331202704469894836.a, A204516, A204516.P10811709224923125716.a]

end A055859

/-! ## A055859.P5121134229803712470

`A204516(A246091(n+1))^2`
-/

namespace A055859.P5121134229803712470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204516 (A246091 (n + 1)).toNat ^ 2

end

end A055859.P5121134229803712470

namespace A055859

/-- `A204516(A246091(n+1))^2` -/
def P5121134229803712470.Spec : Prop :=
  ∀ n, P5121134229803712470.a n = A055859 (n + 1)

end A055859

/-!
# A055860: a(n) = A000169(n+1) if n > 0; a(0) = 0.

The programs for A055860, there is no canonical definition to state claims against.
-/

/-! ## A055860.P15781475096166551917

`(n+1)^n*ceil(tanh(n))`
-/

namespace A055860.P15781475096166551917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℤ) * ⌈Real.tanh (n : ℝ)⌉

end

end A055860.P15781475096166551917

/-! ## A055860.P11781835823518402650

`(n+1)^n-floor(acot(n))`
-/

namespace A055860.P11781835823518402650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℤ) - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A055860.P11781835823518402650

/-! ## A055860.P5783205424240775082

`(n+1)^n*round(tanh(n))`
-/

namespace A055860.P5783205424240775082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℤ) * SequenceMachineLib.roundAway (Real.tanh (n : ℝ))

end

end A055860.P5783205424240775082

/-! ## A055860.P11637052761778183192

`ceil((n+1)^n-acot(n))`
-/

namespace A055860.P11637052761778183192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1) ^ n : ℝ) - SequenceMachineLib.acot (n : ℝ)⌉

end

end A055860.P11637052761778183192

/-! ## A055860.P13212299957502973507

`C((n+1)^n, ceil(acot(n)))`
-/

namespace A055860.P13212299957502973507
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((n + 1) ^ n) ⌈SequenceMachineLib.acot (n : ℝ)⌉.toNat

end

end A055860.P13212299957502973507

/-! ## A055860.P8952441764488918867

`(n+1)^n-floor(cos(n)²)`
-/

namespace A055860.P8952441764488918867
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℤ) - ⌊Real.cos (n : ℝ) ^ 2⌋

end

end A055860.P8952441764488918867

/-! ## A055860.P8694952767396429124

`ceil((n+1)^n-cos(n)²)`
-/

namespace A055860.P8694952767396429124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n + 1) ^ n : ℝ) - Real.cos (n : ℝ) ^ 2⌉

end

end A055860.P8694952767396429124

/-! ## A055860.P14291966362204513999

`(n+1)^n-C(2, n+2)`
-/

namespace A055860.P14291966362204513999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ n : ℤ) - (Nat.choose 2 (n + 2) : ℤ)

end

end A055860.P14291966362204513999

/-! ## A055860.P12152714923213647718

`(n+1)^gcd(n, a(n-1))` with `a(0)=0`
-/

namespace A055860.P12152714923213647718
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  (n + 1) ^ Nat.gcd n (a (n - 1))

end

end A055860.P12152714923213647718

/-!
# A055861: Essentially A053506 but with leading 0 (instead of 1) and offset 0.

The programs for A055861, there is no canonical definition to state claims against.
-/

/-! ## A055861.P10935740643214770824

`and((1+n)^(n-1)*n, -2)`
-/

namespace A055861.P10935740643214770824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.roundAway ((1 + n : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (n : ℚ))) (-2)

end

end A055861.P10935740643214770824

/-! ## A055861.P14267167649293907731

`n*(1+n)^(n-1)-char[1]`
-/

namespace A055861.P14267167649293907731
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) * (1 + n : ℚ) ^ ((n : ℤ) - 1 : ℤ) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ)

end

end A055861.P14267167649293907731

/-! ## A055861.P17536935288222808088

`A053506(1-char[1]+n)`
-/

namespace A055861.P17536935288222808088
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053506 (1 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)).toNat

end

end A055861.P17536935288222808088

/-! ## A055861.P13865086942707740124

`xor(char[1], A053506(n+1))`
-/

namespace A055861.P13865086942707740124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) (A053506 (n + 1))

end

end A055861.P13865086942707740124

/-! ## A055861.P15602677443227096698

`(A000272(n+1)-char[1])*n`
-/

namespace A055861.P15602677443227096698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000272 (n + 1) - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)) * (n : ℤ)

end

end A055861.P15602677443227096698

/-! ## A055861.P8888781807534889100

`lcm(A000272(n+1), A199969(n+1))`
-/

namespace A055861.P8888781807534889100
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000272 (n + 1)) (A199969 (n + 1))

end

end A055861.P8888781807534889100

/-! ## A055861.P17472036339315504491

`lcm(A000272(n+1), A055865(A028310(n)))`
-/

namespace A055861.P17472036339315504491
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000272 (n + 1)) (A055865 (A028310 n).toNat)

end

end A055861.P17472036339315504491

/-!
# A055862: Fourth column of triangle A055858.

The programs for A055862, there is no canonical definition to state claims against.
-/

/-! ## A055862.P11660052293248094283

`(n+1)*A055070(round(acot(n)+n))`
-/

namespace A055862.P11660052293248094283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A055070 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A055862.P11660052293248094283

/-! ## A055862.P14585108231839313758

`A055070(abs(1-n)+1)*(n+1)`
-/

namespace A055862.P14585108231839313758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055070 (|1 - (n : ℤ)| + 1).toNat * (n + 1 : ℤ)

end

end A055862.P14585108231839313758

/-! ## A055862.P6604396467425548348

`(n+1)*A055070(round(sqrt(n²+1)))`
-/

namespace A055862.P6604396467425548348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A055070 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A055862.P6604396467425548348

/-!
# A055863: Fifth column of triangle A055858.

The programs for A055863, there is no canonical definition to state claims against.
-/

/-! ## A055863.P6021133481544619931

`(n+1)*A055867(round(acot(n)+n))`
-/

namespace A055863.P6021133481544619931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A055867 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

end

end A055863.P6021133481544619931

/-! ## A055863.P10221812561502842097

`(1+n)*A055867(A028310(n))`
-/

namespace A055863.P10221812561502842097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A055867 (A028310 n).toNat

end

end A055863.P10221812561502842097

/-! ## A055863.P2957488342936742376

`(n+1)*A055867(A065033(2*n))`
-/

namespace A055863.P2957488342936742376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A055867 (A065033 (2 * n)).toNat

end

end A055863.P2957488342936742376

/-! ## A055863.P7976999064929593252

`A055867(A028310(n))*A326178(n)`
-/

namespace A055863.P7976999064929593252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055867 (A028310 n).toNat * A326178 n

end

end A055863.P7976999064929593252

/-! ## A055863.P14395905242355591953

`A055867(A028310(n))*A059897(A000124(n))`
-/

namespace A055863.P14395905242355591953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055867 (A028310 n).toNat * A059897 (A000124 n).toNat

end

end A055863.P14395905242355591953

/-!
# A055864: Coefficient triangle for certain polynomials.

The programs for A055864, the canonical program `A055864.P3727447162581188383` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055864 has offset 1).

The definition of A055864 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1653 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055864.P3727447162581188383

`A003057(n+2)^A025581(n)*A076112(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055864

/-- `A003057(n+2)^A025581(n)*A076112(n+1)` -/
def P3727447162581188383.Spec : Prop :=
  ∀ n, P3727447162581188383.a n = (A055864 (n + 1) : ℚ)

end A055864

/-! ## A055864.P3134785693746440614

`A243060(or(A006503(n), A141214(n)))`
-/

namespace A055864.P3134785693746440614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243060 (Int.lor (A006503 n) (A141214 n)).toNat

end

end A055864.P3134785693746440614

namespace A055864

/-- `A243060(or(A006503(n), A141214(n)))` -/
def P3134785693746440614.Spec : Prop :=
  ∀ n, P3134785693746440614.a n = A055864 (n + 1)

end A055864

/-! ## A055864.P3207396508265311347

`A374756(n+1)+A186733(A018099(n))`
-/

namespace A055864.P3207396508265311347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374756 (n + 1) + A186733 (A018099 n).toNat

end

end A055864.P3207396508265311347

namespace A055864

/-- `A374756(n+1)+A186733(A018099(n))` -/
def P3207396508265311347.Spec : Prop :=
  ∀ n, P3207396508265311347.a n = A055864 (n + 1)

end A055864

/-!
# A055865: Second column of triangle A055864.

The programs for A055865, there is no canonical definition to state claims against.
-/

/-! ## A055865.P8523623178764060536

`floor((1+n)*(n+2)^(n-1))`
-/

namespace A055865.P8523623178764060536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(1 + n : ℚ) * (n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A055865.P8523623178764060536

/-! ## A055865.P11090747021125521911

`lcm(1+n, floor((n+2)^(n-1)))`
-/

namespace A055865.P11090747021125521911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (1 + n : ℤ) ⌊(n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋

end

end A055865.P11090747021125521911

/-! ## A055865.P3048305011487808580

`(n+2)^(n-1)*(n+1)%(2*n+1)`
-/

namespace A055865.P3048305011487808580
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (((n + 1) % (2 * n + 1) : ℕ) : ℚ)

end

end A055865.P3048305011487808580

/-! ## A055865.P13160397886342522352

`2*A386015(n+1)`
-/

namespace A055865.P13160397886342522352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A386015 (n + 1)

end

end A055865.P13160397886342522352

/-! ## A055865.P9724315004221056378

`and(-2, A085389(n+1))`
-/

namespace A055865.P9724315004221056378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A085389 (n + 1))

end

end A055865.P9724315004221056378

/-! ## A055865.P5989924074713150972

`(n+2)^(n-1)*A087156(n+1)`
-/

namespace A055865.P5989924074713150972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A087156 (n + 1) : ℚ)

end

end A055865.P5989924074713150972

/-! ## A055865.P15258144478014197519

`(n+2)^(n-1)*A173474(n+1)`
-/

namespace A055865.P15258144478014197519
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A173474 (n + 1) : ℚ)

end

end A055865.P15258144478014197519

/-! ## A055865.P14153778903358675848

`(n+2)^(n-1)*A199969(n+2)`
-/

namespace A055865.P14153778903358675848
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A199969 (n + 2) : ℚ)

end

end A055865.P14153778903358675848

/-! ## A055865.P7108776668640407996

`A379612(n+1)-A007334(n+2)`
-/

namespace A055865.P7108776668640407996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379612 (n + 1) - A007334 (n + 2)

end

end A055865.P7108776668640407996

/-! ## A055865.P3793690246461322956

`record[A077385(2*(n+1))-A077385(2*n+1)]`
-/

namespace A055865.P3793690246461322956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077385 (2 * (n + 1)) - A077385 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055865.P3793690246461322956

/-!
# A055866: Largest number that has the same number of digits in base 10 and base n, or 0 if no such number exists.

The programs for A055866, there is no canonical definition to state claims against.
-/

/-! ## A055866.P14371588624013119631

`A000027(A235028(n+3)^(A046654(n)+1)-1)`
-/

namespace A055866.P14371588624013119631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.roundAway ((A235028 (n + 3) : ℚ) ^ (A046654 n + 1 : ℤ) - 1)).toNat

end

end A055866.P14371588624013119631

/-!
# A055867: Fourth column of triangle A055864.

The programs for A055867, there is no canonical definition to state claims against.
-/

/-! ## A055867.P16665310474515141643

`(n+1)^3*floor((n+2)^(n-3))`
-/

namespace A055867.P16665310474515141643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 3 : ℤ) * ⌊(n + 2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌋

end

end A055867.P16665310474515141643

/-! ## A055867.P6916845687663204274

`lcm((n+1)^3, floor((n+2)^(n-3)))`
-/

namespace A055867.P6916845687663204274
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n + 1) ^ 3 : ℤ) ⌊(n + 2 : ℚ) ^ ((n : ℤ) - 3 : ℤ)⌋

end

end A055867.P6916845687663204274

/-! ## A055867.P4613467777679595660

`A055863(n+1)/(n+2)`
-/

namespace A055867.P4613467777679595660
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A055863 (n + 1) : ℚ) / (n + 2 : ℚ)

end

end A055867.P4613467777679595660

/-!
# A055868: Fifth column of triangle A055864.

The programs for A055868, there is no canonical definition to state claims against.
-/

/-! ## A055868.P996064756684178840

`lcm((n+1)^4, A198315(A001644(n)))`
-/

namespace A055868.P996064756684178840
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n + 1) ^ 4 : ℤ) (A198315 (A001644 n).toNat)

end

end A055868.P996064756684178840

/-! ## A055868.P10289993007963625904

`lcm((n+1)²², A068933(A000272(n)))`
-/

namespace A055868.P10289993007963625904
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (((n + 1) ^ 2) ^ 2 : ℤ) (A068933 (A000272 n).toNat)

end

end A055868.P10289993007963625904

/-!
# A055869: a(n) = (n+1)^n - n^n.

The programs for A055869, the canonical program `A055869.P959114105398589619` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055869 has offset 1).

The definition of A055869 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+2)^(n+1)-(n+1)^(n+1)` (program `A055869.P959114105398589619`, by `A055869.P959114105398589619.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055869.P18065120451683527330

`∑{#}[n, (n+1)^#*C(n+1, #)]`
-/

namespace A055869.P18065120451683527330
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + 1) ^ k * Nat.choose (n + 1) k

end

end A055869.P18065120451683527330

namespace A055869

/-- `∑{#}[n, (n+1)^#*C(n+1, #)]` -/
def P18065120451683527330.Spec : Prop :=
  ∀ n, (P18065120451683527330.a n : ℤ) = A055869 (n + 1)

end A055869

/-! ## A055869.P959114105398589619

`(n+2)^(n+1)-(n+1)^(n+1)`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055869

/-- `(n+2)^(n+1)-(n+1)^(n+1)` -/
def P959114105398589619.Spec : Prop :=
  ∀ n, P959114105398589619.a n = A055869 (n + 1)

theorem P959114105398589619.correct : P959114105398589619.Spec := by
  intro n
  simp only [A055869, Nat.add_sub_cancel]

end A055869

/-! ## A055869.P14216783882257693909

`∑{#}[n, A055864(C(n+1, 2)+#+1)]`
-/

namespace A055869.P14216783882257693909
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A055864 (Nat.choose (n + 1) 2 + (k + 1))

end

end A055869.P14216783882257693909

namespace A055869

/-- `∑{#}[n, A055864(C(n+1, 2)+#+1)]` -/
def P14216783882257693909.Spec : Prop :=
  ∀ n, P14216783882257693909.a n = A055869 (n + 1)

end A055869

/-! ## A055869.P1648514624514468198

`A397048(∑[1+n]+1)`
-/

namespace A055869.P1648514624514468198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397048 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A055869.P1648514624514468198

namespace A055869

/-- `A397048(∑[1+n]+1)` -/
def P1648514624514468198.Spec : Prop :=
  ∀ n, P1648514624514468198.a n = A055869 (n + 1)

end A055869

/-! ## A055869.P1357723411950245933

`A066275(n+2)/(n+1)`
-/

namespace A055869.P1357723411950245933
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A066275 (n + 2) : ℚ) / (n + 1 : ℚ)

end

end A055869.P1357723411950245933

namespace A055869

/-- `A066275(n+2)/(n+1)` -/
def P1357723411950245933.Spec : Prop :=
  ∀ n, P1357723411950245933.a n = (A055869 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1357723411950245933.correct : P1357723411950245933.Spec := by
  intro n
  simp only [A055869, Nat.add_sub_cancel, A055869.P1357723411950245933.a, A055869.P959114105398589619.a, A066275, A066275.P4305811953647676198.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055869

/-! ## A055869.P1181086934856867801

`A060226(n+2)/(n+2)`
-/

namespace A055869.P1181086934856867801
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060226 (n + 2) : ℚ) / (n + 2 : ℚ)

end

end A055869.P1181086934856867801

namespace A055869

/-- `A060226(n+2)/(n+2)` -/
def P1181086934856867801.Spec : Prop :=
  ∀ n, P1181086934856867801.a n = (A055869 (n + 1) : ℚ)

end A055869

/-! ## A055869.P10605525671446960425

`Δ[A060946(n+1)-A001923(n)]`
-/

namespace A055869.P10605525671446960425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060946 (n + 1) - A001923 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055869.P10605525671446960425

namespace A055869

/-- `Δ[A060946(n+1)-A001923(n)]` -/
def P10605525671446960425.Spec : Prop :=
  ∀ n, P10605525671446960425.a n = A055869 (n + 1)

end A055869

/-! ## A055869.P7614097770062415160

`record[A095888(n+2)-A071207(n+1)]`
-/

namespace A055869.P7614097770062415160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095888 (n + 2) - A071207 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055869.P7614097770062415160

namespace A055869

/-- `record[A095888(n+2)-A071207(n+1)]` -/
def P7614097770062415160.Spec : Prop :=
  ∀ n, P7614097770062415160.a n = A055869 (n + 1)

end A055869

/-! ## A055869.P7907882271774267989

`record[A095890(n+2)-A071207(n+1)]`
-/

namespace A055869.P7907882271774267989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095890 (n + 2) - A071207 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055869.P7907882271774267989

namespace A055869

/-- `record[A095890(n+2)-A071207(n+1)]` -/
def P7907882271774267989.Spec : Prop :=
  ∀ n, P7907882271774267989.a n = A055869 (n + 1)

end A055869

/-!
# A055870: Signed Fibonomial triangle.

The programs for A055870, there is no canonical definition to state claims against.
-/

/-! ## A055870.P7933897515561005466

`(-1)^floor((col(n)+1)/2)*A010048(C(row(n)+1, 2)+col(n))`
-/

namespace A055870.P7933897515561005466
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌊(SequenceMachineLib.triCol n + 1 : ℚ) / 2⌋ : ℤ) * (A010048 (Nat.choose (SequenceMachineLib.triRow n + 1) 2 + SequenceMachineLib.triCol n) : ℚ)

end

end A055870.P7933897515561005466

/-! ## A055870.P11071839480704240607

`A010048(n)*A087960(A002262(n))`
-/

namespace A055870.P11071839480704240607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010048 n * A087960 (A002262 n).toNat

end

end A055870.P11071839480704240607

/-! ## A055870.P6032622364583939673

`A010048(n)*A033999(A112367(n))`
-/

namespace A055870.P6032622364583939673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010048 n * A033999 (A112367 n).toNat

end

end A055870.P6032622364583939673

/-! ## A055870.P4033521982131783167

`A010048(n)*A057077(A002260(n+1))`
-/

namespace A055870.P4033521982131783167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010048 n * A057077 (A002260 (n + 1)).toNat

end

end A055870.P4033521982131783167

/-! ## A055870.P4594777815186155778

`A010048(n)*A087960(2*A112367(n))`
-/

namespace A055870.P4594777815186155778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010048 n * A087960 (2 * A112367 n).toNat

end

end A055870.P4594777815186155778

/-! ## A055870.P16272635864134998099

`A010048(abs(1-n)+1)/A057077(A002260(n+1))`
-/

namespace A055870.P16272635864134998099
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010048 (|1 - (n : ℤ)| + 1).toNat : ℚ) / (A057077 (A002260 (n + 1)).toNat : ℚ)

end

end A055870.P16272635864134998099

/-! ## A055870.P9865196448117651950

`A010048(n)/A087960(A002262(n))^A000040(n+1)`
-/

namespace A055870.P9865196448117651950
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010048 n : ℚ) / (A087960 (A002262 n).toNat : ℚ) ^ (A000040 (n + 1) : ℤ)

end

end A055870.P9865196448117651950

/-! ## A055870.P17609514345832258314

`A010048(n)/A087960(A002262(n))^A127990(n+1)`
-/

namespace A055870.P17609514345832258314
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010048 n : ℚ) / (A087960 (A002262 n).toNat : ℚ) ^ (A127990 (n + 1) : ℤ)

end

end A055870.P17609514345832258314

/-! ## A055870.P7463211010088514157

`A010048(n)*A087960(A112367(n)²)`
-/

namespace A055870.P7463211010088514157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010048 n * A087960 (A112367 n ^ 2).toNat

end

end A055870.P7463211010088514157

/-! ## A055870.P15630370831154011397

`A010048(n)/A033999(A112367(n)²)`
-/

namespace A055870.P15630370831154011397
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A010048 n : ℚ) / (A033999 (A112367 n ^ 2).toNat : ℚ)

end

end A055870.P15630370831154011397

/-!
# A055871: Row sums of signed Fibonomial triangle A055870.

The programs for A055871, there is no canonical definition to state claims against.
-/

/-! ## A055871.P4051241933207377105

`∑{#}[n, A055870(C(n+1, 2)+#)]`
-/

namespace A055871.P4051241933207377105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A055870 (Nat.choose (n + 1) 2 + k)

end

end A055871.P4051241933207377105

/-!
# A055872: a(n) and floor(a(n)/8) are both squares; i.e., squares that remain squares when written in base 8 and last digit is removed.

The programs for A055872, the canonical program `A055872.P16500589934089061797` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055872 has offset 1).

The definition of A055872 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055872.P16500589934089061797

`A204514(n+1)²`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055872

/-- `A204514(n+1)²` -/
def P16500589934089061797.Spec : Prop :=
  ∀ n, P16500589934089061797.a n = A055872 (n + 1)

theorem P16500589934089061797.correct : P16500589934089061797.Spec := by
  intro n
  simp only [A055872, Nat.add_sub_cancel]

end A055872

/-! ## A055872.P9866048991513810700

`ogf((x+4x^2-26x^3-104x^4+9x^5+36x^6)/(1-35x^2+35x^4-x^6))`
-/

namespace A055872.P9866048991513810700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, -26, -104, 9, 36] [1, 0, -35, 0, 35, 0, -1] n

end

end A055872.P9866048991513810700

namespace A055872

/-- `ogf((x+4x^2-26x^3-104x^4+9x^5+36x^6)/(1-35x^2+35x^4-x^6))` -/
def P9866048991513810700.Spec : Prop :=
  ∀ n, P9866048991513810700.a n = A055872 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9866048991513810700.correct : P9866048991513810700.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055872] [A055872.P9866048991513810700.a, A055872.P16500589934089061797.a] [A204514, A204514.P14950219136531246543.a]

end A055872

/-! ## A055872.P8831425495741545116

`A204514(1+n)^2`
-/

namespace A055872.P8831425495741545116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204514 (1 + n) ^ 2

end

end A055872.P8831425495741545116

namespace A055872

/-- `A204514(1+n)^2` -/
def P8831425495741545116.Spec : Prop :=
  ∀ n, P8831425495741545116.a n = A055872 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P8831425495741545116.correct : P8831425495741545116.Spec := by
  intro n
  simp only [A055872, Nat.add_sub_cancel, A055872.P8831425495741545116.a, A055872.P16500589934089061797.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055872

/-! ## A055872.P7241524104715235538

`A204514(1+n)*A204514(n+1)`
-/

namespace A055872.P7241524104715235538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204514 (1 + n) * A204514 (n + 1)

end

end A055872.P7241524104715235538

namespace A055872

/-- `A204514(1+n)*A204514(n+1)` -/
def P7241524104715235538.Spec : Prop :=
  ∀ n, P7241524104715235538.a n = A055872 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7241524104715235538.correct : P7241524104715235538.Spec := by
  intro n
  simp only [A055872, Nat.add_sub_cancel, A055872.P7241524104715235538.a, A055872.P16500589934089061797.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A055872

/-! ## A055872.P629269439967383896

`A000290(A204514(1+n))`
-/

namespace A055872.P629269439967383896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A204514 (1 + n)).toNat

end

end A055872.P629269439967383896

namespace A055872

/-- `A000290(A204514(1+n))` -/
def P629269439967383896.Spec : Prop :=
  ∀ n, P629269439967383896.a n = A055872 (n + 1)

end A055872

/-!
# A055873: a(0) = 1; a(n) = sum_{k=1 to d(n)} [a(n-k)] where d(n) is number of positive divisors of n.

The programs for A055873, there is no canonical definition to state claims against.
-/

/-! ## A055873.P840047809961059093

`A005555(A168470(n+1))`
-/

namespace A055873.P840047809961059093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005555 (A168470 (n + 1)).toNat

end

end A055873.P840047809961059093

/-! ## A055873.P11650408042763033431

`A128559(A112837(n)+A066739(n))`
-/

namespace A055873.P11650408042763033431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128559 (A112837 n + A066739 n).toNat

end

end A055873.P11650408042763033431

/-! ## A055873.P6631089127029430452

`A122282(A351018(n)+A072707(n))`
-/

namespace A055873.P6631089127029430452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122282 (A351018 n + A072707 n).toNat

end

end A055873.P6631089127029430452

/-!
# A055874: a(n) = largest m such that 1, 2, ..., m divide n.

The programs for A055874, there is no canonical definition to state claims against.
-/

/-! ## A055874.P10972658023908356716

`A007978(n+1)-1`
-/

namespace A055874.P10972658023908356716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007978 (n + 1) - 1

end

end A055874.P10972658023908356716

/-! ## A055874.P17978900354065717417

`A346563(1+n)-(n+2)`
-/

namespace A055874.P17978900354065717417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346563 (1 + n) - (n + 2 : ℤ)

end

end A055874.P17978900354065717417

/-! ## A055874.P2781804341117647102

`(1+n)/A350509(n+1)`
-/

namespace A055874.P2781804341117647102
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A350509 (n + 1) : ℚ)

end

end A055874.P2781804341117647102

/-! ## A055874.P13457872756994888708

`A071222(n)-A061853(n+1)`
-/

namespace A055874.P13457872756994888708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071222 n - A061853 (n + 1)

end

end A055874.P13457872756994888708

/-! ## A055874.P2490377053612688982

`A350509(n+1)-A350576(n+1)`
-/

namespace A055874.P2490377053612688982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350509 (n + 1) - A350576 (n + 1)

end

end A055874.P2490377053612688982

/-! ## A055874.P1002077370975241453

`A053669(n+1)-(A061853(n+1)+1)`
-/

namespace A055874.P1002077370975241453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053669 (n + 1) - (A061853 (n + 1) + 1)

end

end A055874.P1002077370975241453

/-! ## A055874.P14518202303937951808

`A058197(n+1)%A007978(n+1)`
-/

namespace A055874.P14518202303937951808
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A058197 (n + 1)) (A007978 (n + 1))

end

end A055874.P14518202303937951808

/-! ## A055874.P490532930546382819

`A199968(A008593(n+1))-1`
-/

namespace A055874.P490532930546382819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199968 (A008593 (n + 1)).toNat - 1

end

end A055874.P490532930546382819

/-! ## A055874.P13429833366929074578

`A199968(A109052(n+1))-1`
-/

namespace A055874.P13429833366929074578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199968 (A109052 (n + 1)).toNat - 1

end

end A055874.P13429833366929074578

/-! ## A055874.P3337614526442526362

`A199968(A008595(n+1))-1`
-/

namespace A055874.P3337614526442526362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199968 (A008595 (n + 1)).toNat - 1

end

end A055874.P3337614526442526362

/-! ## A055874.P12219380185041833278

`A199968(A008599(n+1))-1`
-/

namespace A055874.P12219380185041833278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199968 (A008599 (n + 1)).toNat - 1

end

end A055874.P12219380185041833278

/-! ## A055874.P11167572928439633555

`A199968(A008601(n+1))-1`
-/

namespace A055874.P11167572928439633555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199968 (A008601 (n + 1)).toNat - 1

end

end A055874.P11167572928439633555

/-! ## A055874.P3730736026757073706

`A199968(A008605(n+1))-1`
-/

namespace A055874.P3730736026757073706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199968 (A008605 (n + 1)).toNat - 1

end

end A055874.P3730736026757073706

/-! ## A055874.P11167103423764274052

`val(A034729(n+1)+1, 2)`
-/

namespace A055874.P11167103423764274052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A034729 (n + 1) + 1).toNat 2

end

end A055874.P11167103423764274052

/-! ## A055874.P15891132592221712222

`A166118(n+1)%A007978(n+1)`
-/

namespace A055874.P15891132592221712222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A166118 (n + 1)) (A007978 (n + 1))

end

end A055874.P15891132592221712222

/-! ## A055874.P16468443762706424904

`A248877(n+1)%A007978(n+1)`
-/

namespace A055874.P16468443762706424904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248877 (n + 1)) (A007978 (n + 1))

end

end A055874.P16468443762706424904

/-! ## A055874.P14368587977745293289

`A061395(A328166(n+1))`
-/

namespace A055874.P14368587977745293289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A328166 (n + 1)).toNat

end

end A055874.P14368587977745293289

/-! ## A055874.P5283727377734008180

`A398062(∑[n+1])-1`
-/

namespace A055874.P5283727377734008180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A398062 (∑ j ∈ Finset.range (n + 1), f1 j) - 1

end

end A055874.P5283727377734008180

/-! ## A055874.P3765930361202678210

`A072828(n+1)%A007978(n+1)`
-/

namespace A055874.P3765930361202678210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A072828 (n + 1)) (A007978 (n + 1))

end

end A055874.P3765930361202678210

/-! ## A055874.P12052757936377673372

`A055881((n+1)²)`
-/

namespace A055874.P12052757936377673372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055881 ((n + 1) ^ 2)

end

end A055874.P12052757936377673372

/-!
# A055875: a(0)=1, a(n) = prime(n^3).

The programs for A055875, there is no canonical definition to state claims against.
-/

/-! ## A055875.P16361154905108190156

`A008578(1+n^3)`
-/

namespace A055875.P16361154905108190156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (1 + n ^ 3)

end

end A055875.P16361154905108190156

/-! ## A055875.P194803700095186244

`A075639(n^3+1)`
-/

namespace A055875.P194803700095186244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075639 (n ^ 3 + 1)

end

end A055875.P194803700095186244

/-! ## A055875.P2666634963942556122

`A028815(n^3)-1`
-/

namespace A055875.P2666634963942556122
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 (n ^ 3) - 1

end

end A055875.P2666634963942556122

/-! ## A055875.P3804098006665025145

`A158611(2+n^3)`
-/

namespace A055875.P3804098006665025145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (2 + n ^ 3)

end

end A055875.P3804098006665025145

/-! ## A055875.P11295591705093328176

`A335402(n^3+2)`
-/

namespace A055875.P11295591705093328176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A335402 (n ^ 3 + 2)

end

end A055875.P11295591705093328176

/-!
# A055876: a(n) = round( 1 + e^(n-2) ).

The programs for A055876, the canonical program `A055876.P3559171993232971880` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055876 has offset 1).

The definition of A055876 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 232 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055876.P3559171993232971880

`1+round(exp(n-1))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055876

/-- `1+round(exp(n-1))` -/
def P3559171993232971880.Spec : Prop :=
  ∀ n, P3559171993232971880.a n = A055876 (n + 1)

theorem P3559171993232971880.correct : P3559171993232971880.Spec := by
  intro n
  simp only [A055876, Nat.add_sub_cancel]

end A055876

/-! ## A055876.P8107969652147573997

`record[A056926(n)+A000227(A226005(n))]`
-/

namespace A055876.P8107969652147573997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 n + A000227 (A226005 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055876.P8107969652147573997

namespace A055876

/-- `record[A056926(n)+A000227(A226005(n))]` -/
def P8107969652147573997.Spec : Prop :=
  ∀ n, P8107969652147573997.a n = A055876 (n + 1)

end A055876

/-! ## A055876.P3313196835302359645

`record[A057427(n)+A000227(A226005(n))]`
-/

namespace A055876.P3313196835302359645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A000227 (A226005 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055876.P3313196835302359645

namespace A055876

/-- `record[A057427(n)+A000227(A226005(n))]` -/
def P3313196835302359645.Spec : Prop :=
  ∀ n, P3313196835302359645.a n = A055876 (n + 1)

end A055876

/-! ## A055876.P8743190228231104167

`record[A166486(n)+A000227(A226005(n))]`
-/

namespace A055876.P8743190228231104167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166486 n + A000227 (A226005 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055876.P8743190228231104167

namespace A055876

/-- `record[A166486(n)+A000227(A226005(n))]` -/
def P8743190228231104167.Spec : Prop :=
  ∀ n, P8743190228231104167.a n = A055876 (n + 1)

end A055876

/-! ## A055876.P15728724857253518999

`record[A000227(A226005(n))-A057428(n)]`
-/

namespace A055876.P15728724857253518999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000227 (A226005 n).toNat - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055876.P15728724857253518999

namespace A055876

/-- `record[A000227(A226005(n))-A057428(n)]` -/
def P15728724857253518999.Spec : Prop :=
  ∀ n, P15728724857253518999.a n = A055876 (n + 1)

end A055876

/-! ## A055876.P15992672230857601037

`record[A267084(n+1)+A000227(A226005(n))]`
-/

namespace A055876.P15992672230857601037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267084 (n + 1) + A000227 (A226005 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055876.P15992672230857601037

namespace A055876

/-- `record[A267084(n+1)+A000227(A226005(n))]` -/
def P15992672230857601037.Spec : Prop :=
  ∀ n, P15992672230857601037.a n = A055876 (n + 1)

end A055876

/-!
# A055878: Least positive sequence with Hankel transform {1,1,1,1,1,...}.

The programs for A055878, there is no canonical definition to state claims against.
-/

/-! ## A055878.P797970255939056407

`A055564(n-gcd(n, ∑[n])+1)`
-/

namespace A055878.P797970255939056407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055564 ((n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) + 1).toNat

end

end A055878.P797970255939056407

/-!
# A055879: Least nondecreasing sequence with a(1) = 1 and Hankel transform {1,1,1,1,...}.

The programs for A055879, the canonical program `A055879.P6759021124133317183` is in `Seq.B002.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055879 has offset 1).

The definition of A055879 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 296 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055879.P1733550684111738817

`A007317(∑[char[2*n]])`
-/

namespace A055879.P1733550684111738817
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007317 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055879.P1733550684111738817

namespace A055879

/-- `A007317(∑[char[2*n]])` -/
def P1733550684111738817.Spec : Prop :=
  ∀ n, P1733550684111738817.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P18009604454857401536

`A181768(∑[char[2*n]])`
-/

namespace A055879.P18009604454857401536
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181768 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055879.P18009604454857401536

namespace A055879

/-- `A181768(∑[char[2*n]])` -/
def P18009604454857401536.Spec : Prop :=
  ∀ n, P18009604454857401536.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P10793959336201158489

`∑{#}[floor(n/2), A002212(#)]`
-/

namespace A055879.P10793959336201158489
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A002212 k

end

end A055879.P10793959336201158489

namespace A055879

/-- `∑{#}[floor(n/2), A002212(#)]` -/
def P10793959336201158489.Spec : Prop :=
  ∀ n, P10793959336201158489.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P6759021124133317183

`A039658(n)+2-a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C001`.
-/

namespace A055879

/-- `A039658(n)+2-a(n-1)` -/
def P6759021124133317183.Spec : Prop :=
  ∀ n, P6759021124133317183.a n = A055879 (n + 1)

theorem P6759021124133317183.correct : P6759021124133317183.Spec := by
  intro n
  simp only [A055879, Nat.add_sub_cancel]

end A055879

/-! ## A055879.P14165984737313843852

`A039658(A109613(n))/2+1`
-/

namespace A055879.P14165984737313843852
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A039658 (A109613 n).toNat : ℚ) / 2 + 1

end

end A055879.P14165984737313843852

namespace A055879

/-- `A039658(A109613(n))/2+1` -/
def P14165984737313843852.Spec : Prop :=
  ∀ n, P14165984737313843852.a n = (A055879 (n + 1) : ℚ)

end A055879

/-! ## A055879.P3499850460458738616

`A104259(∑[n-gcd(n, ∑[n])])`
-/

namespace A055879.P3499850460458738616
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.gcd n (∑ j ∈ Finset.range (n + 1), f2 j) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104259 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A055879.P3499850460458738616

namespace A055879

/-- `A104259(∑[n-gcd(n, ∑[n])])` -/
def P3499850460458738616.Spec : Prop :=
  ∀ n, P3499850460458738616.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P14583433768520290795

`A106534(C(1+floor(n/2), 2))`
-/

namespace A055879.P14583433768520290795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106534 (Nat.choose (1 + ⌊(n : ℚ) / 2⌋).toNat 2)

end

end A055879.P14583433768520290795

namespace A055879

/-- `A106534(C(1+floor(n/2), 2))` -/
def P14583433768520290795.Spec : Prop :=
  ∀ n, P14583433768520290795.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P15042936060019565042

`A399000(C(1+floor(n/2), 2))`
-/

namespace A055879.P15042936060019565042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399000 (Nat.choose (1 + ⌊(n : ℚ) / 2⌋).toNat 2)

end

end A055879.P15042936060019565042

namespace A055879

/-- `A399000(C(1+floor(n/2), 2))` -/
def P15042936060019565042.Spec : Prop :=
  ∀ n, P15042936060019565042.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P3443920074759581978

`∑{#}[n, (-1)^(n-#)*C(n, #)*A086622(#)]`
-/

namespace A055879.P3443920074759581978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A086622 k : ℚ)

end

end A055879.P3443920074759581978

namespace A055879

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A086622(#)]` -/
def P3443920074759581978.Spec : Prop :=
  ∀ n, P3443920074759581978.a n = (A055879 (n + 1) : ℚ)

end A055879

/-! ## A055879.P5595559868844894962

`∑[A045868(n)-2*A045908(n)]`
-/

namespace A055879.P5595559868844894962
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045868 n - 2 * A045908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055879.P5595559868844894962

namespace A055879

/-- `∑[A045868(n)-2*A045908(n)]` -/
def P5595559868844894962.Spec : Prop :=
  ∀ n, P5595559868844894962.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P4315246457886729626

`A046697(n+1)-A024311(n+1)`
-/

namespace A055879.P4315246457886729626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046697 (n + 1) - A024311 (n + 1)

end

end A055879.P4315246457886729626

namespace A055879

/-- `A046697(n+1)-A024311(n+1)` -/
def P4315246457886729626.Spec : Prop :=
  ∀ n, P4315246457886729626.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P12909934094568673618

`A044045(n+1)-A030529(n+3)`
-/

namespace A055879.P12909934094568673618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044045 (n + 1) - A030529 (n + 3)

end

end A055879.P12909934094568673618

namespace A055879

/-- `A044045(n+1)-A030529(n+3)` -/
def P12909934094568673618.Spec : Prop :=
  ∀ n, P12909934094568673618.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P1147053366515484117

`A038392(n+2)-A030529(n+3)`
-/

namespace A055879.P1147053366515484117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038392 (n + 2) - A030529 (n + 3)

end

end A055879.P1147053366515484117

namespace A055879

/-- `A038392(n+2)-A030529(n+3)` -/
def P1147053366515484117.Spec : Prop :=
  ∀ n, P1147053366515484117.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P17002716745704608325

`2*A044045(n+1)-A002212(n+1)`
-/

namespace A055879.P17002716745704608325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A044045 (n + 1) - A002212 (n + 1)

end

end A055879.P17002716745704608325

namespace A055879

/-- `2*A044045(n+1)-A002212(n+1)` -/
def P17002716745704608325.Spec : Prop :=
  ∀ n, P17002716745704608325.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P10179327589755385731

`2*A038392(n+2)-A002212(n+1)`
-/

namespace A055879.P10179327589755385731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A038392 (n + 2) - A002212 (n + 1)

end

end A055879.P10179327589755385731

namespace A055879

/-- `2*A038392(n+2)-A002212(n+1)` -/
def P10179327589755385731.Spec : Prop :=
  ∀ n, P10179327589755385731.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P6463041776037226448

`2*A044045(n+1)-A025238(n+2)`
-/

namespace A055879.P6463041776037226448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A044045 (n + 1) - A025238 (n + 2)

end

end A055879.P6463041776037226448

namespace A055879

/-- `2*A044045(n+1)-A025238(n+2)` -/
def P6463041776037226448.Spec : Prop :=
  ∀ n, P6463041776037226448.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P13744007546858882448

`A002212(n+1)-2*A030529(n+3)`
-/

namespace A055879.P13744007546858882448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002212 (n + 1) - 2 * A030529 (n + 3)

end

end A055879.P13744007546858882448

namespace A055879

/-- `A002212(n+1)-2*A030529(n+3)` -/
def P13744007546858882448.Spec : Prop :=
  ∀ n, P13744007546858882448.a n = A055879 (n + 1)

end A055879

/-! ## A055879.P17176930300686208700

`A044046(n)+A038392(n+1)-A024311(n+1)`
-/

namespace A055879.P17176930300686208700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044046 n + A038392 (n + 1) - A024311 (n + 1)

end

end A055879.P17176930300686208700

namespace A055879

/-- `A044046(n)+A038392(n+1)-A024311(n+1)` -/
def P17176930300686208700.Spec : Prop :=
  ∀ n, P17176930300686208700.a n = A055879 (n + 1)

end A055879

/-!
# A055880: Quotients arising from sequence A053317.

The programs for A055880, there is no canonical definition to state claims against.
-/

/-! ## A055880.P12420975521278865946

`A053317(n+1)/2^(n+1)`
-/

namespace A055880.P12420975521278865946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053317 (n + 1) : ℚ) / (2 ^ (n + 1) : ℚ)

end

end A055880.P12420975521278865946

/-! ## A055880.P12044146303567116509

`A053317(n+1)/A050621(n+1)*A034478(n)`
-/

namespace A055880.P12044146303567116509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A053317 (n + 1) : ℚ) / (A050621 (n + 1) : ℚ) * (A034478 n : ℚ)

end

end A055880.P12044146303567116509

/-! ## A055880.P5748061886937281736

`A050620(n+1)/A035014(n+1)*A053317(n+1)`
-/

namespace A055880.P5748061886937281736
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A050620 (n + 1) : ℚ) / (A035014 (n + 1) : ℚ) * (A053317 (n + 1) : ℚ)

end

end A055880.P5748061886937281736

/-!
# A055881: a(n) = largest m such that m! divides n.

The programs for A055881, the canonical program `A055881.P4336097059944731344` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055881 has offset 1).

The definition of A055881 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055881.P9620654462052039471

`A230403(n+1)+1`
-/

namespace A055881.P9620654462052039471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230403 (n + 1) + 1

end

end A055881.P9620654462052039471

namespace A055881

/-- `A230403(n+1)+1` -/
def P9620654462052039471.Spec : Prop :=
  ∀ n, P9620654462052039471.a n = A055881 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9620654462052039471.correct : P9620654462052039471.Spec := by
  intro n
  simp only [A055881, Nat.add_sub_cancel, A055881.P9620654462052039471.a, A055881.P4336097059944731344.f1, A055881.P4336097059944731344.a, A012245, A012245.P17842935697722237236.f2, A012245.P17842935697722237236.f1, A012245.P17842935697722237236.a, A230403, A230403.P10181876793047725075.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A055881

/-! ## A055881.P8144298539853407532

`A230417(C(n+2, 2)+n)`
-/

namespace A055881.P8144298539853407532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230417 (Nat.choose (n + 2) 2 + n)

end

end A055881.P8144298539853407532

namespace A055881

/-- `A230417(C(n+2, 2)+n)` -/
def P8144298539853407532.Spec : Prop :=
  ∀ n, P8144298539853407532.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P4329232390065037316

`ceil(ratio[A304036(n)])`
-/

namespace A055881.P4329232390065037316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304036 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(f1 (n + 1) : ℚ) / (f1 n : ℚ)⌉

end

end A055881.P4329232390065037316

namespace A055881

/-- `ceil(ratio[A304036(n)])` -/
def P4329232390065037316.Spec : Prop :=
  ∀ n, P4329232390065037316.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P4336097059944731344

`∑{d}[1+n, A012245(#)]`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055881

/-- `∑{d}[1+n, A012245(#)]` -/
def P4336097059944731344.Spec : Prop :=
  ∀ n, P4336097059944731344.a n = A055881 (n + 1)

theorem P4336097059944731344.correct : P4336097059944731344.Spec := by
  intro n
  simp only [A055881, Nat.add_sub_cancel]

end A055881

/-! ## A055881.P2414831721709754345

`∑{d}[n+1, A316341(#)]`
-/

namespace A055881.P2414831721709754345
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A316341 d

end

end A055881.P2414831721709754345

namespace A055881

/-- `∑{d}[n+1, A316341(#)]` -/
def P2414831721709754345.Spec : Prop :=
  ∀ n, P2414831721709754345.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P16232117400900697667

`A060502(A073575(n+1))`
-/

namespace A055881.P16232117400900697667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060502 (A073575 (n + 1)).toNat

end

end A055881.P16232117400900697667

namespace A055881

/-- `A060502(A073575(n+1))` -/
def P16232117400900697667.Spec : Prop :=
  ∀ n, P16232117400900697667.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P12760808930916376701

`A001511(A275727(n+1))`
-/

namespace A055881.P12760808930916376701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A275727 (n + 1)).toNat

end

end A055881.P12760808930916376701

namespace A055881

/-- `A001511(A275727(n+1))` -/
def P12760808930916376701.Spec : Prop :=
  ∀ n, P12760808930916376701.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P9385480242771998503

`Δ[A060832(n)]`
-/

namespace A055881.P9385480242771998503
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060832 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A055881.P9385480242771998503

namespace A055881

/-- `Δ[A060832(n)]` -/
def P9385480242771998503.Spec : Prop :=
  ∀ n, P9385480242771998503.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P2049398709105631455

`A060832(n+1)-A060832(n)`
-/

namespace A055881.P2049398709105631455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060832 (n + 1) - A060832 n

end

end A055881.P2049398709105631455

namespace A055881

/-- `A060832(n+1)-A060832(n)` -/
def P2049398709105631455.Spec : Prop :=
  ∀ n, P2049398709105631455.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P13013373505833654116

`Δ[eq[1, A385685(n)]]`
-/

namespace A055881.P13013373505833654116
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385685 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A055881.P13013373505833654116

namespace A055881

/-- `Δ[eq[1, A385685(n)]]` -/
def P13013373505833654116.Spec : Prop :=
  ∀ n, P13013373505833654116.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P8603525708326562563

`runs[char[A060832(2*n)]]`
-/

namespace A055881.P8603525708326562563
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060832 (2 * n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A055881.P8603525708326562563

namespace A055881

/-- `runs[char[A060832(2*n)]]` -/
def P8603525708326562563.Spec : Prop :=
  ∀ n, (P8603525708326562563.a n : ℤ) = A055881 (n + 1)

end A055881

/-! ## A055881.P5380565795229249444

`A275832(Δ[lt[A275832(n), 2]])`
-/

namespace A055881.P5380565795229249444
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275832 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275832 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A055881.P5380565795229249444

namespace A055881

/-- `A275832(Δ[lt[A275832(n), 2]])` -/
def P5380565795229249444.Spec : Prop :=
  ∀ n, P5380565795229249444.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P6396610589533096077

`min(A232096(2*n+1), A232096(2*(n+1)))`
-/

namespace A055881.P6396610589533096077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A232096 (2 * n + 1)) (A232096 (2 * (n + 1)))

end

end A055881.P6396610589533096077

namespace A055881

/-- `min(A232096(2*n+1), A232096(2*(n+1)))` -/
def P6396610589533096077.Spec : Prop :=
  ∀ n, P6396610589533096077.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P8112101786878285315

`A257993(A351576(n+1))`
-/

namespace A055881.P8112101786878285315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257993 (A351576 (n + 1)).toNat

end

end A055881.P8112101786878285315

namespace A055881

/-- `A257993(A351576(n+1))` -/
def P8112101786878285315.Spec : Prop :=
  ∀ n, P8112101786878285315.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P1752644231169108078

`A246359(A225901(n+1)+n)`
-/

namespace A055881.P1752644231169108078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246359 (A225901 (n + 1) + (n : ℤ)).toNat

end

end A055881.P1752644231169108078

namespace A055881

/-- `A246359(A225901(n+1)+n)` -/
def P1752644231169108078.Spec : Prop :=
  ∀ n, P1752644231169108078.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P10126979627823124711

`A275806(A225901(n+1)+n)`
-/

namespace A055881.P10126979627823124711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275806 (A225901 (n + 1) + (n : ℤ)).toNat

end

end A055881.P10126979627823124711

namespace A055881

/-- `A275806(A225901(n+1)+n)` -/
def P10126979627823124711.Spec : Prop :=
  ∀ n, P10126979627823124711.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P14919171061230623248

`A275811(A225901(n+1)+n)`
-/

namespace A055881.P14919171061230623248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275811 (A225901 (n + 1) + (n : ℤ)).toNat

end

end A055881.P14919171061230623248

namespace A055881

/-- `A275811(A225901(n+1)+n)` -/
def P14919171061230623248.Spec : Prop :=
  ∀ n, P14919171061230623248.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P10185443629155701862

`A230404(A153880(n+1)/2)`
-/

namespace A055881.P10185443629155701862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230404 (SequenceMachineLib.roundAway ((A153880 (n + 1) : ℚ) / 2)).toNat

end

end A055881.P10185443629155701862

namespace A055881

/-- `A230404(A153880(n+1)/2)` -/
def P10185443629155701862.Spec : Prop :=
  ∀ n, P10185443629155701862.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P1138732042062632462

`A230403(A153880(n+1))`
-/

namespace A055881.P1138732042062632462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230403 (A153880 (n + 1)).toNat

end

end A055881.P1138732042062632462

namespace A055881

/-- `A230403(A153880(n+1))` -/
def P1138732042062632462.Spec : Prop :=
  ∀ n, P1138732042062632462.a n = A055881 (n + 1)

end A055881

/-! ## A055881.P445072173107921237

`A055396(A275733(n+1))`
-/

namespace A055881.P445072173107921237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A275733 (n + 1)).toNat

end

end A055881.P445072173107921237

namespace A055881

/-- `A055396(A275733(n+1))` -/
def P445072173107921237.Spec : Prop :=
  ∀ n, P445072173107921237.a n = A055881 (n + 1)

end A055881

/-!
# A055882: a(n) = 2^n*Bell(n). E.g.f.: exp(exp(2*x)-1).

The programs for A055882, the canonical program `A055882.P13829815799360593127` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055882 has offset 0).

The definition of A055882 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2^n*A000110(n)` (program `A055882.P13829815799360593127`, by `A055882.P13829815799360593127.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055882.P13829815799360593127

`2^n*A000110(n)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055882

/-- `2^n*A000110(n)` -/
def P13829815799360593127.Spec : Prop :=
  ∀ n, P13829815799360593127.a n = A055882 n

theorem P13829815799360593127.correct : P13829815799360593127.Spec := by
  intro n
  simp only [A055882]

end A055882

/-! ## A055882.P15364578775576235626

`∑{#}[n, C(n, #)*A004211(#)*A004211(n-#)]`
-/

namespace A055882.P15364578775576235626
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A004211 k * A004211 (n - k)

end

end A055882.P15364578775576235626

namespace A055882

/-- `∑{#}[n, C(n, #)*A004211(#)*A004211(n-#)]` -/
def P15364578775576235626.Spec : Prop :=
  ∀ n, P15364578775576235626.a n = A055882 n

end A055882

/-! ## A055882.P4367035877869929295

`abs(2^n*A292935(n))`
-/

namespace A055882.P4367035877869929295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 ^ n : ℤ) * A292935 n|

end

end A055882.P4367035877869929295

namespace A055882

/-- `abs(2^n*A292935(n))` -/
def P4367035877869929295.Spec : Prop :=
  ∀ n, P4367035877869929295.a n = A055882 n

end A055882

/-! ## A055882.P17342222437151611685

`2^n*A011971(∑[n])`
-/

namespace A055882.P17342222437151611685
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A011971 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P17342222437151611685

namespace A055882

/-- `2^n*A011971(∑[n])` -/
def P17342222437151611685.Spec : Prop :=
  ∀ n, P17342222437151611685.a n = A055882 n

end A055882

/-! ## A055882.P12811367625484091748

`2^n*A033306(∑[n])`
-/

namespace A055882.P12811367625484091748
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A033306 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P12811367625484091748

namespace A055882

/-- `2^n*A033306(∑[n])` -/
def P12811367625484091748.Spec : Prop :=
  ∀ n, P12811367625484091748.a n = A055882 n

end A055882

/-! ## A055882.P13383026173692753090

`2^n*A049020(∑[n])`
-/

namespace A055882.P13383026173692753090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A049020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P13383026173692753090

namespace A055882

/-- `2^n*A049020(∑[n])` -/
def P13383026173692753090.Spec : Prop :=
  ∀ n, P13383026173692753090.a n = A055882 n

end A055882

/-! ## A055882.P11577274230311407682

`2^n*A095149(∑[n])`
-/

namespace A055882.P11577274230311407682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A095149 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P11577274230311407682

namespace A055882

/-- `2^n*A095149(∑[n])` -/
def P11577274230311407682.Spec : Prop :=
  ∀ n, P11577274230311407682.a n = A055882 n

end A055882

/-! ## A055882.P1446671225579978625

`2^n*A108087(∑[n])`
-/

namespace A055882.P1446671225579978625
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A108087 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P1446671225579978625

namespace A055882

/-- `2^n*A108087(∑[n])` -/
def P1446671225579978625.Spec : Prop :=
  ∀ n, P1446671225579978625.a n = A055882 n

end A055882

/-! ## A055882.P6467576063022741198

`2^n*A123081(∑[n])`
-/

namespace A055882.P6467576063022741198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A123081 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P6467576063022741198

namespace A055882

/-- `2^n*A123081(∑[n])` -/
def P6467576063022741198.Spec : Prop :=
  ∀ n, P6467576063022741198.a n = A055882 n

end A055882

/-! ## A055882.P17418877444709752236

`2^n*A186020(∑[n])`
-/

namespace A055882.P17418877444709752236
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A186020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055882.P17418877444709752236

namespace A055882

/-- `2^n*A186020(∑[n])` -/
def P17418877444709752236.Spec : Prop :=
  ∀ n, P17418877444709752236.a n = A055882 n

end A055882

/-!
# A055883: Exponential transform of Pascal's triangle A007318.

The programs for A055883, the canonical program `A055883.P11192394736419085831` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055883 has offset 0).

The definition of A055883 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055883.P11192394736419085831

`A000110(row(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055883

/-- `A000110(row(n))*C(row(n), col(n))` -/
def P11192394736419085831.Spec : Prop :=
  ∀ n, P11192394736419085831.a n = A055883 n

theorem P11192394736419085831.correct : P11192394736419085831.Spec := by
  intro n
  simp only [A055883]

end A055883

/-! ## A055883.P10191354759219384319

`A007318(n)*A123081(n)`
-/

namespace A055883.P10191354759219384319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A123081 n

end

end A055883.P10191354759219384319

namespace A055883

/-- `A007318(n)*A123081(n)` -/
def P10191354759219384319.Spec : Prop :=
  ∀ n, P10191354759219384319.a n = A055883 n

/-- Found by the tactic `unfold_references`. -/
theorem P10191354759219384319.correct : P10191354759219384319.Spec := by
  intro n
  simp only [A055883, Nat.add_sub_cancel, A055883.P10191354759219384319.a, A055883.P11192394736419085831.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A007318, A007318.P11755526479805562006.a, A123081, A123081.P8419523467109708900.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A055883

/-! ## A055883.P11789920976491377549

`abs(A130595(n))*A123081(n)`
-/

namespace A055883.P11789920976491377549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| * A123081 n

end

end A055883.P11789920976491377549

namespace A055883

/-- `abs(A130595(n))*A123081(n)` -/
def P11789920976491377549.Spec : Prop :=
  ∀ n, P11789920976491377549.a n = A055883 n

end A055883

/-! ## A055883.P7490016454653707545

`sqrt(A008459(n))*A123081(n)`
-/

namespace A055883.P7490016454653707545
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A123081 n : ℝ)

end

end A055883.P7490016454653707545

namespace A055883

/-- `sqrt(A008459(n))*A123081(n)` -/
def P7490016454653707545.Spec : Prop :=
  ∀ n, P7490016454653707545.a n = (A055883 n : ℝ)

end A055883

/-! ## A055883.P13698455392371651231

`A000110(row(n))*A007318(n)`
-/

namespace A055883.P13698455392371651231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (SequenceMachineLib.triRow n) * A007318 n

end

end A055883.P13698455392371651231

namespace A055883

/-- `A000110(row(n))*A007318(n)` -/
def P13698455392371651231.Spec : Prop :=
  ∀ n, P13698455392371651231.a n = A055883 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13698455392371651231.correct : P13698455392371651231.Spec := by
  sequence_tactic Tactics.offset_window_closers [A055883] [A055883.P13698455392371651231.a, A055883.P11192394736419085831.a] []

end A055883

/-! ## A055883.P12096291727393109109

`A000110(A003056(n))*A007318(n)`
-/

namespace A055883.P12096291727393109109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A003056 n).toNat * A007318 n

end

end A055883.P12096291727393109109

namespace A055883

/-- `A000110(A003056(n))*A007318(n)` -/
def P12096291727393109109.Spec : Prop :=
  ∀ n, P12096291727393109109.a n = A055883 n

end A055883

/-! ## A055883.P2891748403554368264

`A007318(n)*A011971(A057944(n))`
-/

namespace A055883.P2891748403554368264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A011971 (A057944 n).toNat

end

end A055883.P2891748403554368264

namespace A055883

/-- `A007318(n)*A011971(A057944(n))` -/
def P2891748403554368264.Spec : Prop :=
  ∀ n, P2891748403554368264.a n = A055883 n

end A055883

/-! ## A055883.P3369717399420315335

`A007318(n)*A293024(A025581(n)+n)`
-/

namespace A055883.P3369717399420315335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A293024 (A025581 n + (n : ℤ)).toNat

end

end A055883.P3369717399420315335

namespace A055883

/-- `A007318(n)*A293024(A025581(n)+n)` -/
def P3369717399420315335.Spec : Prop :=
  ∀ n, P3369717399420315335.a n = A055883 n

end A055883

/-! ## A055883.P1942405569412370790

`A000110(A002024(n+1)-1)*A007318(n)`
-/

namespace A055883.P1942405569412370790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A002024 (n + 1) - 1).toNat * A007318 n

end

end A055883.P1942405569412370790

namespace A055883

/-- `A000110(A002024(n+1)-1)*A007318(n)` -/
def P1942405569412370790.Spec : Prop :=
  ∀ n, P1942405569412370790.a n = A055883 n

end A055883

/-!
# A055884: Euler transform of partition triangle A008284.

The programs for A055884, there is no canonical definition to state claims against.
-/

/-! ## A055884.P17817368676210591881

`A055889(n+1)-A067898(A269479(n+1))`
-/

namespace A055884.P17817368676210591881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055889 (n + 1) - A067898 (A269479 (n + 1)).toNat

end

end A055884.P17817368676210591881

/-! ## A055884.P3293071046327424975

`A055889(n+1)-A307598(A309651(n+1))`
-/

namespace A055884.P3293071046327424975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055889 (n + 1) - A307598 (A309651 (n + 1)).toNat

end

end A055884.P3293071046327424975

/-! ## A055884.P17500126218286565411

`A055889(n+1)-A000007(A145373(2*n+3))`
-/

namespace A055884.P17500126218286565411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055889 (n + 1) - A000007 (A145373 (2 * n + 3)).toNat

end

end A055884.P17500126218286565411

/-! ## A055884.P6525560311265220018

`A364912(lt[1, A063853(n+3)])`
-/

namespace A055884.P6525560311265220018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063853 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364912 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A055884.P6525560311265220018

/-! ## A055884.P17779447946153094509

`A007720(A107783(n))`
-/

namespace A055884.P17779447946153094509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007720 (A107783 n).toNat

end

end A055884.P17779447946153094509

/-!
# A055885: Euler transform applied twice to partition triangle A008284.

The programs for A055885, there is no canonical definition to state claims against.
-/

/-! ## A055885.P425389463910619840

`round((A091438(n+1)%p?[A159284(n)])^ϕ)`
-/

namespace A055885.P425389463910619840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159284 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Int.tmod (A091438 (n + 1)) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) : ℝ) ^ Real.goldenRatio)

end

end A055885.P425389463910619840

/-! ## A055885.P9091369348528675987

`round((A185284(A091434(n))+A091438(n+1))^ϕ)`
-/

namespace A055885.P9091369348528675987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A185284 (A091434 n).toNat + A091438 (n + 1) : ℝ) ^ Real.goldenRatio)

end

end A055885.P9091369348528675987

/-! ## A055885.P13879062136318390062

`round((A091438(n+1)^A061603(A171435(n+1)))^ϕ)`
-/

namespace A055885.P13879062136318390062
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A091438 (n + 1) : ℚ) ^ (A061603 (A171435 (n + 1)).toNat : ℤ) : ℝ) ^ Real.goldenRatio)

end

end A055885.P13879062136318390062

/-! ## A055885.P14617710902567192152

`round((A091438(n+1)^A061603(A303325(n+1)))^ϕ)`
-/

namespace A055885.P14617710902567192152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((A091438 (n + 1) : ℚ) ^ (A061603 (A303325 (n + 1)).toNat : ℤ) : ℝ) ^ Real.goldenRatio)

end

end A055885.P14617710902567192152

/-! ## A055885.P433882024077702034

`round(A001222(7^A091438(n+1))^ϕ)`
-/

namespace A055885.P433882024077702034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001222 (SequenceMachineLib.roundAway ((7 : ℚ) ^ (A091438 (n + 1) : ℤ))).toNat : ℝ) ^ Real.goldenRatio)

end

end A055885.P433882024077702034

/-!
# A055887: Number of ordered partitions of partitions.

The programs for A055887, there is no canonical definition to state claims against.
-/

/-! ## A055887.P11021195367764038369

`A143141(n)+a(n-1)` with `a(0)=1, a(1)=1`
-/

namespace A055887.P11021195367764038369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A143141 n + a (n - 1)

end

end A055887.P11021195367764038369

/-! ## A055887.P4561404527521561299

`A329385(2^n)`
-/

namespace A055887.P4561404527521561299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329385 (2 ^ n)

end

end A055887.P4561404527521561299

/-!
# A055888: Invert transform of partition triangle A008284.

The programs for A055888, there is no canonical definition to state claims against.
-/

/-! ## A055888.P7117288981893441240

`A208341(n)+A124764(A039755(n))`
-/

namespace A055888.P7117288981893441240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208341 n + A124764 (A039755 n).toNat

end

end A055888.P7117288981893441240

/-! ## A055888.P18086221540987209815

`A062575(A248670(n+1))`
-/

namespace A055888.P18086221540987209815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062575 (A248670 (n + 1)).toNat

end

end A055888.P18086221540987209815

/-! ## A055888.P12056755064897817720

`A072649(A360434(n)^A172236(n+1))`
-/

namespace A055888.P12056755064897817720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072649 (SequenceMachineLib.roundAway ((A360434 n : ℚ) ^ (A172236 (n + 1) : ℤ))).toNat

end

end A055888.P12056755064897817720

/-! ## A055888.P615448219689862999

`A039836(A261763(n))`
-/

namespace A055888.P615448219689862999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039836 (A261763 n).toNat

end

end A055888.P615448219689862999

/-! ## A055888.P13298719123043244299

`A062571(A260613(n))`
-/

namespace A055888.P13298719123043244299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062571 (A260613 n).toNat

end

end A055888.P13298719123043244299

/-!
# A055889: CIK transform of partition triangle A008284.

The programs for A055889, there is no canonical definition to state claims against.
-/

/-! ## A055889.P534410141795658683

`A003056(A003056(∑{d}[A144698(n+4), #]))`
-/

namespace A055889.P534410141795658683
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144698 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A003056 (∑ d ∈ Nat.divisors (f1 n).natAbs, d)).toNat

end

end A055889.P534410141795658683

/-! ## A055889.P1074103426760977112

`A067898(A269479(n+1))+A055884(n+1)`
-/

namespace A055889.P1074103426760977112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067898 (A269479 (n + 1)).toNat + A055884 (n + 1)

end

end A055889.P1074103426760977112

/-! ## A055889.P5480453171726274642

`A307598(A309651(n+1))+A055884(n+1)`
-/

namespace A055889.P5480453171726274642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307598 (A309651 (n + 1)).toNat + A055884 (n + 1)

end

end A055889.P5480453171726274642

/-! ## A055889.P13490457763621502957

`A210790(n+1)-A037824(A235605(n+1))`
-/

namespace A055889.P13490457763621502957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210790 (n + 1) - A037824 (A235605 (n + 1)).toNat

end

end A055889.P13490457763621502957

/-! ## A055889.P9214885584505867717

`A185284(A013609(n))+A055884(n+1)`
-/

namespace A055889.P9214885584505867717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A013609 n).toNat + A055884 (n + 1)

end

end A055889.P9214885584505867717

/-!
# A055890: CIK transform of partition numbers A000041.

The programs for A055890, there is no canonical definition to state claims against.
-/

/-! ## A055890.P13117596190619919819

`∑{d}[floor(sqrt(n²+1)), A095975(#)]`
-/

namespace A055890.P13117596190619919819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.sqrt (n ^ 2 + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A095975 d

end

end A055890.P13117596190619919819

/-! ## A055890.P14836376606384980969

`A000007(n)+∑{d}[n, A095975(#)]`
-/

namespace A055890.P14836376606384980969
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ∑ d ∈ Nat.divisors (f1 n), A095975 d

end

end A055890.P14836376606384980969

/-! ## A055890.P17888110996906877952

`A036987((n+3)*row(n)+1-n)+∑{d}[n, A095975(#)]`
-/

namespace A055890.P17888110996906877952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036987 ((n + 3) * SequenceMachineLib.triRow n + 1 - n) + ∑ d ∈ Nat.divisors (f1 n), A095975 d

end

end A055890.P17888110996906877952

/-!
# A055891: CIK (necklace, indistinct, unlabeled) transform of powers of 2.

The programs for A055891, there is no canonical definition to state claims against.
-/

/-! ## A055891.P6273223883581567031

`lcm(2, A001868(n))-A000031(n)`
-/

namespace A055891.P6273223883581567031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A001868 n) : ℤ) - A000031 n

end

end A055891.P6273223883581567031

/-! ## A055891.P2647702390112481760

`abs(A001868(n)-A000031(A028310(n)))`
-/

namespace A055891.P2647702390112481760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001868 n - A000031 (A028310 n).toNat|

end

end A055891.P2647702390112481760

/-! ## A055891.P11636307516612521263

`A001868(n)-A000031(n)*A057427(n)`
-/

namespace A055891.P11636307516612521263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 n - A000031 n * A057427 n

end

end A055891.P11636307516612521263

/-! ## A055891.P15065825798041550531

`A000038(n)+A001868(n)-A000031(A028310(n))`
-/

namespace A055891.P15065825798041550531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n + (A001868 n - A000031 (A028310 n).toNat)

end

end A055891.P15065825798041550531

/-! ## A055891.P6805062337575334562

`A001868(A028310(n))-A000031(n)-A000038(n)`
-/

namespace A055891.P6805062337575334562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 (A028310 n).toNat - A000031 n - A000038 n

end

end A055891.P6805062337575334562

/-! ## A055891.P11537824052985798805

`A001868(n)-A000031(n)%A001692(n)`
-/

namespace A055891.P11537824052985798805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001868 n - Int.tmod (A000031 n) (A001692 n)

end

end A055891.P11537824052985798805

/-!
# A055892: Also aperiodic partitions of n into k parts.

The programs for A055892, there is no canonical definition to state claims against.
-/

/-! ## A055892.P17501225116949828933

`A317624(A058710(n))+A152815(n)`
-/

namespace A055892.P17501225116949828933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317624 (A058710 n).toNat + A152815 n

end

end A055892.P17501225116949828933

/-! ## A055892.P10880175792608232941

`A123149(n)-A088951(A299905(n))`
-/

namespace A055892.P10880175792608232941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123149 n - A088951 (A299905 n).toNat

end

end A055892.P10880175792608232941

/-! ## A055892.P15523794978009119456

`A123149(n)-A282355(A346061(n))`
-/

namespace A055892.P15523794978009119456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123149 n - A282355 (A346061 n).toNat

end

end A055892.P15523794978009119456

/-! ## A055892.P2195929032727141956

`A185700(n+1)-A088951(A299905(n))`
-/

namespace A055892.P2195929032727141956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185700 (n + 1) - A088951 (A299905 n).toNat

end

end A055892.P2195929032727141956

/-! ## A055892.P16390734636774651664

`A185700(n+1)-A282355(A346061(n))`
-/

namespace A055892.P16390734636774651664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185700 (n + 1) - A282355 (A346061 n).toNat

end

end A055892.P16390734636774651664

/-!
# A055893: Inverse Moebius transform of partition triangle A008284.

The programs for A055893, there is no canonical definition to state claims against.
-/

/-! ## A055893.P11987061924458516631

`A089242(A090170(n+2))`
-/

namespace A055893.P11987061924458516631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089242 (A090170 (n + 2)).toNat

end

end A055893.P11987061924458516631

/-! ## A055893.P11739975719206959734

`A051194(n+1)+A001221(A347811(n))`
-/

namespace A055893.P11739975719206959734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051194 (n + 1) + A001221 (A347811 n).toNat

end

end A055893.P11739975719206959734

/-! ## A055893.P6497219696935714508

`A331083(A330982(n+1)^A331039(n))`
-/

namespace A055893.P6497219696935714508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331083 (SequenceMachineLib.roundAway ((A330982 (n + 1) : ℚ) ^ (A331039 n : ℤ))).toNat

end

end A055893.P6497219696935714508

/-! ## A055893.P14953734295948865600

`A000005(A002024(n+1))^A293298(A173018(n))`
-/

namespace A055893.P14953734295948865600
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000005 (A002024 (n + 1)).toNat : ℚ) ^ (A293298 (A173018 n).toNat : ℤ)

end

end A055893.P14953734295948865600

/-! ## A055893.P17882266973119604710

`A316340(val(1+A126710(n+1), 2))`
-/

namespace A055893.P17882266973119604710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316340 (SequenceMachineLib.valuation (1 + A126710 (n + 1)).toNat 2)

end

end A055893.P17882266973119604710

/-!
# A055894: Inverse Moebius transform of Pascal's triangle A007318.

The programs for A055894, there is no canonical definition to state claims against.
-/

/-! ## A055894.P14581219847960053406

`A000120(A002264(A203330(n+1)))`
-/

namespace A055894.P14581219847960053406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A002264 (A203330 (n + 1)).toNat).toNat

end

end A055894.P14581219847960053406

/-! ## A055894.P1090302119503428071

`A245760(A003156(n+1)+2*A174410(n))`
-/

namespace A055894.P1090302119503428071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245760 (A003156 (n + 1) + 2 * A174410 n).toNat

end

end A055894.P1090302119503428071

/-! ## A055894.P18398979764514015918

`A401733(A013626(n))`
-/

namespace A055894.P18398979764514015918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401733 (A013626 n).toNat

end

end A055894.P18398979764514015918

/-!
# A055895: Inverse Moebius transform of powers of 2.

The programs for A055895, the canonical program `A055895.P2077075893561003355` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055895 has offset 0).

The definition of A055895 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 333 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055895.P15953013711042687223

`∑{d}[n, 2^#]+C(2, n+2)`
-/

namespace A055895.P15953013711042687223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), 2 ^ d + Nat.choose 2 (n + 2)

end

end A055895.P15953013711042687223

namespace A055895

/-- `∑{d}[n, 2^#]+C(2, n+2)` -/
def P15953013711042687223.Spec : Prop :=
  ∀ n, (P15953013711042687223.a n : ℤ) = A055895 n

end A055895

/-! ## A055895.P14862544041812271871

`∑{d}[n, 2^#]+floor(n/(n+2))^n`
-/

namespace A055895.P14862544041812271871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f1 n), 2 ^ d : ℕ) : ℤ) + ⌊(n : ℚ) / (n + 2 : ℚ)⌋ ^ n

end

end A055895.P14862544041812271871

namespace A055895

/-- `∑{d}[n, 2^#]+floor(n/(n+2))^n` -/
def P14862544041812271871.Spec : Prop :=
  ∀ n, P14862544041812271871.a n = A055895 n

end A055895

/-! ## A055895.P4076582012829053155

`gcd(∑{d}[n, 2^#], A130706(n))`
-/

namespace A055895.P4076582012829053155
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), 2 ^ d : ℕ) : ℤ) (A130706 n)

end

end A055895.P4076582012829053155

namespace A055895

/-- `gcd(∑{d}[n, 2^#], A130706(n))` -/
def P4076582012829053155.Spec : Prop :=
  ∀ n, (P4076582012829053155.a n : ℤ) = A055895 n

end A055895

/-! ## A055895.P12757172432140192707

`or(∑{d}[n, 2^#], A000122(n))`
-/

namespace A055895.P12757172432140192707
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((∑ d ∈ Nat.divisors (f1 n), 2 ^ d : ℕ) : ℤ) (A000122 n)

end

end A055895.P12757172432140192707

namespace A055895

/-- `or(∑{d}[n, 2^#], A000122(n))` -/
def P12757172432140192707.Spec : Prop :=
  ∀ n, P12757172432140192707.a n = A055895 n

end A055895

/-! ## A055895.P2077075893561003355

`or(∑{d}[n, 2^#], A011782(n+1))`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055895

/-- `or(∑{d}[n, 2^#], A011782(n+1))` -/
def P2077075893561003355.Spec : Prop :=
  ∀ n, P2077075893561003355.a n = A055895 n

theorem P2077075893561003355.correct : P2077075893561003355.Spec := by
  intro n
  simp only [A055895]

end A055895

/-! ## A055895.P2067506234730149400

`A000007(n)+∑{d}[n, A000079(#)]`
-/

namespace A055895.P2067506234730149400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + ∑ d ∈ Nat.divisors (f1 n), A000079 d

end

end A055895.P2067506234730149400

namespace A055895

/-- `A000007(n)+∑{d}[n, A000079(#)]` -/
def P2067506234730149400.Spec : Prop :=
  ∀ n, P2067506234730149400.a n = A055895 n

end A055895

/-! ## A055895.P6476999895081114383

`or(∑{d}[n, A000079(#)], A000079(n))`
-/

namespace A055895.P6476999895081114383
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (∑ d ∈ Nat.divisors (f1 n), A000079 d) (A000079 n)

end

end A055895.P6476999895081114383

namespace A055895

/-- `or(∑{d}[n, A000079(#)], A000079(n))` -/
def P6476999895081114383.Spec : Prop :=
  ∀ n, P6476999895081114383.a n = A055895 n

end A055895

/-! ## A055895.P4856592645695606923

`A130123(∑[n])+∑{d}[n, A000079(#)]`
-/

namespace A055895.P4856592645695606923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130123 (∑ j ∈ Finset.range (n + 1), f1 j) + ∑ d ∈ Nat.divisors (f2 n), A000079 d

end

end A055895.P4856592645695606923

namespace A055895

/-- `A130123(∑[n])+∑{d}[n, A000079(#)]` -/
def P4856592645695606923.Spec : Prop :=
  ∀ n, P4856592645695606923.a n = A055895 n

end A055895

/-!
# A055896: Exponential transform of Stirling2 triangle A008277.

The programs for A055896, the canonical program `A055896.P8820403017075279631` is in `Seq.B001.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055896 has offset 1).

The definition of A055896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2663 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A055896.P9373465147174869746

`A000110(col(n)+1)*A008277(n+1)`
-/

namespace A055896.P9373465147174869746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (SequenceMachineLib.triCol n + 1) * A008277 (n + 1)

end

end A055896.P9373465147174869746

namespace A055896

/-- `A000110(col(n)+1)*A008277(n+1)` -/
def P9373465147174869746.Spec : Prop :=
  ∀ n, P9373465147174869746.a n = A055896 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9373465147174869746.correct : P9373465147174869746.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A055896] [A055896.P9373465147174869746.a, A055896.P8820403017075279631.a] [A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A002260, A002260.P9170571874073898642.a, A008277, A008277.P17164220654880028597.a]

end A055896

/-! ## A055896.P10969073811291945965

`A008277(1+n)*A011972(A112367(n))`
-/

namespace A055896.P10969073811291945965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (1 + n) * A011972 (A112367 n).toNat

end

end A055896.P10969073811291945965

namespace A055896

/-- `A008277(1+n)*A011972(A112367(n))` -/
def P10969073811291945965.Spec : Prop :=
  ∀ n, P10969073811291945965.a n = A055896 (n + 1)

end A055896

/-! ## A055896.P8820403017075279631

`A000110(A002260(n+1))*A008277(n+1)`

The canonical program, it is in `Seq.B001.C002`.
-/

namespace A055896

/-- `A000110(A002260(n+1))*A008277(n+1)` -/
def P8820403017075279631.Spec : Prop :=
  ∀ n, P8820403017075279631.a n = A055896 (n + 1)

theorem P8820403017075279631.correct : P8820403017075279631.Spec := by
  intro n
  simp only [A055896, Nat.add_sub_cancel]

end A055896

/-! ## A055896.P16892416721979082790

`A000110(A002262(n)+1)*A008277(n+1)`
-/

namespace A055896.P16892416721979082790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A002262 n + 1).toNat * A008277 (n + 1)

end

end A055896.P16892416721979082790

namespace A055896

/-- `A000110(A002262(n)+1)*A008277(n+1)` -/
def P16892416721979082790.Spec : Prop :=
  ∀ n, P16892416721979082790.a n = A055896 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16892416721979082790.correct : P16892416721979082790.Spec := by
  intro n
  simp only [A055896, Nat.add_sub_cancel, A055896.P16892416721979082790.a, A055896.P8820403017075279631.a, A000110, A000110.P10669528326230861424.f1, A000110.P10669528326230861424.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A008277, A008277.P17164220654880028597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A055896

/-! ## A055896.P15127109287722955382

`A008277(n+1)*A285013(A158405(n+1))`
-/

namespace A055896.P15127109287722955382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A285013 (A158405 (n + 1)).toNat

end

end A055896.P15127109287722955382

namespace A055896

/-- `A008277(n+1)*A285013(A158405(n+1))` -/
def P15127109287722955382.Spec : Prop :=
  ∀ n, P15127109287722955382.a n = A055896 (n + 1)

end A055896

/-! ## A055896.P12492164683957536203

`A000110(A349520(2*n+1))*A008277(n+1)`
-/

namespace A055896.P12492164683957536203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A349520 (2 * n + 1)).toNat * A008277 (n + 1)

end

end A055896.P12492164683957536203

namespace A055896

/-- `A000110(A349520(2*n+1))*A008277(n+1)` -/
def P12492164683957536203.Spec : Prop :=
  ∀ n, P12492164683957536203.a n = A055896 (n + 1)

end A055896

/-! ## A055896.P18297897555735086115

`A000110(A002260(n+1))*A048993(A014132(n+1))`
-/

namespace A055896.P18297897555735086115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 (A002260 (n + 1)).toNat * A048993 (A014132 (n + 1)).toNat

end

end A055896.P18297897555735086115

namespace A055896

/-- `A000110(A002260(n+1))*A048993(A014132(n+1))` -/
def P18297897555735086115.Spec : Prop :=
  ∀ n, P18297897555735086115.a n = A055896 (n + 1)

end A055896

/-! ## A055896.P16569227601649714851

`A000110(A002260(n+1))/A002260(n+1)*A321331(n)`
-/

namespace A055896.P16569227601649714851
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000110 (A002260 (n + 1)).toNat : ℚ) / (A002260 (n + 1) : ℚ) * (A321331 n : ℚ)

end

end A055896.P16569227601649714851

namespace A055896

/-- `A000110(A002260(n+1))/A002260(n+1)*A321331(n)` -/
def P16569227601649714851.Spec : Prop :=
  ∀ n, P16569227601649714851.a n = (A055896 (n + 1) : ℚ)

end A055896

/-! ## A055896.P4281719807273918204

`A019538(n+1)/A166350(n+1)*A000110(A002260(n+1))`
-/

namespace A055896.P4281719807273918204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A019538 (n + 1) : ℚ) / (A166350 (n + 1) : ℚ) * (A000110 (A002260 (n + 1)).toNat : ℚ)

end

end A055896.P4281719807273918204

namespace A055896

/-- `A019538(n+1)/A166350(n+1)*A000110(A002260(n+1))` -/
def P4281719807273918204.Spec : Prop :=
  ∀ n, P4281719807273918204.a n = (A055896 (n + 1) : ℚ)

end A055896

/-! ## A055896.P14558377382071281819

`A008277(n+1)*A050315(A099627(n))`
-/

namespace A055896.P14558377382071281819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008277 (n + 1) * A050315 (A099627 n).toNat

end

end A055896.P14558377382071281819

namespace A055896

/-- `A008277(n+1)*A050315(A099627(n))` -/
def P14558377382071281819.Spec : Prop :=
  ∀ n, P14558377382071281819.a n = A055896 (n + 1)

end A055896

/-!
# A055897: a(n) = n*(n-1)^(n-1).

The programs for A055897, the canonical program `A055897.P15855458032712343485` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055897 has offset 1).

The definition of A055897 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*n^n` (program `A055897.P15855458032712343485`, by `A055897.P15855458032712343485.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A055897.P15855458032712343485

`(n+1)*n^n`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055897

/-- `(n+1)*n^n` -/
def P15855458032712343485.Spec : Prop :=
  ∀ n, (P15855458032712343485.a n : ℤ) = A055897 (n + 1)

theorem P15855458032712343485.correct : P15855458032712343485.Spec := by
  intro n
  simp only [A055897, Nat.add_sub_cancel]

end A055897

/-! ## A055897.P9930412279222803758

`∑{#}[n, A055302(C(n+1, 2)+#+1)*(#+1)]`
-/

namespace A055897.P9930412279222803758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A055302 (Nat.choose (n + 1) 2 + (k + 1)) * (k + 1 : ℤ)

end

end A055897.P9930412279222803758

namespace A055897

/-- `∑{#}[n, A055302(C(n+1, 2)+#+1)*(#+1)]` -/
def P9930412279222803758.Spec : Prop :=
  ∀ n, P9930412279222803758.a n = A055897 (n + 1)

end A055897

/-! ## A055897.P16972925557224971255

`lcm(1+n, n^n)`
-/

namespace A055897.P16972925557224971255
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (1 + n) (n ^ n)

end

end A055897.P16972925557224971255

namespace A055897

/-- `lcm(1+n, n^n)` -/
def P16972925557224971255.Spec : Prop :=
  ∀ n, (P16972925557224971255.a n : ℤ) = A055897 (n + 1)

end A055897

/-! ## A055897.P6810590734881390692

`∏{digits}[10^n, #+n]`
-/

namespace A055897.P6810590734881390692
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => x + n).prod

end

end A055897.P6810590734881390692

namespace A055897

/-- `∏{digits}[10^n, #+n]` -/
def P6810590734881390692.Spec : Prop :=
  ∀ n, (P6810590734881390692.a n : ℤ) = A055897 (n + 1)

end A055897

/-! ## A055897.P12020049379626261880

`∑{#}[1, n^(n+#)]`
-/

namespace A055897.P12020049379626261880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), n ^ (n + k)

end

end A055897.P12020049379626261880

namespace A055897

/-- `∑{#}[1, n^(n+#)]` -/
def P12020049379626261880.Spec : Prop :=
  ∀ n, (P12020049379626261880.a n : ℤ) = A055897 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P12020049379626261880.correct : P12020049379626261880.Spec := by
  sequence_tactic Tactics.keepers_merged [A055897] [A055897.P12020049379626261880.f1, A055897.P12020049379626261880.a, A055897.P15855458032712343485.a] []

end A055897

/-! ## A055897.P5559138864601947233

`abs(n^n*xor(n, -1))`
-/

namespace A055897.P5559138864601947233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n ^ n : ℤ) * Int.xor (n : ℤ) (-1)|

end

end A055897.P5559138864601947233

namespace A055897

/-- `abs(n^n*xor(n, -1))` -/
def P5559138864601947233.Spec : Prop :=
  ∀ n, P5559138864601947233.a n = A055897 (n + 1)

end A055897

/-! ## A055897.P2556012040129153606

`(n+1)/tan(acot(n^n))`
-/

namespace A055897.P2556012040129153606
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) / Real.tan (SequenceMachineLib.acot (n ^ n : ℝ))

end

end A055897.P2556012040129153606

namespace A055897

/-- `(n+1)/tan(acot(n^n))` -/
def P2556012040129153606.Spec : Prop :=
  ∀ n, P2556012040129153606.a n = (A055897 (n + 1) : ℝ)

end A055897

/-! ## A055897.P16665973427432254531

`n^n/cot(atan(n+1))`
-/

namespace A055897.P16665973427432254531
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℝ) / Real.cot (Real.arctan (n + 1 : ℝ))

end

end A055897.P16665973427432254531

namespace A055897

/-- `n^n/cot(atan(n+1))` -/
def P16665973427432254531.Spec : Prop :=
  ∀ n, P16665973427432254531.a n = (A055897 (n + 1) : ℝ)

end A055897

/-! ## A055897.P2432927969935346106

`record[A244137(n)]`
-/

namespace A055897.P2432927969935346106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A244137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A055897.P2432927969935346106

namespace A055897

/-- `record[A244137(n)]` -/
def P2432927969935346106.Spec : Prop :=
  ∀ n, P2432927969935346106.a n = A055897 (n + 1)

end A055897

/-! ## A055897.P15260459516559735949

`A066320(∑[n+1])`
-/

namespace A055897.P15260459516559735949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066320 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A055897.P15260459516559735949

namespace A055897

/-- `A066320(∑[n+1])` -/
def P15260459516559735949.Spec : Prop :=
  ∀ n, P15260459516559735949.a n = A055897 (n + 1)

end A055897

/-!
# A055898: Triangle: Number of directed site animals on a square lattice with n+1 total sites and k sites supported in one particular way.

The programs for A055898, there is no canonical definition to state claims against.
-/

/-! ## A055898.P5779467296348276938

`A145904(n)-A102683(A080249(n))`
-/

namespace A055898.P5779467296348276938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145904 n - A102683 (A080249 n).toNat

end

end A055898.P5779467296348276938

/-! ## A055898.P15541681906881462490

`A145904(n)-A294219(A098568(n))`
-/

namespace A055898.P15541681906881462490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145904 n - A294219 (A098568 n).toNat

end

end A055898.P15541681906881462490

/-! ## A055898.P9927784476721181473

`A145904(n)-A107846(A331568(n))`
-/

namespace A055898.P9927784476721181473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145904 n - A107846 (A331568 n).toNat

end

end A055898.P9927784476721181473

/-! ## A055898.P6115139563898544621

`A145904(n)-A107846(A066121(n+1))`
-/

namespace A055898.P6115139563898544621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145904 n - A107846 (A066121 (n + 1)).toNat

end

end A055898.P6115139563898544621

/-!
# A055899: Column 3 of triangle A055898.

The programs for A055899, the canonical program `A055899.P4648728282828084679` is in `Seq.B000.C011`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A055899 has offset 3).

The definition of A055899 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A055899.P4648728282828084679

`ogf((1+2x+4x^2+2x^3+x^4)/(1-5x+8x^2-14x^4+14x^5-8x^7+5x^8-x^9))`

The canonical program, it is in `Seq.B000.C011`.
-/

namespace A055899

/-- `ogf((1+2x+4x^2+2x^3+x^4)/(1-5x+8x^2-14x^4+14x^5-8x^7+5x^8-x^9))` -/
def P4648728282828084679.Spec : Prop :=
  ∀ n, P4648728282828084679.a n = A055899 (n + 3)

theorem P4648728282828084679.correct : P4648728282828084679.Spec := by
  intro n
  simp only [A055899, Nat.add_sub_cancel]

end A055899

/-! ## A055899.P9553596010502180539

`∑[∑[∑[A212578(1+n)]]]`
-/

namespace A055899.P9553596010502180539
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212578 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055899.P9553596010502180539

namespace A055899

/-- `∑[∑[∑[A212578(1+n)]]]` -/
def P9553596010502180539.Spec : Prop :=
  ∀ n, P9553596010502180539.a n = A055899 (n + 3)

end A055899

/-! ## A055899.P9666965078759495960

`∑[A004652(2+n)*A005993(n)]`
-/

namespace A055899.P9666965078759495960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004652 (2 + n) * A005993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055899.P9666965078759495960

namespace A055899

/-- `∑[A004652(2+n)*A005993(n)]` -/
def P9666965078759495960.Spec : Prop :=
  ∀ n, P9666965078759495960.a n = A055899 (n + 3)

end A055899

/-! ## A055899.P6712823635018862104

`∑[∑[A212573(n+2)/2]]`
-/

namespace A055899.P6712823635018862104
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212573 (n + 2) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055899.P6712823635018862104

namespace A055899

/-- `∑[∑[A212573(n+2)/2]]` -/
def P6712823635018862104.Spec : Prop :=
  ∀ n, P6712823635018862104.a n = (A055899 (n + 3) : ℚ)

end A055899

/-! ## A055899.P10989047014938993691

`∑[A005993(n)*A080513(A116940(n))]`
-/

namespace A055899.P10989047014938993691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005993 n * A080513 (A116940 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A055899.P10989047014938993691

namespace A055899

/-- `∑[A005993(n)*A080513(A116940(n))]` -/
def P10989047014938993691.Spec : Prop :=
  ∀ n, P10989047014938993691.a n = A055899 (n + 3)

end A055899

/-! ## A055899.P6383425565380306624

`A055898(A167614(n+2))`
-/

namespace A055899.P6383425565380306624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055898 (A167614 (n + 2)).toNat

end

end A055899.P6383425565380306624

namespace A055899

/-- `A055898(A167614(n+2))` -/
def P6383425565380306624.Spec : Prop :=
  ∀ n, P6383425565380306624.a n = A055899 (n + 3)

end A055899

