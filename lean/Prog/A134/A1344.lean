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
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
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
# A134400: M * A007318, where M = triangle with (1, 1, 2, 3, ...) in the main diagonal and the rest zeros.

The programs for A134400, the canonical program `A134400.P11987528867205997766` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134400 has offset 0).

The definition of A134400 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134400.P11987528867205997766

`2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=2, a(4)=4, a(5)=2`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134400

/-- `2*T(n-1,k)+2*T(n-1,k-1)-T(n-2,k)-2*T(n-2,k-1)-T(row(n)-2, col(n)-2)` -/
def P11987528867205997766.Spec : Prop :=
  ∀ n, P11987528867205997766.a n = A134400 n

theorem P11987528867205997766.correct : P11987528867205997766.Spec := by
  intro n
  simp only [A134400]

end A134400

/-! ## A134400.P17259213946577863797

`C(row(n), col(n))+T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134400.P17259213946577863797
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Nat.choose (SequenceMachineLib.triRow n) (SequenceMachineLib.triCol n) + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A134400.P17259213946577863797

namespace A134400

/-- `C(row(n), col(n))+T(n-1,k)+T(n-1,k-1)` -/
def P17259213946577863797.Spec : Prop :=
  ∀ n, (P17259213946577863797.a n : ℤ) = A134400 n

end A134400

/-! ## A134400.P11473372848656564445

`A007318(n)+T(n-1,k-1)+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134400.P11473372848656564445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  A007318 n + SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A134400.P11473372848656564445

namespace A134400

/-- `A007318(n)+T(n-1,k-1)+T(n-1,k)` -/
def P11473372848656564445.Spec : Prop :=
  ∀ n, P11473372848656564445.a n = A134400 n

end A134400

/-! ## A134400.P4453790358243503458

`abs(A130595(n))+T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A134400.P4453790358243503458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  |A130595 n| + (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n)

end

end A134400.P4453790358243503458

namespace A134400

/-- `abs(A130595(n))+T(n-1,k)+T(n-1,k-1)` -/
def P4453790358243503458.Spec : Prop :=
  ∀ n, P4453790358243503458.a n = A134400 n

end A134400

/-! ## A134400.P9990669175447121222

`A028310(row(n))*A007318(n)`
-/

namespace A134400.P9990669175447121222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.triRow n) * A007318 n

end

end A134400.P9990669175447121222

namespace A134400

/-- `A028310(row(n))*A007318(n)` -/
def P9990669175447121222.Spec : Prop :=
  ∀ n, P9990669175447121222.a n = A134400 n

end A134400

/-! ## A134400.P7996304622539731992

`∑[char[A253145(n)]]*A007318(n)`
-/

namespace A134400.P7996304622539731992
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A007318 n

end

end A134400.P7996304622539731992

namespace A134400

/-- `∑[char[A253145(n)]]*A007318(n)` -/
def P7996304622539731992.Spec : Prop :=
  ∀ n, P7996304622539731992.a n = A134400 n

end A134400

/-! ## A134400.P9241527336962231719

`row(A000124(row(n)))*A007318(n)`
-/

namespace A134400.P9241527336962231719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow (A000124 (SequenceMachineLib.triRow n)).toNat : ℤ) * A007318 n

end

end A134400.P9241527336962231719

namespace A134400

/-- `row(A000124(row(n)))*A007318(n)` -/
def P9241527336962231719.Spec : Prop :=
  ∀ n, P9241527336962231719.a n = A134400 n

end A134400

/-! ## A134400.P4511831047456431968

`A003056(abs(1-n)+1)*A007318(n)`
-/

namespace A134400.P4511831047456431968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (|1 - (n : ℤ)| + 1).toNat * A007318 n

end

end A134400.P4511831047456431968

namespace A134400

/-- `A003056(abs(1-n)+1)*A007318(n)` -/
def P4511831047456431968.Spec : Prop :=
  ∀ n, P4511831047456431968.a n = A134400 n

end A134400

/-! ## A134400.P11292912296662538227

`(n%A122797(n+1)+1)*A007318(n)`
-/

namespace A134400.P11292912296662538227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod (n : ℤ) (A122797 (n + 1)) + 1) * A007318 n

end

end A134400.P11292912296662538227

namespace A134400

/-- `(n%A122797(n+1)+1)*A007318(n)` -/
def P11292912296662538227.Spec : Prop :=
  ∀ n, P11292912296662538227.a n = A134400 n

end A134400

/-! ## A134400.P18111942240929711886

`A007318(n)*A028310(A003056(n))`
-/

namespace A134400.P18111942240929711886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A028310 (A003056 n).toNat

end

end A134400.P18111942240929711886

namespace A134400

/-- `A007318(n)*A028310(A003056(n))` -/
def P18111942240929711886.Spec : Prop :=
  ∀ n, P18111942240929711886.a n = A134400 n

end A134400

/-! ## A134400.P15236678290640391287

`A007318(n)*A007318(A057944(n)+1)`
-/

namespace A134400.P15236678290640391287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A007318 (A057944 n + 1).toNat

end

end A134400.P15236678290640391287

namespace A134400

/-- `A007318(n)*A007318(A057944(n)+1)` -/
def P15236678290640391287.Spec : Prop :=
  ∀ n, P15236678290640391287.a n = A134400 n

end A134400

/-! ## A134400.P14642984212362193015

`ceil(A134059(n)/3)*A028310(A003056(n))`
-/

namespace A134400.P14642984212362193015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A134059 n : ℚ) / 3⌉ * A028310 (A003056 n).toNat

end

end A134400.P14642984212362193015

namespace A134400

/-- `ceil(A134059(n)/3)*A028310(A003056(n))` -/
def P14642984212362193015.Spec : Prop :=
  ∀ n, P14642984212362193015.a n = A134400 n

end A134400

/-! ## A134400.P16947663422199347806

`ceil(A135087(n)/4)*A028310(A003056(n))`
-/

namespace A134400.P16947663422199347806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135087 n : ℚ) / 4⌉ * A028310 (A003056 n).toNat

end

end A134400.P16947663422199347806

namespace A134400

/-- `ceil(A135087(n)/4)*A028310(A003056(n))` -/
def P16947663422199347806.Spec : Prop :=
  ∀ n, P16947663422199347806.a n = A134400 n

end A134400

/-! ## A134400.P4499472187312818202

`ceil(A135089(n)/5)*A028310(A003056(n))`
-/

namespace A134400.P4499472187312818202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A135089 n : ℚ) / 5⌉ * A028310 (A003056 n).toNat

end

end A134400.P4499472187312818202

namespace A134400

/-- `ceil(A135089(n)/5)*A028310(A003056(n))` -/
def P4499472187312818202.Spec : Prop :=
  ∀ n, P4499472187312818202.a n = A134400 n

end A134400

/-! ## A134400.P3083122133718711854

`A007318(n)*A003056(A004016(n)%2+n)`
-/

namespace A134400.P3083122133718711854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A003056 (Int.tmod (A004016 n) 2 + (n : ℤ)).toNat

end

end A134400.P3083122133718711854

namespace A134400

/-- `A007318(n)*A003056(A004016(n)%2+n)` -/
def P3083122133718711854.Spec : Prop :=
  ∀ n, P3083122133718711854.a n = A134400 n

end A134400

/-! ## A134400.P13061526875356246536

`A134059(A028310(n))/3*A028310(A003056(n))`
-/

namespace A134400.P13061526875356246536
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134059 (A028310 n).toNat : ℚ) / 3 * (A028310 (A003056 n).toNat : ℚ)

end

end A134400.P13061526875356246536

namespace A134400

/-- `A134059(A028310(n))/3*A028310(A003056(n))` -/
def P13061526875356246536.Spec : Prop :=
  ∀ n, P13061526875356246536.a n = (A134400 n : ℚ)

end A134400

/-! ## A134400.P14831553883757042638

`(A285118(n)+A285116(n))*A028310(A003056(n))`
-/

namespace A134400.P14831553883757042638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A285118 n + A285116 n) * A028310 (A003056 n).toNat

end

end A134400.P14831553883757042638

namespace A134400

/-- `(A285118(n)+A285116(n))*A028310(A003056(n))` -/
def P14831553883757042638.Spec : Prop :=
  ∀ n, P14831553883757042638.a n = A134400 n

end A134400

/-! ## A134400.P9255120425507003641

`(A028276(n)-A028263(n))*A028310(A003056(n))`
-/

namespace A134400.P9255120425507003641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A028276 n - A028263 n) * A028310 (A003056 n).toNat

end

end A134400.P9255120425507003641

namespace A134400

/-- `(A028276(n)-A028263(n))*A028310(A003056(n))` -/
def P9255120425507003641.Spec : Prop :=
  ∀ n, P9255120425507003641.a n = A134400 n

end A134400

/-! ## A134400.P4544522463466210634

`A007318(A038722(n+1)-A025581(n))*A007318(n)`
-/

namespace A134400.P4544522463466210634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (A038722 (n + 1) - A025581 n).toNat * A007318 n

end

end A134400.P4544522463466210634

namespace A134400

/-- `A007318(A038722(n+1)-A025581(n))*A007318(n)` -/
def P4544522463466210634.Spec : Prop :=
  ∀ n, P4544522463466210634.a n = A134400 n

end A134400

/-! ## A134400.P12886922160686811965

`A007318(n)*A074650(C(row(n), 2)+1)`
-/

namespace A134400.P12886922160686811965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A074650 (Nat.choose (SequenceMachineLib.triRow n) 2 + 1)

end

end A134400.P12886922160686811965

namespace A134400

/-- `A007318(n)*A074650(C(row(n), 2)+1)` -/
def P12886922160686811965.Spec : Prop :=
  ∀ n, P12886922160686811965.a n = A134400 n

end A134400

/-!
# A134401: Row sums of triangle A134400.

The programs for A134401, the canonical program `A134401.P5250710606957478691` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134401 has offset 0).

The definition of A134401 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134401.P6326170451077961155

`ogf((1-2x+4x^2)/(1-4x+4x^2))`
-/

namespace A134401.P6326170451077961155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 4] [1, -4, 4] n

end

end A134401.P6326170451077961155

namespace A134401

/-- `ogf((1-2x+4x^2)/(1-4x+4x^2))` -/
def P6326170451077961155.Spec : Prop :=
  ∀ n, P6326170451077961155.a n = A134401 n

/-- Found by the tactic `generating_function`. -/
theorem P6326170451077961155.correct : P6326170451077961155.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134401, Nat.add_sub_cancel, A134401.P6326170451077961155.a, A134401.P5250710606957478691.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A134401

/-! ## A134401.P5250710606957478691

`4*a(n-1)-4*a(n-2)` with `a(0)=1, a(1)=2, a(2)=8`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134401

/-- `4*a(n-1)-4*a(n-2)` -/
def P5250710606957478691.Spec : Prop :=
  ∀ n, P5250710606957478691.a n = A134401 n

theorem P5250710606957478691.correct : P5250710606957478691.Spec := by
  intro n
  simp only [A134401]

end A134401

/-! ## A134401.P471578479475889490

`n*gcd(2, T(n-1,k+1))^n` with `a(0)=1`
-/

namespace A134401.P471578479475889490
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * Nat.gcd 2 (SequenceMachineLib.triUpRight a n) ^ n

end

end A134401.P471578479475889490

namespace A134401

/-- `n*gcd(2, T(n-1,k+1))^n` -/
def P471578479475889490.Spec : Prop :=
  ∀ n, (P471578479475889490.a n : ℤ) = A134401 n

end A134401

/-! ## A134401.P1813670373356892942

`2^n*ceil(abs(γ-n))`
-/

namespace A134401.P1813670373356892942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * ⌈|Real.eulerMascheroniConstant - (n : ℝ)|⌉

end

end A134401.P1813670373356892942

namespace A134401

/-- `2^n*ceil(abs(γ-n))` -/
def P1813670373356892942.Spec : Prop :=
  ∀ n, P1813670373356892942.a n = A134401 n

end A134401

/-! ## A134401.P1279407659735218615

`C(2, n+2)+n*2^n`
-/

namespace A134401.P1279407659735218615
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2) + n * 2 ^ n

end

end A134401.P1279407659735218615

namespace A134401

/-- `C(2, n+2)+n*2^n` -/
def P1279407659735218615.Spec : Prop :=
  ∀ n, (P1279407659735218615.a n : ℤ) = A134401 n

end A134401

/-! ## A134401.P414052830502555125

`∑{#}[2*n, (1-(-1)^#)^n]`
-/

namespace A134401.P414052830502555125
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (1 - (-1) ^ k) ^ n

end

end A134401.P414052830502555125

namespace A134401

/-- `∑{#}[2*n, (1-(-1)^#)^n]` -/
def P414052830502555125.Spec : Prop :=
  ∀ n, P414052830502555125.a n = A134401 n

end A134401

/-! ## A134401.P11248839375322759662

`2*a(n-1)+2^n` with `a(0)=1, a(1)=2`
-/

namespace A134401.P11248839375322759662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) + 2 ^ n

end

end A134401.P11248839375322759662

namespace A134401

/-- `2*a(n-1)+2^n` -/
def P11248839375322759662.Spec : Prop :=
  ∀ n, (P11248839375322759662.a n : ℤ) = A134401 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11248839375322759662.correct : P11248839375322759662.Spec := by
  sequence_tactic Tactics.keepers_merged [A134401] [A134401.P11248839375322759662.a, A134401.P5250710606957478691.a] []

end A134401

/-! ## A134401.P6513676505457014764

`record[abs(floor((n-1)*2^(n-1)))]`
-/

namespace A134401.P6513676505457014764
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |⌊((n : ℤ) - 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)⌋|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134401.P6513676505457014764

namespace A134401

/-- `record[abs(floor((n-1)*2^(n-1)))]` -/
def P6513676505457014764.Spec : Prop :=
  ∀ n, P6513676505457014764.a n = A134401 n

end A134401

/-! ## A134401.P7520432996340119607

`2*a(n-1)/(1-1/n)` with `a(0)=1, a(1)=2`
-/

namespace A134401.P7520432996340119607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  2 * a (n - 1) / (1 - 1 / (n : ℚ))

end

end A134401.P7520432996340119607

namespace A134401

/-- `2*a(n-1)/(1-1/n)` -/
def P7520432996340119607.Spec : Prop :=
  ∀ n, P7520432996340119607.a n = (A134401 n : ℚ)

end A134401

/-! ## A134401.P5900285971588430518

`4*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=2, a(2)=8`
-/

namespace A134401.P5900285971588430518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 8] fun n a =>
  4 * (a (n - 1) - a (n - 2))

end

end A134401.P5900285971588430518

namespace A134401

/-- `4*(a(n-1)-a(n-2))` -/
def P5900285971588430518.Spec : Prop :=
  ∀ n, P5900285971588430518.a n = A134401 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5900285971588430518.correct : P5900285971588430518.Spec := by
  intro n
  simp only [A134401, Nat.add_sub_cancel, A134401.P5900285971588430518.a, A134401.P5250710606957478691.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134401

/-! ## A134401.P8927305773753054863

`a(n-1)+a(n-1)+2^n` with `a(0)=1, a(1)=2`
-/

namespace A134401.P8927305773753054863
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (a (n - 1) + 2 ^ n)

end

end A134401.P8927305773753054863

namespace A134401

/-- `a(n-1)+a(n-1)+2^n` -/
def P8927305773753054863.Spec : Prop :=
  ∀ n, (P8927305773753054863.a n : ℤ) = A134401 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8927305773753054863.correct : P8927305773753054863.Spec := by
  sequence_tactic Tactics.keepers_merged [A134401] [A134401.P8927305773753054863.a, A134401.P5250710606957478691.a] []

end A134401

/-! ## A134401.P1886621162379146507

`a(n-1)/(1-(1/n+1)/2)` with `a(0)=1, a(1)=2`
-/

namespace A134401.P1886621162379146507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) / (1 - (1 / (n : ℚ) + 1) / 2)

end

end A134401.P1886621162379146507

namespace A134401

/-- `a(n-1)/(1-(1/n+1)/2)` -/
def P1886621162379146507.Spec : Prop :=
  ∀ n, P1886621162379146507.a n = (A134401 n : ℚ)

end A134401

/-! ## A134401.P13469658643064149245

`record[A097064(n)+1]-1`
-/

namespace A134401.P13469658643064149245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A134401.P13469658643064149245

namespace A134401

/-- `record[A097064(n)+1]-1` -/
def P13469658643064149245.Spec : Prop :=
  ∀ n, P13469658643064149245.a n = A134401 n

end A134401

/-! ## A134401.P8216302995653651372

`or(C(2, n²), A036289(n))`
-/

namespace A134401.P8216302995653651372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (Nat.choose 2 (n ^ 2) : ℤ) (A036289 n)

end

end A134401.P8216302995653651372

namespace A134401

/-- `or(C(2, n²), A036289(n))` -/
def P8216302995653651372.Spec : Prop :=
  ∀ n, P8216302995653651372.a n = A134401 n

end A134401

/-! ## A134401.P1737493073860610952

`A097064((n+1)%(2*n+1))`
-/

namespace A134401.P1737493073860610952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097064 ((n + 1) % (2 * n + 1))

end

end A134401.P1737493073860610952

namespace A134401

/-- `A097064((n+1)%(2*n+1))` -/
def P1737493073860610952.Spec : Prop :=
  ∀ n, P1737493073860610952.a n = A134401 n

end A134401

/-! ## A134401.P2671692681337455745

`A057711(n+1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A134401.P2671692681337455745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A057711 (n + 1) + a (n - 1)

end

end A134401.P2671692681337455745

namespace A134401

/-- `A057711(n+1)+a(n-1)` -/
def P2671692681337455745.Spec : Prop :=
  ∀ n, P2671692681337455745.a n = A134401 n

end A134401

/-! ## A134401.P14241654692483191292

`A129952(n+1)+a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A134401.P14241654692483191292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A129952 (n + 1) + a (n - 1)

end

end A134401.P14241654692483191292

namespace A134401

/-- `A129952(n+1)+a(n-1)` -/
def P14241654692483191292.Spec : Prop :=
  ∀ n, P14241654692483191292.a n = A134401 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14241654692483191292.correct : P14241654692483191292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134401] [A134401.P14241654692483191292.a, A134401.P5250710606957478691.a] [A129952, A129952.P17553488655830504930.a]

end A134401

/-! ## A134401.P8128762155550752500

`A093968(A004277(n))`
-/

namespace A134401.P8128762155550752500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093968 (A004277 n).toNat

end

end A134401.P8128762155550752500

namespace A134401

/-- `A093968(A004277(n))` -/
def P8128762155550752500.Spec : Prop :=
  ∀ n, P8128762155550752500.a n = A134401 n

end A134401

/-! ## A134401.P7907636975297079550

`A036289(n)+A000007(n)`
-/

namespace A134401.P7907636975297079550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036289 n + A000007 n

end

end A134401.P7907636975297079550

namespace A134401

/-- `A036289(n)+A000007(n)` -/
def P7907636975297079550.Spec : Prop :=
  ∀ n, P7907636975297079550.a n = A134401 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P7907636975297079550.correct : P7907636975297079550.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A134401, Nat.add_sub_cancel, A134401.P7907636975297079550.a, A134401.P5250710606957478691.a, A000007, A000007.P6599383543502402472.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      simp only [A134401, Nat.add_sub_cancel, A134401.P7907636975297079550.a, A134401.P5250710606957478691.a, A000007, A000007.P6599383543502402472.a, A036289, A036289.P13525419631139213940.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A134401

/-! ## A134401.P15663626333526734176

`A057428(n)+A002064(n)`
-/

namespace A134401.P15663626333526734176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A002064 n

end

end A134401.P15663626333526734176

namespace A134401

/-- `A057428(n)+A002064(n)` -/
def P15663626333526734176.Spec : Prop :=
  ∀ n, P15663626333526734176.a n = A134401 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15663626333526734176.correct : P15663626333526734176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134401] [A134401.P15663626333526734176.a, A134401.P5250710606957478691.a] [A002064, A002064.P16424863031535762998.a, A057428, A057428.P8574537373872850588.a]

end A134401

/-!
# A134402: Triangle read by rows, for n > 0, n zeros followed by n.

The programs for A134402, the canonical program `A134402.P15704923564099937670` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134402 has offset 0).

The definition of A134402 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134402.P9093480243561766650

`col(n)%(3^T(n-1,k-1))` with `a(0)=1`
-/

namespace A134402.P9093480243561766650
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triCol n % 3 ^ SequenceMachineLib.triUpLeft a n

end

end A134402.P9093480243561766650

namespace A134402

/-- `col(n)%(3^T(n-1,k-1))` -/
def P9093480243561766650.Spec : Prop :=
  ∀ n, (P9093480243561766650.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P17467853687619152406

`row(n)%(3^T(n-1,k-1))` with `a(0)=1`
-/

namespace A134402.P17467853687619152406
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow n % 3 ^ SequenceMachineLib.triUpLeft a n

end

end A134402.P17467853687619152406

namespace A134402

/-- `row(n)%(3^T(n-1,k-1))` -/
def P17467853687619152406.Spec : Prop :=
  ∀ n, (P17467853687619152406.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P385408428846084277

`ceil(sqrt(col(n)*T(n-1,k-1)))` with `a(0)=1`
-/

namespace A134402.P385408428846084277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt ((SequenceMachineLib.triCol n : ℤ) * SequenceMachineLib.triUpLeft a n : ℝ)⌉

end

end A134402.P385408428846084277

namespace A134402

/-- `ceil(sqrt(col(n)*T(n-1,k-1)))` -/
def P385408428846084277.Spec : Prop :=
  ∀ n, P385408428846084277.a n = A134402 n

end A134402

/-! ## A134402.P11733978486300030251

`ceil(sqrt(row(n)*T(n-1,k-1)))` with `a(0)=1`
-/

namespace A134402.P11733978486300030251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈Real.sqrt ((SequenceMachineLib.triRow n : ℤ) * SequenceMachineLib.triUpLeft a n : ℝ)⌉

end

end A134402.P11733978486300030251

namespace A134402

/-- `ceil(sqrt(row(n)*T(n-1,k-1)))` -/
def P11733978486300030251.Spec : Prop :=
  ∀ n, P11733978486300030251.a n = A134402 n

end A134402

/-! ## A134402.P15704923564099937670

`Δ[row(n)]+T(n-1,k-1)` with `a(0)=1, a(1)=0, a(2)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134402

/-- `Δ[row(n)]+T(n-1,k-1)` -/
def P15704923564099937670.Spec : Prop :=
  ∀ n, P15704923564099937670.a n = A134402 n

theorem P15704923564099937670.correct : P15704923564099937670.Spec := by
  intro n
  simp only [A134402]

end A134402

/-! ## A134402.P9086265803530002096

`ceil(T(n-1,k-1)/n)*col(n)` with `a(0)=1`
-/

namespace A134402.P9086265803530002096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌈((SequenceMachineLib.triUpLeft a n : ℤ) : ℚ) / (n : ℚ)⌉ * (SequenceMachineLib.triCol n : ℤ)

end

end A134402.P9086265803530002096

namespace A134402

/-- `ceil(T(n-1,k-1)/n)*col(n)` -/
def P9086265803530002096.Spec : Prop :=
  ∀ n, P9086265803530002096.a n = A134402 n

end A134402

/-! ## A134402.P7913141851312426603

`round(sqrt(∑[abs(T(n-1,k))]*T(n-1,k-1)))` with `a(0)=1`
-/

namespace A134402.P7913141851312426603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.roundAway (Real.sqrt (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * SequenceMachineLib.triUpLeft a n : ℝ))

end

end A134402.P7913141851312426603

namespace A134402

/-- `round(sqrt(∑[abs(T(n-1,k))]*T(n-1,k-1)))` -/
def P7913141851312426603.Spec : Prop :=
  ∀ n, P7913141851312426603.a n = A134402 n

end A134402

/-! ## A134402.P4326284728732823422

`abs(Δ[T(n-1,k)+1])-1` with `a(0)=0, a(1)=2`
-/

namespace A134402.P4326284728732823422
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  SequenceMachineLib.triUp f1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ)| - 1

end

end A134402.P4326284728732823422

namespace A134402

/-- `abs(Δ[T(n-1,k)+1])-1` -/
def P4326284728732823422.Spec : Prop :=
  ∀ n, P4326284728732823422.a n = A134402 n

end A134402

/-! ## A134402.P5039885887692073232

`floor(root(2*T(n-1,k-1)*n, 3))` with `a(0)=1`
-/

namespace A134402.P5039885887692073232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(2 * SequenceMachineLib.triUpLeft a n * (n : ℤ) : ℝ) ^ (1 / (3 : ℝ))⌋

end

end A134402.P5039885887692073232

namespace A134402

/-- `floor(root(2*T(n-1,k-1)*n, 3))` -/
def P5039885887692073232.Spec : Prop :=
  ∀ n, P5039885887692073232.a n = A134402 n

end A134402

/-! ## A134402.P7085145778140651052

`floor(log2(1+Δ[2^row(n)]))`
-/

namespace A134402.P7085145778140651052
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (1 + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))).toNat

end

end A134402.P7085145778140651052

namespace A134402

/-- `floor(log2(1+Δ[2^row(n)]))` -/
def P7085145778140651052.Spec : Prop :=
  ∀ n, (P7085145778140651052.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P16443527808920166839

`col(n)*T(T(n-1,k+1), T(T(n-1,k+1), T(n-1,k-1)))` with `a(0)=1`
-/

namespace A134402.P16443527808920166839
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triCol n * SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) : ℕ) : ℤ)

end

end A134402.P16443527808920166839

namespace A134402

/-- `col(n)*T(T(n-1,k+1), T(T(n-1,k+1), T(n-1,k-1)))` -/
def P16443527808920166839.Spec : Prop :=
  ∀ n, (P16443527808920166839.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P3285564966750638038

`row(n)*T(T(n-1,k+1), T(T(n-1,k+1), T(n-1,k-1)))` with `a(0)=1`
-/

namespace A134402.P3285564966750638038
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow n * SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) : ℕ) : ℤ)

end

end A134402.P3285564966750638038

namespace A134402

/-- `row(n)*T(T(n-1,k+1), T(T(n-1,k+1), T(n-1,k-1)))` -/
def P3285564966750638038.Spec : Prop :=
  ∀ n, (P3285564966750638038.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P16754854863279624498

`col(n)*T(T(T(n-1,k-1), T(n-1,k)), T(n-1,k))` with `a(0)=1`
-/

namespace A134402.P16754854863279624498
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triCol n * SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ)

end

end A134402.P16754854863279624498

namespace A134402

/-- `col(n)*T(T(T(n-1,k-1), T(n-1,k)), T(n-1,k))` -/
def P16754854863279624498.Spec : Prop :=
  ∀ n, (P16754854863279624498.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P10129302081766744857

`row(n)*T(T(T(n-1,k-1), T(n-1,k)), T(n-1,k))` with `a(0)=1`
-/

namespace A134402.P10129302081766744857
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow n * SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) : ℕ) : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ)

end

end A134402.P10129302081766744857

namespace A134402

/-- `row(n)*T(T(T(n-1,k-1), T(n-1,k)), T(n-1,k))` -/
def P10129302081766744857.Spec : Prop :=
  ∀ n, (P10129302081766744857.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P7311769190118177636

`1-Δ[1+gcd(T(n-1,k), T(n,k-1))]` with `a(0)=0, a(1)=0`
-/

namespace A134402.P7311769190118177636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n f1 =>
  1 + Nat.gcd (SequenceMachineLib.triUp f1 n) (SequenceMachineLib.triLeft f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A134402.P7311769190118177636

namespace A134402

/-- `1-Δ[1+gcd(T(n-1,k), T(n,k-1))]` -/
def P7311769190118177636.Spec : Prop :=
  ∀ n, P7311769190118177636.a n = A134402 n

end A134402

/-! ## A134402.P5530998574904111832

`(col(abs(1-n))+1)*Δ[row(n)]`
-/

namespace A134402.P5530998574904111832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol |1 - (n : ℤ)|.toNat + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A134402.P5530998574904111832

namespace A134402

/-- `(col(abs(1-n))+1)*Δ[row(n)]` -/
def P5530998574904111832.Spec : Prop :=
  ∀ n, P5530998574904111832.a n = A134402 n

end A134402

/-! ## A134402.P11197349721310941607

`(1-T(T(n-1,k-1), 2*T(n-1,k-1)))*col(n)` with `a(0)=1`
-/

namespace A134402.P11197349721310941607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (2 * SequenceMachineLib.triUpLeft a n)) * (SequenceMachineLib.triCol n : ℤ)

end

end A134402.P11197349721310941607

namespace A134402

/-- `(1-T(T(n-1,k-1), 2*T(n-1,k-1)))*col(n)` -/
def P11197349721310941607.Spec : Prop :=
  ∀ n, P11197349721310941607.a n = A134402 n

end A134402

/-! ## A134402.P2536627301962062981

`(1-T(T(n-1,k-1), 2*T(n-1,k-1)))*row(n)` with `a(0)=1`
-/

namespace A134402.P2536627301962062981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (2 * SequenceMachineLib.triUpLeft a n)) * (SequenceMachineLib.triRow n : ℤ)

end

end A134402.P2536627301962062981

namespace A134402

/-- `(1-T(T(n-1,k-1), 2*T(n-1,k-1)))*row(n)` -/
def P2536627301962062981.Spec : Prop :=
  ∀ n, P2536627301962062981.a n = A134402 n

end A134402

/-! ## A134402.P14485028479204304131

`T(1, T(n-1,k)+row(n)-T(n-1,k-1))+T(n-1,k-1)` with `a(0)=1`
-/

namespace A134402.P14485028479204304131
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triUp a n + SequenceMachineLib.triRow n : ℤ) - ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ)) + SequenceMachineLib.triUpLeft a n

end

end A134402.P14485028479204304131

namespace A134402

/-- `T(1, T(n-1,k)+row(n)-T(n-1,k-1))+T(n-1,k-1)` -/
def P14485028479204304131.Spec : Prop :=
  ∀ n, (P14485028479204304131.a n : ℤ) = A134402 n

end A134402

/-! ## A134402.P8713796152648134655

`col(n)*T(col(n)-row(n), T(n-1,k+1))` with `a(0)=1`
-/

namespace A134402.P8713796152648134655
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triCol n * SequenceMachineLib.triAt a ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ)

end

end A134402.P8713796152648134655

namespace A134402

/-- `col(n)*T(col(n)-row(n), T(n-1,k+1))` -/
def P8713796152648134655.Spec : Prop :=
  ∀ n, (P8713796152648134655.a n : ℤ) = A134402 n

end A134402

/-!
# A134403: Triangle read by rows: row n consists of (n, n, (n+1), (n+2), (n+3), ...).

The programs for A134403, the canonical program `A134403.P11268712443066889151` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134403 has offset 0).

The definition of A134403 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134403.P9760453820235276027

`row(C(col(n), 2))+row(n)`
-/

namespace A134403.P9760453820235276027
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (SequenceMachineLib.triCol n) 2) + SequenceMachineLib.triRow n

end

end A134403.P9760453820235276027

namespace A134403

/-- `row(C(col(n), 2))+row(n)` -/
def P9760453820235276027.Spec : Prop :=
  ∀ n, (P9760453820235276027.a n : ℤ) = A134403 n

end A134403

/-! ## A134403.P1179104769469989127

`row(n-2*col(n))+col(n)`
-/

namespace A134403.P1179104769469989127
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((n : ℤ) - (2 * SequenceMachineLib.triCol n : ℤ)).toNat + SequenceMachineLib.triCol n

end

end A134403.P1179104769469989127

namespace A134403

/-- `row(n-2*col(n))+col(n)` -/
def P1179104769469989127.Spec : Prop :=
  ∀ n, (P1179104769469989127.a n : ℤ) = A134403 n

end A134403

/-! ## A134403.P6529195904326650071

`max(row(n)+col(n)-1, row(n))`
-/

namespace A134403.P6529195904326650071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - 1) (SequenceMachineLib.triRow n : ℤ)

end

end A134403.P6529195904326650071

namespace A134403

/-- `max(row(n)+col(n)-1, row(n))` -/
def P6529195904326650071.Spec : Prop :=
  ∀ n, P6529195904326650071.a n = A134403 n

end A134403

/-! ## A134403.P2085538914092279137

`char[∑[n]]-1+row(n)+col(n)`
-/

namespace A134403.P2085538914092279137
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - 1 + (SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ)

end

end A134403.P2085538914092279137

namespace A134403

/-- `char[∑[n]]-1+row(n)+col(n)` -/
def P2085538914092279137.Spec : Prop :=
  ∀ n, P2085538914092279137.a n = A134403 n

end A134403

/-! ## A134403.P4767395785101320729

`row(n-col(n)-col(n))+col(n)`
-/

namespace A134403.P4767395785101320729
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triCol n : ℤ)).toNat + SequenceMachineLib.triCol n

end

end A134403.P4767395785101320729

namespace A134403

/-- `row(n-col(n)-col(n))+col(n)` -/
def P4767395785101320729.Spec : Prop :=
  ∀ n, (P4767395785101320729.a n : ℤ) = A134403 n

end A134403

/-! ## A134403.P1728635520188347213

`char[∑[n]]-(C(row(n), 2)+1)+n`
-/

namespace A134403.P1728635520188347213
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - (Nat.choose (SequenceMachineLib.triRow n) 2 + 1 : ℤ) + (n : ℤ)

end

end A134403.P1728635520188347213

namespace A134403

/-- `char[∑[n]]-(C(row(n), 2)+1)+n` -/
def P1728635520188347213.Spec : Prop :=
  ∀ n, P1728635520188347213.a n = A134403 n

end A134403

/-! ## A134403.P10386834858829036055

`row(n)+floor(n*col(n)/(n+1))`
-/

namespace A134403.P10386834858829036055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) + ⌊(n * SequenceMachineLib.triCol n : ℚ) / (n + 1 : ℚ)⌋

end

end A134403.P10386834858829036055

namespace A134403

/-- `row(n)+floor(n*col(n)/(n+1))` -/
def P10386834858829036055.Spec : Prop :=
  ∀ n, P10386834858829036055.a n = A134403 n

end A134403

/-! ## A134403.P4455557651427200918

`2*row(n)-(round(sqrt(2*n))-col(n))`
-/

namespace A134403.P4455557651427200918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) - (SequenceMachineLib.triCol n : ℤ))

end

end A134403.P4455557651427200918

namespace A134403

/-- `2*row(n)-(round(sqrt(2*n))-col(n))` -/
def P4455557651427200918.Spec : Prop :=
  ∀ n, P4455557651427200918.a n = A134403 n

end A134403

/-! ## A134403.P10754172171154517294

`T(n,k-1)+(T(n-1,k)-T(n,k-1))*(T(n-1,k)-T(n-2,k))+1` with `a(0)=0, a(1)=1, a(2)=1`
-/

namespace A134403.P10754172171154517294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1] fun n a =>
  SequenceMachineLib.triLeft a n + (SequenceMachineLib.triUp a n - SequenceMachineLib.triLeft a n) * (SequenceMachineLib.triUp a n - SequenceMachineLib.triUp2 a n) + 1

end

end A134403.P10754172171154517294

namespace A134403

/-- `T(n,k-1)+(T(n-1,k)-T(n,k-1))*(T(n-1,k)-T(n-2,k))+1` -/
def P10754172171154517294.Spec : Prop :=
  ∀ n, P10754172171154517294.a n = A134403 n

end A134403

/-! ## A134403.P18418990935943457821

`A134482(1+n)-1`
-/

namespace A134403.P18418990935943457821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134482 (1 + n) - 1

end

end A134403.P18418990935943457821

namespace A134403

/-- `A134482(1+n)-1` -/
def P18418990935943457821.Spec : Prop :=
  ∀ n, P18418990935943457821.a n = A134403 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18418990935943457821.correct : P18418990935943457821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134403] [A134403.P18418990935943457821.a, A134403.P11268712443066889151.a] [A010054, A010054.P18347828677204923252.a, A051162, A051162.P4484969187050632534.a, A134482, A134482.P15143362080738563576.a, A005369, A005369.P10796159359873341658.a]

end A134403

/-! ## A134403.P3142609353210976535

`row(n)+log2(A011782(col(n)))`
-/

namespace A134403.P3142609353210976535
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℝ) + Real.logb 2 (A011782 (SequenceMachineLib.triCol n) : ℝ)

end

end A134403.P3142609353210976535

namespace A134403

/-- `row(n)+log2(A011782(col(n)))` -/
def P3142609353210976535.Spec : Prop :=
  ∀ n, P3142609353210976535.a n = (A134403 n : ℝ)

end A134403

/-! ## A134403.P7509637683201732084

`A051162(char[∑[n]]+n-1)`
-/

namespace A134403.P7509637683201732084
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ((n : ℤ) - 1)).toNat

end

end A134403.P7509637683201732084

namespace A134403

/-- `A051162(char[∑[n]]+n-1)` -/
def P7509637683201732084.Spec : Prop :=
  ∀ n, P7509637683201732084.a n = A134403 n

end A134403

/-! ## A134403.P878933447889127335

`row(n)+A028310(col(n))-1`
-/

namespace A134403.P878933447889127335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) + (A028310 (SequenceMachineLib.triCol n) - 1)

end

end A134403.P878933447889127335

namespace A134403

/-- `row(n)+A028310(col(n))-1` -/
def P878933447889127335.Spec : Prop :=
  ∀ n, P878933447889127335.a n = A134403 n

end A134403

/-! ## A134403.P8932727152837663133

`A010054(n)+col(n)+row(n)-1`
-/

namespace A134403.P8932727152837663133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n + (SequenceMachineLib.triCol n : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - 1)

end

end A134403.P8932727152837663133

namespace A134403

/-- `A010054(n)+col(n)+row(n)-1` -/
def P8932727152837663133.Spec : Prop :=
  ∀ n, P8932727152837663133.a n = A134403 n

/-- Found by the tactic `unfold_references`. -/
theorem P8932727152837663133.correct : P8932727152837663133.Spec := by
  intro n
  simp only [A134403, Nat.add_sub_cancel, A134403.P8932727152837663133.a, A134403.P11268712443066889151.a, A010054, A010054.P18347828677204923252.a, A051162, A051162.P4484969187050632534.a, A005369, A005369.P10796159359873341658.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A134403

/-! ## A134403.P17834185944046425804

`A134478(n)-A123110(n)`
-/

namespace A134403.P17834185944046425804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134478 n - A123110 n

end

end A134403.P17834185944046425804

namespace A134403

/-- `A134478(n)-A123110(n)` -/
def P17834185944046425804.Spec : Prop :=
  ∀ n, P17834185944046425804.a n = A134403 n

end A134403

/-! ## A134403.P2508077201287336726

`A003056(n)+log2(A232089(n))`
-/

namespace A134403.P2508077201287336726
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A003056 n : ℝ) + Real.logb 2 (A232089 n : ℝ)

end

end A134403.P2508077201287336726

namespace A134403

/-- `A003056(n)+log2(A232089(n))` -/
def P2508077201287336726.Spec : Prop :=
  ∀ n, P2508077201287336726.a n = (A134403 n : ℝ)

end A134403

/-! ## A134403.P11268712443066889151

`A010054(n)+A051162(n)-1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134403

/-- `A010054(n)+A051162(n)-1` -/
def P11268712443066889151.Spec : Prop :=
  ∀ n, P11268712443066889151.a n = A134403 n

theorem P11268712443066889151.correct : P11268712443066889151.Spec := by
  intro n
  simp only [A134403]

end A134403

/-! ## A134403.P463565127784941892

`A094727(A010054(n)+n)-1`
-/

namespace A134403.P463565127784941892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (A010054 n + (n : ℤ)).toNat - 1

end

end A134403.P463565127784941892

namespace A134403

/-- `A094727(A010054(n)+n)-1` -/
def P463565127784941892.Spec : Prop :=
  ∀ n, P463565127784941892.a n = A134403 n

end A134403

/-! ## A134403.P8017369571699056137

`A134478(A010054(n)+n)-1`
-/

namespace A134403.P8017369571699056137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134478 (A010054 n + (n : ℤ)).toNat - 1

end

end A134403.P8017369571699056137

namespace A134403

/-- `A134478(A010054(n)+n)-1` -/
def P8017369571699056137.Spec : Prop :=
  ∀ n, P8017369571699056137.a n = A134403 n

end A134403

/-! ## A134403.P784458023275294855

`A134478(A073424(n)+n)-1`
-/

namespace A134403.P784458023275294855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134478 (A073424 n + (n : ℤ)).toNat - 1

end

end A134403.P784458023275294855

namespace A134403

/-- `A134478(A073424(n)+n)-1` -/
def P784458023275294855.Spec : Prop :=
  ∀ n, P784458023275294855.a n = A134403 n

end A134403

/-!
# A134404: Triangle read by rows in which row n contains Fib(0), ..., Fib(n-1), Fib(n), Fib(n-1), ..., Fib(0).

The programs for A134404, there is no canonical definition to state claims against.
-/

/-! ## A134404.P499951702155520117

`A050610(∑[n-round(sqrt(n))²])`
-/

namespace A134404.P499951702155520117
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050610 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A134404.P499951702155520117

/-! ## A134404.P17782177502870973728

`A302224(∑[n-round(sqrt(n))²]+1)`
-/

namespace A134404.P17782177502870973728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302224 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat

end

end A134404.P17782177502870973728

/-! ## A134404.P11176764574081095860

`A000045(∑[char[n²]]-∑[(-1)^ceil(2*sqrt(n))])`
-/

namespace A134404.P11176764574081095860
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (⌈2 * Real.sqrt (n : ℝ)⌉ : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.roundAway (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) - ∑ j ∈ Finset.range (n + 1), f3 j)).toNat

end

end A134404.P11176764574081095860

/-! ## A134404.P7306350550103725258

`A105422(A133825(n))`
-/

namespace A134404.P7306350550103725258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105422 (A133825 n).toNat

end

end A134404.P7306350550103725258

/-! ## A134404.P13458295083618195635

`A013987(A004737(n+1))`
-/

namespace A134404.P13458295083618195635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013987 (A004737 (n + 1)).toNat

end

end A134404.P13458295083618195635

/-! ## A134404.P780407229347111114

`A092921(A133825(n)+1)`
-/

namespace A134404.P780407229347111114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092921 (A133825 n + 1).toNat

end

end A134404.P780407229347111114

/-! ## A134404.P14344746102102336713

`A265753(A138143(n+1))`
-/

namespace A134404.P14344746102102336713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265753 (A138143 (n + 1)).toNat

end

end A134404.P14344746102102336713

/-! ## A134404.P10805444070993532764

`A109754(A133825(n)-1)`
-/

namespace A134404.P10805444070993532764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109754 (A133825 n - 1).toNat

end

end A134404.P10805444070993532764

/-! ## A134404.P7999450766963878216

`A023439(A004737(n+1)-1)`
-/

namespace A134404.P7999450766963878216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023439 (A004737 (n + 1) - 1).toNat

end

end A134404.P7999450766963878216

/-! ## A134404.P11476342197124115346

`A115338(A124258(n+1)-1)`
-/

namespace A134404.P11476342197124115346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115338 (A124258 (n + 1) - 1).toNat

end

end A134404.P11476342197124115346

/-!
# A134405: -1 before list of quadruples -2n-1, 2n+2, -2n, 2n+1.

The programs for A134405, the canonical program `A134405.P12321855428066320340` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134405 has offset 0).

The definition of A134405 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134405.P12321855428066320340

`(1+(2*n-1)*(-1)^n-4*(-1)^((2*n-1+(-1)^n)/4))/4`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134405

/-- `(1+(2*n-1)*(-1)^n-4*(-1)^((2*n-1+(-1)^n)/4))/4` -/
def P12321855428066320340.Spec : Prop :=
  ∀ n, P12321855428066320340.a n = (A134405 n : ℝ)

end A134405

/-! ## A134405.P1114267731300537699

`∑[xor(3, -a(n-1))]` with `a(0)=-1, a(1)=0`
-/

namespace A134405.P1114267731300537699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1, 0] fun n f1 =>
  Int.xor 3 (-f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134405.P1114267731300537699

namespace A134405

/-- `∑[xor(3, -a(n-1))]` -/
def P1114267731300537699.Spec : Prop :=
  ∀ n, P1114267731300537699.a n = A134405 n

end A134405

/-! ## A134405.P7696496960992764251

`Δ[lcm(2, n)/2]+and(3, n)-2`
-/

namespace A134405.P7696496960992764251
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 2 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ((Nat.land 3 n : ℤ) - 2 : ℚ)

end

end A134405.P7696496960992764251

namespace A134405

/-- `Δ[lcm(2, n)/2]+and(3, n)-2` -/
def P7696496960992764251.Spec : Prop :=
  ∀ n, P7696496960992764251.a n = (A134405 n : ℚ)

end A134405

/-! ## A134405.P6199212194550189233

`gcd(n, n%2)-ceil(xor(2, n)/2)`
-/

namespace A134405.P6199212194550189233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd n (n % 2) : ℤ) - ⌈(Nat.xor 2 n : ℚ) / 2⌉

end

end A134405.P6199212194550189233

namespace A134405

/-- `gcd(n, n%2)-ceil(xor(2, n)/2)` -/
def P6199212194550189233.Spec : Prop :=
  ∀ n, P6199212194550189233.a n = A134405 n

end A134405

/-! ## A134405.P14466245186629214924

`C(xor(1, n), n)-round(xor(3, n)/2)`
-/

namespace A134405.P14466245186629214924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (Nat.xor 1 n) n : ℤ) - SequenceMachineLib.roundAway ((Nat.xor 3 n : ℚ) / 2)

end

end A134405.P14466245186629214924

namespace A134405

/-- `C(xor(1, n), n)-round(xor(3, n)/2)` -/
def P14466245186629214924.Spec : Prop :=
  ∀ n, P14466245186629214924.a n = A134405 n

end A134405

/-! ## A134405.P11724270510339228081

`xor(1, ∑[(n-1)*(-1)^n])+1`
-/

namespace A134405.P11724270510339228081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (-1) ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A134405.P11724270510339228081

namespace A134405

/-- `xor(1, ∑[(n-1)*(-1)^n])+1` -/
def P11724270510339228081.Spec : Prop :=
  ∀ n, P11724270510339228081.a n = A134405 n

end A134405

/-! ## A134405.P6082221352962485041

`floor(xor(3, n+2)/2-n^and(1, n))`
-/

namespace A134405.P6082221352962485041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 3 (n + 2) : ℚ) / 2 - (n ^ Nat.land 1 n : ℚ)⌋

end

end A134405.P6082221352962485041

namespace A134405

/-- `floor(xor(3, n+2)/2-n^and(1, n))` -/
def P6082221352962485041.Spec : Prop :=
  ∀ n, P6082221352962485041.a n = A134405 n

end A134405

/-! ## A134405.P8300211609259128681

`(-1)^n*floor(n/2)-(1-and(2, n))`
-/

namespace A134405.P8300211609259128681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ⌊(n : ℚ) / 2⌋ - (1 - (Nat.land 2 n : ℤ))

end

end A134405.P8300211609259128681

namespace A134405

/-- `(-1)^n*floor(n/2)-(1-and(2, n))` -/
def P8300211609259128681.Spec : Prop :=
  ∀ n, P8300211609259128681.a n = A134405 n

end A134405

/-! ## A134405.P11368383820656575642

`a(n-4)+a(n-5)-a(n-1)` with `a(0)=-1, a(1)=-1, a(2)=2, a(3)=0, a(4)=1`
-/

namespace A134405.P11368383820656575642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-1, -1, 2, 0, 1] fun n a =>
  a (n - 4) + (a (n - 5) - a (n - 1))

end

end A134405.P11368383820656575642

namespace A134405

/-- `a(n-4)+a(n-5)-a(n-1)` -/
def P11368383820656575642.Spec : Prop :=
  ∀ n, P11368383820656575642.a n = A134405 n

end A134405

/-! ## A134405.P13352661529737749638

`A083220(n)-A064455(n+1)`
-/

namespace A134405.P13352661529737749638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083220 n - A064455 (n + 1)

end

end A134405.P13352661529737749638

namespace A134405

/-- `A083220(n)-A064455(n+1)` -/
def P13352661529737749638.Spec : Prop :=
  ∀ n, P13352661529737749638.a n = A134405 n

end A134405

/-!
# A134406: Composite numbers of the form k^2 + 1.

The programs for A134406, the canonical program `A134406.P7996532286355247755` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134406 has offset 1).

The definition of A134406 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A134407, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A134406.P7996532286355247755

`1+A134407(n+1)²`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134406

/-- `1+A134407(n+1)²` -/
def P7996532286355247755.Spec : Prop :=
  ∀ n, P7996532286355247755.a n = A134406 (n + 1)

theorem P7996532286355247755.correct : P7996532286355247755.Spec := by
  intro n
  simp only [A134406, Nat.add_sub_cancel]

end A134406

/-! ## A134406.P14679133941345982218

`(comp[A005574(n+1)-1]+1)²+1`
-/

namespace A134406.P14679133941345982218
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005574 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) ^ 2 + 1

end

end A134406.P14679133941345982218

namespace A134406

/-- `(comp[A005574(n+1)-1]+1)²+1` -/
def P14679133941345982218.Spec : Prop :=
  ∀ n, (P14679133941345982218.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P3916977078656032561

`∪[A124809(n+1), A134420(n+1)]`
-/

namespace A134406.P3916977078656032561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124809 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134420 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P3916977078656032561

namespace A134406

/-- `∪[A124809(n+1), A134420(n+1)]` -/
def P3916977078656032561.Spec : Prop :=
  ∀ n, (P3916977078656032561.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P17980304572448503266

`∪[A049532(n+1), A134427(n+1)]²+1`
-/

namespace A134406.P17980304572448503266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049532 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2 + 1

end

end A134406.P17980304572448503266

namespace A134406

/-- `∪[A049532(n+1), A134427(n+1)]²+1` -/
def P17980304572448503266.Spec : Prop :=
  ∀ n, (P17980304572448503266.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P9541288303175148684

`lt[1, A193330(n)]²+1`
-/

namespace A134406.P9541288303175148684
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193330 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2 + 1

end

end A134406.P9541288303175148684

namespace A134406

/-- `lt[1, A193330(n)]²+1` -/
def P9541288303175148684.Spec : Prop :=
  ∀ n, (P9541288303175148684.a n : ℤ) = A134406 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9541288303175148684.correct : P9541288303175148684.Spec := by
  intro n
  simp only [A134406, Nat.add_sub_cancel, A134406.P9541288303175148684.f1, A134406.P9541288303175148684.f2, A134406.P9541288303175148684.a, A134406.P7996532286355247755.a, A134407, A134407.P13636450761667218505.f1, A134407.P13636450761667218505.f2, A134407.P13636450761667218505.a, A193330, A193330.P9900295145735797977.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134406

/-! ## A134406.P3831061745481243167

`lt[1, A397263(n)]²+1`
-/

namespace A134406.P3831061745481243167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397263 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2 + 1

end

end A134406.P3831061745481243167

namespace A134406

/-- `lt[1, A397263(n)]²+1` -/
def P3831061745481243167.Spec : Prop :=
  ∀ n, (P3831061745481243167.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P9151964709588711400

`lt[2, A193432(n)]²+1`
-/

namespace A134406.P9151964709588711400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193432 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2 + 1

end

end A134406.P9151964709588711400

namespace A134406

/-- `lt[2, A193432(n)]²+1` -/
def P9151964709588711400.Spec : Prop :=
  ∀ n, (P9151964709588711400.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P11525546059131680373

`lt[2, A278162(n)]²+1`
-/

namespace A134406.P11525546059131680373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2 + 1

end

end A134406.P11525546059131680373

namespace A134406

/-- `lt[2, A278162(n)]²+1` -/
def P11525546059131680373.Spec : Prop :=
  ∀ n, (P11525546059131680373.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P13225733465263365185

`A002522(A134407(n+1))`
-/

namespace A134406.P13225733465263365185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (A134407 (n + 1)).toNat

end

end A134406.P13225733465263365185

namespace A134406

/-- `A002522(A134407(n+1))` -/
def P13225733465263365185.Spec : Prop :=
  ∀ n, P13225733465263365185.a n = A134406 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13225733465263365185.correct : P13225733465263365185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134406] [A134406.P13225733465263365185.a, A134406.P7996532286355247755.a] [A002522, A002522.P3778392011853271743.a, A134407, A134407.P13636450761667218505.f1, A134407.P13636450761667218505.f2, A134407.P13636450761667218505.a, A193330, A193330.P9900295145735797977.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a]

end A134406

/-! ## A134406.P956248209620831699

`∩[A137351(n+1), n²+1]`
-/

namespace A134406.P956248209620831699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A134406.P956248209620831699

namespace A134406

/-- `∩[A137351(n+1), n²+1]` -/
def P956248209620831699.Spec : Prop :=
  ∀ n, (P956248209620831699.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P16009110052010043518

`∩[A002522(n), A137351(n+1)]`
-/

namespace A134406.P16009110052010043518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P16009110052010043518

namespace A134406

/-- `∩[A002522(n), A137351(n+1)]` -/
def P16009110052010043518.Spec : Prop :=
  ∀ n, (P16009110052010043518.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P9067419593901415988

`∩[A087278(n), A137351(n+1)]`
-/

namespace A134406.P9067419593901415988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087278 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P9067419593901415988

namespace A134406

/-- `∩[A087278(n), A137351(n+1)]` -/
def P9067419593901415988.Spec : Prop :=
  ∀ n, (P9067419593901415988.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P1259169269049525133

`∩[A087279(n+1), A137351(n+1)]`
-/

namespace A134406.P1259169269049525133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087279 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P1259169269049525133

namespace A134406

/-- `∩[A087279(n+1), A137351(n+1)]` -/
def P1259169269049525133.Spec : Prop :=
  ∀ n, (P1259169269049525133.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P12713973831452288664

`∩[A174051(n+1), n²+1]`
-/

namespace A134406.P12713973831452288664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A134406.P12713973831452288664

namespace A134406

/-- `∩[A174051(n+1), n²+1]` -/
def P12713973831452288664.Spec : Prop :=
  ∀ n, (P12713973831452288664.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P17158346016742546423

`∩[A078390(n+1), A002522(n)]`
-/

namespace A134406.P17158346016742546423
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078390 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P17158346016742546423

namespace A134406

/-- `∩[A078390(n+1), A002522(n)]` -/
def P17158346016742546423.Spec : Prop :=
  ∀ n, (P17158346016742546423.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P5783363276071107601

`∩[A002522(n), A174051(n+1)]`
-/

namespace A134406.P5783363276071107601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P5783363276071107601

namespace A134406

/-- `∩[A002522(n), A174051(n+1)]` -/
def P5783363276071107601.Spec : Prop :=
  ∀ n, (P5783363276071107601.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P6108921213236280011

`∩[A087279(n+1), A174051(n+1)]`
-/

namespace A134406.P6108921213236280011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087279 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134406.P6108921213236280011

namespace A134406

/-- `∩[A087279(n+1), A174051(n+1)]` -/
def P6108921213236280011.Spec : Prop :=
  ∀ n, (P6108921213236280011.a n : ℤ) = A134406 (n + 1)

end A134406

/-! ## A134406.P13728961268983716203

`filter[A002522(n), A066247(#)]`
-/

namespace A134406.P13728961268983716203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A134406.P13728961268983716203

namespace A134406

/-- `filter[A002522(n), A066247(#)]` -/
def P13728961268983716203.Spec : Prop :=
  ∀ n, P13728961268983716203.a n = A134406 (n + 1)

end A134406

/-! ## A134406.P4541191733317129828

`filter[A098748(n), A066247(#)]`
-/

namespace A134406.P4541191733317129828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098748 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A134406.P4541191733317129828

namespace A134406

/-- `filter[A098748(n), A066247(#)]` -/
def P4541191733317129828.Spec : Prop :=
  ∀ n, P4541191733317129828.a n = A134406 (n + 1)

end A134406

/-! ## A134406.P5770150047816129904

`filter[A098749(n), A066247(#)]`
-/

namespace A134406.P5770150047816129904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A066247 (f1 j).toNat = 1) n)

end

end A134406.P5770150047816129904

namespace A134406

/-- `filter[A098749(n), A066247(#)]` -/
def P5770150047816129904.Spec : Prop :=
  ∀ n, P5770150047816129904.a n = A134406 (n + 1)

end A134406

/-!
# A134407: Numbers n such that n^2 + 1 is composite.

The programs for A134407, the canonical program `A134407.P13636450761667218505` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134407 has offset 1).

The definition of A134407 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9159 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134407.P1230976774635892455

`floor(sqrt(A134406(n+1)))`
-/

namespace A134407.P1230976774635892455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A134406 (n + 1))

end

end A134407.P1230976774635892455

namespace A134407

/-- `floor(sqrt(A134406(n+1)))` -/
def P1230976774635892455.Spec : Prop :=
  ∀ n, P1230976774635892455.a n = A134407 (n + 1)

end A134407

/-! ## A134407.P11924577502110883547

`∪[A002731(n+1), A096079(n+1)]`
-/

namespace A134407.P11924577502110883547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P11924577502110883547

namespace A134407

/-- `∪[A002731(n+1), A096079(n+1)]` -/
def P11924577502110883547.Spec : Prop :=
  ∀ n, (P11924577502110883547.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P8563356271386194216

`∪[A020735(n+1), A096079(n+1)]`
-/

namespace A134407.P8563356271386194216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020735 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P8563356271386194216

namespace A134407

/-- `∪[A020735(n+1), A096079(n+1)]` -/
def P8563356271386194216.Spec : Prop :=
  ∀ n, (P8563356271386194216.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P12451143708387908717

`∪[A085722(n+1), A096079(n+1)]`
-/

namespace A134407.P12451143708387908717
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085722 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P12451143708387908717

namespace A134407

/-- `∪[A085722(n+1), A096079(n+1)]` -/
def P12451143708387908717.Spec : Prop :=
  ∀ n, (P12451143708387908717.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P4998863524520803560

`∪[A049532(n+1), A134427(n+1)]`
-/

namespace A134407.P4998863524520803560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049532 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P4998863524520803560

namespace A134407

/-- `∪[A049532(n+1), A134427(n+1)]` -/
def P4998863524520803560.Spec : Prop :=
  ∀ n, (P4998863524520803560.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P7296860420342787471

`∪[A096079(n+1), A134427(n+1)]`
-/

namespace A134407.P7296860420342787471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134427 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P7296860420342787471

namespace A134407

/-- `∪[A096079(n+1), A134427(n+1)]` -/
def P7296860420342787471.Spec : Prop :=
  ∀ n, (P7296860420342787471.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P13946099755723403435

`∪[A096079(n+1), A144396(n+1)]`
-/

namespace A134407.P13946099755723403435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P13946099755723403435

namespace A134407

/-- `∪[A096079(n+1), A144396(n+1)]` -/
def P13946099755723403435.Spec : Prop :=
  ∀ n, (P13946099755723403435.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P7880025988935191375

`∪[A096079(n+1), A257292(n+1)]`
-/

namespace A134407.P7880025988935191375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257292 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P7880025988935191375

namespace A134407

/-- `∪[A096079(n+1), A257292(n+1)]` -/
def P7880025988935191375.Spec : Prop :=
  ∀ n, (P7880025988935191375.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P8940395730721065434

`∪[A096079(n+1), A281505(n+1)]`
-/

namespace A134407.P8940395730721065434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281505 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P8940395730721065434

namespace A134407

/-- `∪[A096079(n+1), A281505(n+1)]` -/
def P8940395730721065434.Spec : Prop :=
  ∀ n, (P8940395730721065434.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P15893769325815544227

`∪[A002312(n+1), A394626(n+1)]`
-/

namespace A134407.P15893769325815544227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002312 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P15893769325815544227

namespace A134407

/-- `∪[A002312(n+1), A394626(n+1)]` -/
def P15893769325815544227.Spec : Prop :=
  ∀ n, (P15893769325815544227.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P6094200363628326565

`∪[A096079(n+1), A394626(n+1)]`
-/

namespace A134407.P6094200363628326565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096079 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P6094200363628326565

namespace A134407

/-- `∪[A096079(n+1), A394626(n+1)]` -/
def P6094200363628326565.Spec : Prop :=
  ∀ n, (P6094200363628326565.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P12562792935844660389

`∪[A256011(n+1), A394626(n+1)]`
-/

namespace A134407.P12562792935844660389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394626 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A134407.P12562792935844660389

namespace A134407

/-- `∪[A256011(n+1), A394626(n+1)]` -/
def P12562792935844660389.Spec : Prop :=
  ∀ n, (P12562792935844660389.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P13636450761667218505

`lt[1, A193330(n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134407

/-- `lt[1, A193330(n)]` -/
def P13636450761667218505.Spec : Prop :=
  ∀ n, (P13636450761667218505.a n : ℤ) = A134407 (n + 1)

theorem P13636450761667218505.correct : P13636450761667218505.Spec := by
  intro n
  simp only [A134407, Nat.add_sub_cancel]

end A134407

/-! ## A134407.P3374647691938995203

`lt[1, A397263(n)]`
-/

namespace A134407.P3374647691938995203
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397263 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A134407.P3374647691938995203

namespace A134407

/-- `lt[1, A397263(n)]` -/
def P3374647691938995203.Spec : Prop :=
  ∀ n, (P3374647691938995203.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P4268883445223749954

`lt[2, A193432(n)]`
-/

namespace A134407.P4268883445223749954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193432 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A134407.P4268883445223749954

namespace A134407

/-- `lt[2, A193432(n)]` -/
def P4268883445223749954.Spec : Prop :=
  ∀ n, (P4268883445223749954.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P12167315167998331594

`lt[2, A278162(n)]`
-/

namespace A134407.P12167315167998331594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278162 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A134407.P12167315167998331594

namespace A134407

/-- `lt[2, A278162(n)]` -/
def P12167315167998331594.Spec : Prop :=
  ∀ n, (P12167315167998331594.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P3541626358508917424

`lt[A259036(n), n²]`
-/

namespace A134407.P3541626358508917424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259036 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134407.P3541626358508917424

namespace A134407

/-- `lt[A259036(n), n²]` -/
def P3541626358508917424.Spec : Prop :=
  ∀ n, (P3541626358508917424.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P6576223065020879910

`lt[A281793(n), n²]`
-/

namespace A134407.P6576223065020879910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A281793 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A134407.P6576223065020879910

namespace A134407

/-- `lt[A281793(n), n²]` -/
def P6576223065020879910.Spec : Prop :=
  ∀ n, (P6576223065020879910.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P16785640036447304928

`lt[1, ∑{e}[n²+1, #]]`
-/

namespace A134407.P16785640036447304928
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134407.P16785640036447304928

namespace A134407

/-- `lt[1, ∑{e}[n²+1, #]]` -/
def P16785640036447304928.Spec : Prop :=
  ∀ n, (P16785640036447304928.a n : ℤ) = A134407 (n + 1)

end A134407

/-! ## A134407.P11338604534026090026

`A248511(n+1)+A020639(A134406(n+1))`
-/

namespace A134407.P11338604534026090026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248511 (n + 1) + A020639 (A134406 (n + 1)).toNat

end

end A134407.P11338604534026090026

namespace A134407

/-- `A248511(n+1)+A020639(A134406(n+1))` -/
def P11338604534026090026.Spec : Prop :=
  ∀ n, P11338604534026090026.a n = A134407 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P11338604534026090026.correct : P11338604534026090026.Spec := by
  intro n
  simp only [A134407, Nat.add_sub_cancel, A134407.P11338604534026090026.a, A134407.P13636450761667218505.f1, A134407.P13636450761667218505.f2, A134407.P13636450761667218505.a, A020639, A020639.P2652150749951723339.f1, A020639.P2652150749951723339.a, A134406, A134406.P7996532286355247755.a, A193330, A193330.P9900295145735797977.a, A248511, A248511.P548196260861897604.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134407

/-!
# A134408: First differences of A006336.

The programs for A134408, the canonical program `A134408.P2913322129490497874` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134408 has offset 1).

The definition of A134408 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134408.P748295409248108436

`A134409(n)+a(n-1)` with `a(0)=1`
-/

namespace A134408.P748295409248108436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A134409 n + a (n - 1)

end

end A134408.P748295409248108436

namespace A134408

/-- `A134409(n)+a(n-1)` -/
def P748295409248108436.Spec : Prop :=
  ∀ n, P748295409248108436.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P7598627411658970224

`∑[A134409(abs(1-n)+1)]`
-/

namespace A134408.P7598627411658970224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134409 (|1 - (n : ℤ)| + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134408.P7598627411658970224

namespace A134408

/-- `∑[A134409(abs(1-n)+1)]` -/
def P7598627411658970224.Spec : Prop :=
  ∀ n, P7598627411658970224.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P2913322129490497874

`A006336(∑[A005614(n)])`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134408

/-- `A006336(∑[A005614(n)])` -/
def P2913322129490497874.Spec : Prop :=
  ∀ n, P2913322129490497874.a n = A134408 (n + 1)

theorem P2913322129490497874.correct : P2913322129490497874.Spec := by
  intro n
  simp only [A134408, Nat.add_sub_cancel]

end A134408

/-! ## A134408.P3794184841336285575

`∑[A134409(n+1)]+1-A134409(n+1)`
-/

namespace A134408.P3794184841336285575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134409 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A134409 (n + 1))

end

end A134408.P3794184841336285575

namespace A134408

/-- `∑[A134409(n+1)]+1-A134409(n+1)` -/
def P3794184841336285575.Spec : Prop :=
  ∀ n, P3794184841336285575.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P2105088270964163061

`Δ[A006336(1+n)]`
-/

namespace A134408.P2105088270964163061
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006336 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134408.P2105088270964163061

namespace A134408

/-- `Δ[A006336(1+n)]` -/
def P2105088270964163061.Spec : Prop :=
  ∀ n, P2105088270964163061.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P11058475985796929916

`Δ[a(n-1)+a(A060143(n+1)-1)]` with `a(0)=1`
-/

namespace A134408.P11058475985796929916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) + f1 (A060143 (n + 1) - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A134408.P11058475985796929916

namespace A134408

/-- `Δ[a(n-1)+a(A060143(n+1)-1)]` -/
def P11058475985796929916.Spec : Prop :=
  ∀ n, P11058475985796929916.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P6932112737048250619

`A131882(A060143(n+2))/2`
-/

namespace A134408.P6932112737048250619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131882 (A060143 (n + 2)).toNat : ℚ) / 2

end

end A134408.P6932112737048250619

namespace A134408

/-- `A131882(A060143(n+2))/2` -/
def P6932112737048250619.Spec : Prop :=
  ∀ n, P6932112737048250619.a n = (A134408 (n + 1) : ℚ)

end A134408

/-! ## A134408.P8543561312910691081

`A006336(n+2)-A006336(n+1)`
-/

namespace A134408.P8543561312910691081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006336 (n + 2) - A006336 (n + 1)

end

end A134408.P8543561312910691081

namespace A134408

/-- `A006336(n+2)-A006336(n+1)` -/
def P8543561312910691081.Spec : Prop :=
  ∀ n, P8543561312910691081.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P15196371825655255673

`Δ[A131882(n+1)/2]`
-/

namespace A134408.P15196371825655255673
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131882 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134408.P15196371825655255673

namespace A134408

/-- `Δ[A131882(n+1)/2]` -/
def P15196371825655255673.Spec : Prop :=
  ∀ n, P15196371825655255673.a n = (A134408 (n + 1) : ℚ)

end A134408

/-! ## A134408.P18348780308411868244

`A134409(A022342(n+2))`
-/

namespace A134408.P18348780308411868244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134409 (A022342 (n + 2)).toNat

end

end A134408.P18348780308411868244

namespace A134408

/-- `A134409(A022342(n+2))` -/
def P18348780308411868244.Spec : Prop :=
  ∀ n, P18348780308411868244.a n = A134408 (n + 1)

end A134408

/-! ## A134408.P529809581084120314

`Δ[record[A134409(n+2)]]`
-/

namespace A134408.P529809581084120314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134409 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134408.P529809581084120314

namespace A134408

/-- `Δ[record[A134409(n+2)]]` -/
def P529809581084120314.Spec : Prop :=
  ∀ n, P529809581084120314.a n = A134408 (n + 1)

end A134408

/-!
# A134409: Second differences of A006336.

The programs for A134409, the canonical program `A134409.P7633649844803624079` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134409 has offset 1).

The definition of A134409 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134409.P7633649844803624079

`Δ[A006336(A005206(n+1))]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134409

/-- `Δ[A006336(A005206(n+1))]` -/
def P7633649844803624079.Spec : Prop :=
  ∀ n, P7633649844803624079.a n = A134409 (n + 1)

theorem P7633649844803624079.correct : P7633649844803624079.Spec := by
  intro n
  simp only [A134409, Nat.add_sub_cancel]

end A134409

/-! ## A134409.P5792100608939519219

`A005614(n+1)*A006336(A060144(n)+1)`
-/

namespace A134409.P5792100608939519219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 (n + 1) * A006336 (A060144 n + 1).toNat

end

end A134409.P5792100608939519219

namespace A134409

/-- `A005614(n+1)*A006336(A060144(n)+1)` -/
def P5792100608939519219.Spec : Prop :=
  ∀ n, P5792100608939519219.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P7108249345477762870

`A005614(n+1)*A134408(A005206(n+1))`
-/

namespace A134409.P7108249345477762870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 (n + 1) * A134408 (A005206 (n + 1)).toNat

end

end A134409.P7108249345477762870

namespace A134409

/-- `A005614(n+1)*A134408(A005206(n+1))` -/
def P7108249345477762870.Spec : Prop :=
  ∀ n, P7108249345477762870.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P4632599015143786239

`A005614(n+1)*A006336(∑[A003849(n+1)])`
-/

namespace A134409.P4632599015143786239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003849 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005614 (n + 1) * A006336 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A134409.P4632599015143786239

namespace A134409

/-- `A005614(n+1)*A006336(∑[A003849(n+1)])` -/
def P4632599015143786239.Spec : Prop :=
  ∀ n, P4632599015143786239.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P1761680524816624773

`(1-A003849(n+1))*A006336(A060144(n)+1)`
-/

namespace A134409.P1761680524816624773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A003849 (n + 1)) * A006336 (A060144 n + 1).toNat

end

end A134409.P1761680524816624773

namespace A134409

/-- `(1-A003849(n+1))*A006336(A060144(n)+1)` -/
def P1761680524816624773.Spec : Prop :=
  ∀ n, P1761680524816624773.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P14085742712519753729

`Δ[A134408(n+1)]`
-/

namespace A134409.P14085742712519753729
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134408 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134409.P14085742712519753729

namespace A134409

/-- `Δ[A134408(n+1)]` -/
def P14085742712519753729.Spec : Prop :=
  ∀ n, P14085742712519753729.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P10398172189812650937

`A134408(n+2)-A134408(n+1)`
-/

namespace A134409.P10398172189812650937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134408 (n + 2) - A134408 (n + 1)

end

end A134409.P10398172189812650937

namespace A134409

/-- `A134408(n+2)-A134408(n+1)` -/
def P10398172189812650937.Spec : Prop :=
  ∀ n, P10398172189812650937.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P1519557383866246060

`Δ[Δ[A006336(n+1)]]`
-/

namespace A134409.P1519557383866246060
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006336 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134409.P1519557383866246060

namespace A134409

/-- `Δ[Δ[A006336(n+1)]]` -/
def P1519557383866246060.Spec : Prop :=
  ∀ n, P1519557383866246060.a n = A134409 (n + 1)

end A134409

/-! ## A134409.P8524029606122717655

`Δ[Δ[A131882(n+1)/2]]`
-/

namespace A134409.P8524029606122717655
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131882 (n + 1) : ℚ) / 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134409.P8524029606122717655

namespace A134409

/-- `Δ[Δ[A131882(n+1)/2]]` -/
def P8524029606122717655.Spec : Prop :=
  ∀ n, P8524029606122717655.a n = (A134409 (n + 1) : ℚ)

end A134409

/-! ## A134409.P4288731611669342152

`A014682(Δ[Δ[A131882(n+1)]])`
-/

namespace A134409.P4288731611669342152
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131882 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (f1 (n + 1) - f1 n).toNat

end

end A134409.P4288731611669342152

namespace A134409

/-- `A014682(Δ[Δ[A131882(n+1)]])` -/
def P4288731611669342152.Spec : Prop :=
  ∀ n, P4288731611669342152.a n = A134409 (n + 1)

end A134409

/-!
# A134410: Second-order Lucas numbers; a(n) = (2n+3)*Lucas(n) - n*Lucas(n-1).

The programs for A134410, the canonical program `A134410.P3534538680033921983` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134410 has offset 0).

The definition of A134410 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134410.P6681371552244394771

`ogf((6-9x+7x^2-2x^3)/(1-2x-x^2+2x^3+x^4))`
-/

namespace A134410.P6681371552244394771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -9, 7, -2] [1, -2, -1, 2, 1] n

end

end A134410.P6681371552244394771

namespace A134410

/-- `ogf((6-9x+7x^2-2x^3)/(1-2x-x^2+2x^3+x^4))` -/
def P6681371552244394771.Spec : Prop :=
  ∀ n, P6681371552244394771.a n = A134410 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6681371552244394771.correct : P6681371552244394771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134410] [A134410.P6681371552244394771.a, A134410.P3534538680033921983.a] [A000045, A000045.P11838749114346432762.a]

end A134410

/-! ## A134410.P3534538680033921983

`(6+5*n)*A000045(n+1)-(3+5*n)*A000045(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134410

/-- `(6+5*n)*A000045(n+1)-(3+5*n)*A000045(n)` -/
def P3534538680033921983.Spec : Prop :=
  ∀ n, P3534538680033921983.a n = A134410 n

theorem P3534538680033921983.correct : P3534538680033921983.Spec := by
  intro n
  simp only [A134410]

end A134410

/-! ## A134410.P2095821179816775218

`A339610(n+1)+4*A006490(n+1)`
-/

namespace A134410.P2095821179816775218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339610 (n + 1) + 4 * A006490 (n + 1)

end

end A134410.P2095821179816775218

namespace A134410

/-- `A339610(n+1)+4*A006490(n+1)` -/
def P2095821179816775218.Spec : Prop :=
  ∀ n, P2095821179816775218.a n = A134410 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2095821179816775218.correct : P2095821179816775218.Spec := by
  sequence_tactic Tactics.window7_closers_references [A134410] [A134410.P2095821179816775218.a, A134410.P3534538680033921983.a] [A000045, A000045.P11838749114346432762.a, A006490, A006490.P10224100167950449829.a, A339610, A339610.P1677190765183361293.a]

end A134410

/-! ## A134410.P16621139043671013706

`A000032(n+1)+5*A006490(n+1)`
-/

namespace A134410.P16621139043671013706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 (n + 1) + 5 * A006490 (n + 1)

end

end A134410.P16621139043671013706

namespace A134410

/-- `A000032(n+1)+5*A006490(n+1)` -/
def P16621139043671013706.Spec : Prop :=
  ∀ n, P16621139043671013706.a n = A134410 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P16621139043671013706.correct : P16621139043671013706.Spec := by
  sequence_tactic Tactics.window7_closers_references [A134410] [A134410.P16621139043671013706.a, A134410.P3534538680033921983.a] [A000032, A000032.P8352177345629330861.a, A000045, A000045.P11838749114346432762.a, A006490, A006490.P10224100167950449829.a]

end A134410

/-! ## A134410.P12462111189566543695

`A000204(n+1)+5*A006490(n+1)`
-/

namespace A134410.P12462111189566543695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000204 (n + 1) + 5 * A006490 (n + 1)

end

end A134410.P12462111189566543695

namespace A134410

/-- `A000204(n+1)+5*A006490(n+1)` -/
def P12462111189566543695.Spec : Prop :=
  ∀ n, P12462111189566543695.a n = A134410 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12462111189566543695.correct : P12462111189566543695.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134410] [A134410.P12462111189566543695.a, A134410.P3534538680033921983.a] [A000045, A000045.P11838749114346432762.a, A000204, A000204.P16665566879852712575.a, A006490, A006490.P10224100167950449829.a]

end A134410

/-! ## A134410.P11432075461599901734

`5*A006490(n+1)+A000045(n+2)+A000045(n)`
-/

namespace A134410.P11432075461599901734
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A006490 (n + 1) + (A000045 (n + 2) + A000045 n)

end

end A134410.P11432075461599901734

namespace A134410

/-- `5*A006490(n+1)+A000045(n+2)+A000045(n)` -/
def P11432075461599901734.Spec : Prop :=
  ∀ n, P11432075461599901734.a n = A134410 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11432075461599901734.correct : P11432075461599901734.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134410] [A134410.P11432075461599901734.a, A134410.P3534538680033921983.a] [A000045, A000045.P11838749114346432762.a, A006490, A006490.P10224100167950449829.a]

end A134410

/-!
# A134411: a(n) is the smallest positive integer such that the numerator of (Sum_{k=1..n} 1/a(k)) is prime (or 1).

The programs for A134411, there is no canonical definition to state claims against.
-/

/-! ## A134411.P2586705817758000206

`gcd(A071558(A038303(n)), A293204(n))`
-/

namespace A134411.P2586705817758000206
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A071558 (A038303 n).toNat) (A293204 n)

end

end A134411.P2586705817758000206

/-! ## A134411.P5422008150437578322

`A270417(A250554(n+1)+n)+1`
-/

namespace A134411.P5422008150437578322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270417 (A250554 (n + 1) + (n : ℤ)).toNat + 1

end

end A134411.P5422008150437578322

/-! ## A134411.P4404010597422176737

`A344590(A053182(n+1)+A006130(n))`
-/

namespace A134411.P4404010597422176737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344590 (A053182 (n + 1) + A006130 n).toNat

end

end A134411.P4404010597422176737

/-! ## A134411.P11229561445116805399

`gcd(A000196(A006884(n+1)), A305063(n))`
-/

namespace A134411.P11229561445116805399
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000196 (A006884 (n + 1)).toNat) (A305063 n)

end

end A134411.P11229561445116805399

/-! ## A134411.P555385740828400675

`gcd(A103337(A169966(n+3)), A367212(n))`
-/

namespace A134411.P555385740828400675
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A103337 (A169966 (n + 3)).toNat) (A367212 n)

end

end A134411.P555385740828400675

/-!
# A134412: a(n) = the numerator of (Sum_{k=1..n} 1/A134411(k)).

The programs for A134412, there is no canonical definition to state claims against.
-/

/-! ## A134412.P6511488987026891702

`∑[1/A134411(n+1)]*A134413(n+1)`
-/

namespace A134412.P6511488987026891702
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A134411 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (A134413 (n + 1) : ℚ)

end

end A134412.P6511488987026891702

/-! ## A134412.P5005835852457045226

`∑[A278233(abs(A202038(n)))]`
-/

namespace A134412.P5005835852457045226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278233 |A202038 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134412.P5005835852457045226

/-! ## A134412.P6507298792834730190

`lt[A294137(n), sin(A028904(n))]`
-/

namespace A134412.P6507298792834730190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294137 n

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sin (A028904 n : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℝ) < f2 j) n

end

end A134412.P6507298792834730190

/-! ## A134412.P9005795447077403485

`record[gcd(A051698(n), A261164(n+1))]`
-/

namespace A134412.P9005795447077403485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A051698 n) (A261164 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134412.P9005795447077403485

/-!
# A134413: a(n) = the denominator of (Sum_{k=1..n} 1/A134411(k)).

The programs for A134413, there is no canonical definition to state claims against.
-/

/-! ## A134413.P13744905699397799317

`A134412(n+1)/∑[1/A134411(n+1)]`
-/

namespace A134413.P13744905699397799317
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A134411 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A134412 (n + 1) : ℚ) / (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134413.P13744905699397799317

/-!
# A134417: Triangle read by rows: T(n,k) = binomial(n,k)*A133632(k + 1).

The programs for A134417, the canonical program `A134417.P6674770224457970374` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134417 has offset 0).

The definition of A134417 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134417.P6674770224457970374

`C(row(n), col(n))*A133632(col(n)+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134417

/-- `C(row(n), col(n))*A133632(col(n)+1)` -/
def P6674770224457970374.Spec : Prop :=
  ∀ n, P6674770224457970374.a n = A134417 n

theorem P6674770224457970374.correct : P6674770224457970374.Spec := by
  intro n
  simp only [A134417]

end A134417

/-! ## A134417.P13500567794768261021

`A007318(n)*A133632(A002260(n+1))`
-/

namespace A134417.P13500567794768261021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A133632 (A002260 (n + 1)).toNat

end

end A134417.P13500567794768261021

namespace A134417

/-- `A007318(n)*A133632(A002260(n+1))` -/
def P13500567794768261021.Spec : Prop :=
  ∀ n, P13500567794768261021.a n = A134417 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13500567794768261021.correct : P13500567794768261021.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134417] [A134417.P13500567794768261021.a, A134417.P6674770224457970374.a] [A002260, A002260.P9170571874073898642.a, A007318, A007318.P11755526479805562006.a, A133632, A133632.P12208167916910665319.a]

end A134417

/-! ## A134417.P3261722728892620391

`abs(A108086(n)*A133632(A002260(n+1)))`
-/

namespace A134417.P3261722728892620391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A108086 n * A133632 (A002260 (n + 1)).toNat|

end

end A134417.P3261722728892620391

namespace A134417

/-- `abs(A108086(n)*A133632(A002260(n+1)))` -/
def P3261722728892620391.Spec : Prop :=
  ∀ n, P3261722728892620391.a n = A134417 n

end A134417

/-! ## A134417.P9343378403776868072

`abs(A130595(n)*A133632(A002260(n+1)))`
-/

namespace A134417.P9343378403776868072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n * A133632 (A002260 (n + 1)).toNat|

end

end A134417.P9343378403776868072

namespace A134417

/-- `abs(A130595(n)*A133632(A002260(n+1)))` -/
def P9343378403776868072.Spec : Prop :=
  ∀ n, P9343378403776868072.a n = A134417 n

end A134417

/-! ## A134417.P8733526079486904776

`sqrt(A008459(n))*A133632(A002260(n+1))`
-/

namespace A134417.P8733526079486904776
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A133632 (A002260 (n + 1)).toNat : ℝ)

end

end A134417.P8733526079486904776

namespace A134417

/-- `sqrt(A008459(n))*A133632(A002260(n+1))` -/
def P8733526079486904776.Spec : Prop :=
  ∀ n, P8733526079486904776.a n = (A134417 n : ℝ)

end A134417

/-! ## A134417.P10680494646695699078

`A007318(n)*A133632(sqrt(A133819(n+1)))`
-/

namespace A134417.P10680494646695699078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A133632 (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat

end

end A134417.P10680494646695699078

namespace A134417

/-- `A007318(n)*A133632(sqrt(A133819(n+1)))` -/
def P10680494646695699078.Spec : Prop :=
  ∀ n, P10680494646695699078.a n = A134417 n

end A134417

/-! ## A134417.P17693094913799656051

`Δ[A102363(n)]*A133632(A002260(n+1))`
-/

namespace A134417.P17693094913799656051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A133632 (A002260 (n + 1)).toNat

end

end A134417.P17693094913799656051

namespace A134417

/-- `Δ[A102363(n)]*A133632(A002260(n+1))` -/
def P17693094913799656051.Spec : Prop :=
  ∀ n, P17693094913799656051.a n = A134417 n

end A134417

/-! ## A134417.P10006871797582823307

`A007318(n)*A133632(val(A175840(n), 2)+1)`
-/

namespace A134417.P10006871797582823307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A133632 (SequenceMachineLib.valuation (A175840 n).toNat 2 + 1)

end

end A134417.P10006871797582823307

namespace A134417

/-- `A007318(n)*A133632(val(A175840(n), 2)+1)` -/
def P10006871797582823307.Spec : Prop :=
  ∀ n, P10006871797582823307.a n = A134417 n

end A134417

/-! ## A134417.P17945461677169640389

`(A131060(n)+2)/3*A133632(sqrt(A133819(n+1)))`
-/

namespace A134417.P17945461677169640389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131060 n + 2 : ℚ) / 3 * (A133632 (SequenceMachineLib.roundAway (Real.sqrt (A133819 (n + 1) : ℝ))).toNat : ℚ)

end

end A134417.P17945461677169640389

namespace A134417

/-- `(A131060(n)+2)/3*A133632(sqrt(A133819(n+1)))` -/
def P17945461677169640389.Spec : Prop :=
  ∀ n, P17945461677169640389.a n = (A134417 n : ℚ)

end A134417

/-! ## A134417.P7449215723557220630

`(A131060(n)+2)/3*A133632(val(A175840(n), 2)+1)`
-/

namespace A134417.P7449215723557220630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131060 n + 2 : ℚ) / 3 * (A133632 (SequenceMachineLib.valuation (A175840 n).toNat 2 + 1) : ℚ)

end

end A134417.P7449215723557220630

namespace A134417

/-- `(A131060(n)+2)/3*A133632(val(A175840(n), 2)+1)` -/
def P7449215723557220630.Spec : Prop :=
  ∀ n, P7449215723557220630.a n = (A134417 n : ℚ)

end A134417

/-!
# A134418: Row sums of triangle A134417.

The programs for A134418, the canonical program `A134418.P17942220714587738367` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134418 has offset 0).

The definition of A134418 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134418.P17942220714587738367

`ogf((1+3x)/(1-2x-4x^2))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134418

/-- `ogf((1+3x)/(1-2x-4x^2))` -/
def P17942220714587738367.Spec : Prop :=
  ∀ n, P17942220714587738367.a n = A134418 n

theorem P17942220714587738367.correct : P17942220714587738367.Spec := by
  intro n
  simp only [A134418]

end A134418

/-! ## A134418.P2491996981084807635

`2*(a(n-1)+2*a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A134418.P2491996981084807635
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * (a (n - 1) + 2 * a (n - 2))

end

end A134418.P2491996981084807635

namespace A134418

/-- `2*(a(n-1)+2*a(n-2))` -/
def P2491996981084807635.Spec : Prop :=
  ∀ n, (P2491996981084807635.a n : ℤ) = A134418 n

/-- Found by the tactic `generating_function`. -/
theorem P2491996981084807635.correct : P2491996981084807635.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134418, Nat.add_sub_cancel, A134418.P2491996981084807635.a, A134418.P17942220714587738367.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A134418

/-! ## A134418.P11453983320909169828

`abs(Δ[2*(2*a(n-2)-a(n-1))])` with `a(0)=2, a(1)=1, a(2)=6`
-/

namespace A134418.P11453983320909169828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2, 1, 6] fun n f1 =>
  2 * (2 * f1 (n - 2) - f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A134418.P11453983320909169828

namespace A134418

/-- `abs(Δ[2*(2*a(n-2)-a(n-1))])` -/
def P11453983320909169828.Spec : Prop :=
  ∀ n, P11453983320909169828.a n = A134418 n

end A134418

/-! ## A134418.P13734403280078917980

`2^(n-1)*A001060(n)`
-/

namespace A134418.P13734403280078917980
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A001060 n : ℚ)

end

end A134418.P13734403280078917980

namespace A134418

/-- `2^(n-1)*A001060(n)` -/
def P13734403280078917980.Spec : Prop :=
  ∀ n, P13734403280078917980.a n = (A134418 n : ℚ)

end A134418

/-! ## A134418.P7133648350478903859

`2^(n-2)*A022382(n)`
-/

namespace A134418.P7133648350478903859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) * (A022382 n : ℚ)

end

end A134418.P7133648350478903859

namespace A134418

/-- `2^(n-2)*A022382(n)` -/
def P7133648350478903859.Spec : Prop :=
  ∀ n, P7133648350478903859.a n = (A134418 n : ℚ)

end A134418

/-! ## A134418.P10663657074471978535

`2^(n-1)*A013655(n+1)`
-/

namespace A134418.P10663657074471978535
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * (A013655 (n + 1) : ℚ)

end

end A134418.P10663657074471978535

namespace A134418

/-- `2^(n-1)*A013655(n+1)` -/
def P10663657074471978535.Spec : Prop :=
  ∀ n, P10663657074471978535.a n = (A134418 n : ℚ)

end A134418

/-! ## A134418.P18352837022965299193

`A163069(n-1)+a(n-1)` with `a(0)=1`
-/

namespace A134418.P18352837022965299193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A163069 (n - 1) + a (n - 1)

end

end A134418.P18352837022965299193

namespace A134418

/-- `A163069(n-1)+a(n-1)` -/
def P18352837022965299193.Spec : Prop :=
  ∀ n, P18352837022965299193.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18352837022965299193.correct : P18352837022965299193.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P18352837022965299193.a, A134418.P17942220714587738367.a] [A163069, A163069.P4679564003503012842.a]

end A134418

/-! ## A134418.P7822170207207843090

`∑{#}[n, C(n, #)*A133632(#+1)]`
-/

namespace A134418.P7822170207207843090
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A133632 (k + 1)

end

end A134418.P7822170207207843090

namespace A134418

/-- `∑{#}[n, C(n, #)*A133632(#+1)]` -/
def P7822170207207843090.Spec : Prop :=
  ∀ n, P7822170207207843090.a n = A134418 n

end A134418

/-! ## A134418.P11912505794644987950

`A103435(n)+A063782(n)`
-/

namespace A134418.P11912505794644987950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103435 n + A063782 n

end

end A134418.P11912505794644987950

namespace A134418

/-- `A103435(n)+A063782(n)` -/
def P11912505794644987950.Spec : Prop :=
  ∀ n, P11912505794644987950.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11912505794644987950.correct : P11912505794644987950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P11912505794644987950.a, A134418.P17942220714587738367.a] [A063782, A063782.P750457964841289750.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A134418

/-! ## A134418.P13609633679850270785

`A087206(n)+A085449(n)`
-/

namespace A134418.P13609633679850270785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087206 n + A085449 n

end

end A134418.P13609633679850270785

namespace A134418

/-- `A087206(n)+A085449(n)` -/
def P13609633679850270785.Spec : Prop :=
  ∀ n, P13609633679850270785.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13609633679850270785.correct : P13609633679850270785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P13609633679850270785.a, A134418.P17942220714587738367.a] [A085449, A085449.P739960782031410857.a, A087206, A087206.P3833868936067658996.a]

end A134418

/-! ## A134418.P17721578787149895116

`A209084(n)+A084057(n)`
-/

namespace A134418.P17721578787149895116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209084 n + A084057 n

end

end A134418.P17721578787149895116

namespace A134418

/-- `A209084(n)+A084057(n)` -/
def P17721578787149895116.Spec : Prop :=
  ∀ n, P17721578787149895116.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17721578787149895116.correct : P17721578787149895116.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P17721578787149895116.a, A134418.P17942220714587738367.a] [A084057, A084057.P15831015062418186845.a, A209084, A209084.P17628721794901898696.a]

end A134418

/-! ## A134418.P16348808748359069849

`A162770(n)-A063727(n)`
-/

namespace A134418.P16348808748359069849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162770 n - A063727 n

end

end A134418.P16348808748359069849

namespace A134418

/-- `A162770(n)-A063727(n)` -/
def P16348808748359069849.Spec : Prop :=
  ∀ n, P16348808748359069849.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16348808748359069849.correct : P16348808748359069849.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P16348808748359069849.a, A134418.P17942220714587738367.a] [A063727, A063727.P4628812826446673500.a, A162770, A162770.P15909884501773232748.a]

end A134418

/-! ## A134418.P8812226925059104120

`Δ[A063727(n)-A014335(n)]`
-/

namespace A134418.P8812226925059104120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 n - A014335 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134418.P8812226925059104120

namespace A134418

/-- `Δ[A063727(n)-A014335(n)]` -/
def P8812226925059104120.Spec : Prop :=
  ∀ n, P8812226925059104120.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8812226925059104120.correct : P8812226925059104120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P8812226925059104120.f1, A134418.P8812226925059104120.a, A134418.P17942220714587738367.a] [A014335, A014335.P18281927150287947530.a, A063727, A063727.P4628812826446673500.a]

end A134418

/-! ## A134418.P5269806188926473934

`Δ[A063727(n)]-A085449(n)`
-/

namespace A134418.P5269806188926473934
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A085449 n

end

end A134418.P5269806188926473934

namespace A134418

/-- `Δ[A063727(n)]-A085449(n)` -/
def P5269806188926473934.Spec : Prop :=
  ∀ n, P5269806188926473934.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5269806188926473934.correct : P5269806188926473934.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P5269806188926473934.f1, A134418.P5269806188926473934.a, A134418.P17942220714587738367.a] [A063727, A063727.P4628812826446673500.a, A085449, A085449.P739960782031410857.a]

end A134418

/-! ## A134418.P107158699100835198

`A052899(n+1)+A014335(n)`
-/

namespace A134418.P107158699100835198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052899 (n + 1) + A014335 n

end

end A134418.P107158699100835198

namespace A134418

/-- `A052899(n+1)+A014335(n)` -/
def P107158699100835198.Spec : Prop :=
  ∀ n, P107158699100835198.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P107158699100835198.correct : P107158699100835198.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P107158699100835198.a, A134418.P17942220714587738367.a] [A014335, A014335.P18281927150287947530.a, A052899, A052899.P15962383447754984144.a]

end A134418

/-! ## A134418.P1398410320142377986

`A063727(n+1)-A063782(n)`
-/

namespace A134418.P1398410320142377986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063727 (n + 1) - A063782 n

end

end A134418.P1398410320142377986

namespace A134418

/-- `A063727(n+1)-A063782(n)` -/
def P1398410320142377986.Spec : Prop :=
  ∀ n, P1398410320142377986.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1398410320142377986.correct : P1398410320142377986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P1398410320142377986.a, A134418.P17942220714587738367.a] [A063727, A063727.P4628812826446673500.a, A063782, A063782.P750457964841289750.a]

end A134418

/-! ## A134418.P8647019519338770714

`A084057(n+1)-A085449(n)`
-/

namespace A134418.P8647019519338770714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084057 (n + 1) - A085449 n

end

end A134418.P8647019519338770714

namespace A134418

/-- `A084057(n+1)-A085449(n)` -/
def P8647019519338770714.Spec : Prop :=
  ∀ n, P8647019519338770714.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8647019519338770714.correct : P8647019519338770714.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P8647019519338770714.a, A134418.P17942220714587738367.a] [A084057, A084057.P15831015062418186845.a, A085449, A085449.P739960782031410857.a]

end A134418

/-! ## A134418.P3028857592130585471

`A103435(n+1)-A319196(n)`
-/

namespace A134418.P3028857592130585471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103435 (n + 1) - A319196 n

end

end A134418.P3028857592130585471

namespace A134418

/-- `A103435(n+1)-A319196(n)` -/
def P3028857592130585471.Spec : Prop :=
  ∀ n, P3028857592130585471.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3028857592130585471.correct : P3028857592130585471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P3028857592130585471.a, A134418.P17942220714587738367.a] [A103435, A103435.P5733607655013083088.a, A319196, A319196.P3358719192898857450.a, A000045, A000045.P11838749114346432762.a]

end A134418

/-! ## A134418.P6173580409891305005

`A085449(n+2)-A063782(n)`
-/

namespace A134418.P6173580409891305005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085449 (n + 2) - A063782 n

end

end A134418.P6173580409891305005

namespace A134418

/-- `A085449(n+2)-A063782(n)` -/
def P6173580409891305005.Spec : Prop :=
  ∀ n, P6173580409891305005.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6173580409891305005.correct : P6173580409891305005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P6173580409891305005.a, A134418.P17942220714587738367.a] [A063782, A063782.P750457964841289750.a, A085449, A085449.P739960782031410857.a]

end A134418

/-! ## A134418.P11511807746580054060

`A063782(n)+2*A085449(n)`
-/

namespace A134418.P11511807746580054060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063782 n + 2 * A085449 n

end

end A134418.P11511807746580054060

namespace A134418

/-- `A063782(n)+2*A085449(n)` -/
def P11511807746580054060.Spec : Prop :=
  ∀ n, P11511807746580054060.a n = A134418 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11511807746580054060.correct : P11511807746580054060.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134418] [A134418.P11511807746580054060.a, A134418.P17942220714587738367.a] [A063782, A063782.P750457964841289750.a, A085449, A085449.P739960782031410857.a]

end A134418

/-!
# A134419: Numbers n for which the generalized Pell equation x^2 - n*y^2 = n(n-1)(n+1)/3 has an integer solution for x and y.

The programs for A134419, there is no canonical definition to state claims against.
-/

/-! ## A134419.P18179551044921554086

`record[A289435(A176541(n+3))]`
-/

namespace A134419.P18179551044921554086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289435 (A176541 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134419.P18179551044921554086

/-!
# A134420: Composite squarefree numbers of the form k^2 + 1.

The programs for A134420, the canonical program `A134420.P7503512523017157640` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134420 has offset 1).

The definition of A134420 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A134427, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A134420.P7503512523017157640

`A002522(A134427(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A134420

/-- `A002522(A134427(n+1))` -/
def P7503512523017157640.Spec : Prop :=
  ∀ n, P7503512523017157640.a n = A134420 (n + 1)

theorem P7503512523017157640.correct : P7503512523017157640.Spec := by
  intro n
  simp only [A134420, Nat.add_sub_cancel]

end A134420

/-! ## A134420.P7768496459221094428

`1+A134427(1+n)²`
-/

namespace A134420.P7768496459221094428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A134427 (1 + n) ^ 2

end

end A134420.P7768496459221094428

namespace A134420

/-- `1+A134427(1+n)²` -/
def P7768496459221094428.Spec : Prop :=
  ∀ n, P7768496459221094428.a n = A134420 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7768496459221094428.correct : P7768496459221094428.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134420] [A134420.P7768496459221094428.a, A134420.P7503512523017157640.a] [A002522, A002522.P3778392011853271743.a, A134427, A134427.P16697126977781777019.f1, A134427.P16697126977781777019.f2, A134427.P16697126977781777019.a, A278162, A278162.P15268031024243594181.a, A046523, A046523.P3407874444772092792.a, A181819, A181819.P15090535388863431201.a, A181821, A181821.P11277667539367847379.a]

end A134420

/-! ## A134420.P559300087964205078

`∩[A069987(1+n), A134406(n+1)]`
-/

namespace A134420.P559300087964205078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069987 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P559300087964205078

namespace A134420

/-- `∩[A069987(1+n), A134406(n+1)]` -/
def P559300087964205078.Spec : Prop :=
  ∀ n, (P559300087964205078.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P14865356223600065820

`eq[6, A278162(n)%12]^2+1`
-/

namespace A134420.P14865356223600065820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A278162 n) 12

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2 + 1

end

end A134420.P14865356223600065820

namespace A134420

/-- `eq[6, A278162(n)%12]^2+1` -/
def P14865356223600065820.Spec : Prop :=
  ∀ n, (P14865356223600065820.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P13748683053461443677

`∩[A078325(n+1), A134406(n+1)]`
-/

namespace A134420.P13748683053461443677
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078325 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P13748683053461443677

namespace A134420

/-- `∩[A078325(n+1), A134406(n+1)]` -/
def P13748683053461443677.Spec : Prop :=
  ∀ n, (P13748683053461443677.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P14052736164055134544

`eq[3, A014673(A278162(n))]²+1`
-/

namespace A134420.P14052736164055134544
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A278162 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n ^ 2 + 1

end

end A134420.P14052736164055134544

namespace A134420

/-- `eq[3, A014673(A278162(n))]²+1` -/
def P14052736164055134544.Spec : Prop :=
  ∀ n, (P14052736164055134544.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P5655889691265543446

`∩[A069987(n+1), A137351(n+1)]`
-/

namespace A134420.P5655889691265543446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137351 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P5655889691265543446

namespace A134420

/-- `∩[A069987(n+1), A137351(n+1)]` -/
def P5655889691265543446.Spec : Prop :=
  ∀ n, (P5655889691265543446.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P5588328675997100158

`∩[A078393(n+1), A134406(n+1)]`
-/

namespace A134420.P5588328675997100158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078393 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P5588328675997100158

namespace A134420

/-- `∩[A078393(n+1), A134406(n+1)]` -/
def P5588328675997100158.Spec : Prop :=
  ∀ n, (P5588328675997100158.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P6089340669302071622

`∩[A069987(n+1), A078390(n+1)]`
-/

namespace A134420.P6089340669302071622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078390 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P6089340669302071622

namespace A134420

/-- `∩[A069987(n+1), A078390(n+1)]` -/
def P6089340669302071622.Spec : Prop :=
  ∀ n, (P6089340669302071622.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P17818524007338116946

`∩[A069987(n+1), A174051(n+1)]`
-/

namespace A134420.P17818524007338116946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174051 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P17818524007338116946

namespace A134420

/-- `∩[A069987(n+1), A174051(n+1)]` -/
def P17818524007338116946.Spec : Prop :=
  ∀ n, (P17818524007338116946.a n : ℤ) = A134420 (n + 1)

end A134420

/-! ## A134420.P3204316620352964360

`filter[A002522(n), A354353(#)]`
-/

namespace A134420.P3204316620352964360
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A134420.P3204316620352964360

namespace A134420

/-- `filter[A002522(n), A354353(#)]` -/
def P3204316620352964360.Spec : Prop :=
  ∀ n, P3204316620352964360.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P392235840809863620

`filter[A098748(n), A354353(#)]`
-/

namespace A134420.P392235840809863620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098748 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A134420.P392235840809863620

namespace A134420

/-- `filter[A098748(n), A354353(#)]` -/
def P392235840809863620.Spec : Prop :=
  ∀ n, P392235840809863620.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P15960953398625636375

`filter[A098749(n), A354353(#)]`
-/

namespace A134420.P15960953398625636375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098749 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A134420.P15960953398625636375

namespace A134420

/-- `filter[A098749(n), A354353(#)]` -/
def P15960953398625636375.Spec : Prop :=
  ∀ n, P15960953398625636375.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P5603684171847215919

`filter[A160457(n), A354353(#)]`
-/

namespace A134420.P5603684171847215919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160457 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A134420.P5603684171847215919

namespace A134420

/-- `filter[A160457(n), A354353(#)]` -/
def P5603684171847215919.Spec : Prop :=
  ∀ n, P5603684171847215919.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P3949720427492889853

`filter[A134406(n+1), A008966(#)]`
-/

namespace A134420.P3949720427492889853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A134420.P3949720427492889853

namespace A134420

/-- `filter[A134406(n+1), A008966(#)]` -/
def P3949720427492889853.Spec : Prop :=
  ∀ n, P3949720427492889853.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P17498263121593805723

`filter[A002522(n+1), A354819(#)]`
-/

namespace A134420.P17498263121593805723
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A134420.P17498263121593805723

namespace A134420

/-- `filter[A002522(n+1), A354819(#)]` -/
def P17498263121593805723.Spec : Prop :=
  ∀ n, P17498263121593805723.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P2476021846291811215

`filter[A069987(n+1), A354353(#)]`
-/

namespace A134420.P2476021846291811215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069987 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354353 (f1 j).toNat = 1) n)

end

end A134420.P2476021846291811215

namespace A134420

/-- `filter[A069987(n+1), A354353(#)]` -/
def P2476021846291811215.Spec : Prop :=
  ∀ n, P2476021846291811215.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P14958210837213001871

`filter[A069987(n+1), A354819(#)]`
-/

namespace A134420.P14958210837213001871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069987 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A134420.P14958210837213001871

namespace A134420

/-- `filter[A069987(n+1), A354819(#)]` -/
def P14958210837213001871.Spec : Prop :=
  ∀ n, P14958210837213001871.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P16751534953272205202

`filter[A089653(n+1), A354819(#)]`
-/

namespace A134420.P16751534953272205202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A354819 (f1 j).toNat = 1) n)

end

end A134420.P16751534953272205202

namespace A134420

/-- `filter[A089653(n+1), A354819(#)]` -/
def P16751534953272205202.Spec : Prop :=
  ∀ n, P16751534953272205202.a n = A134420 (n + 1)

end A134420

/-! ## A134420.P16377542934274820611

`∩[A003654(n+1), A134406(n+1)]`
-/

namespace A134420.P16377542934274820611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003654 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134406 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134420.P16377542934274820611

namespace A134420

/-- `∩[A003654(n+1), A134406(n+1)]` -/
def P16377542934274820611.Spec : Prop :=
  ∀ n, (P16377542934274820611.a n : ℤ) = A134420 (n + 1)

end A134420

/-!
# A134421: Partial sums of A134021.

The programs for A134421, there is no canonical definition to state claims against.
-/

/-! ## A134421.P13399234432129726114

`∑[round(log(∑[sqrt(dr(n+3))]))]`
-/

namespace A134421.P13399234432129726114
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.digitalRoot (n + 3 : ℤ) : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (∑ j ∈ Finset.range (n + 1), f2 j))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P13399234432129726114

/-! ## A134421.P4082078350498161516

`∑[1+a(round(n/3))]` with `a(0)=1, a(1)=1`
-/

namespace A134421.P4082078350498161516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  1 + f1 (SequenceMachineLib.roundAway ((n : ℚ) / 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P4082078350498161516

/-! ## A134421.P9770303114459290098

`∑[fp[∑[3^(n-1)]]]+1`
-/

namespace A134421.P9770303114459290098
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

def f2 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f2 j) 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A134421.P9770303114459290098

/-! ## A134421.P1678095516685654724

`∑[∑[char[2-3*T(n-2,k)]]]` with `a(0)=0, a(1)=-1`
-/

namespace A134421.P1678095516685654724
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0, -1] fun n f3 =>
  2 - 3 * SequenceMachineLib.triUp2 f3 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P1678095516685654724

/-! ## A134421.P992477388211172562

`∑[round(log(∑[4/a(n-1)]))]` with `a(0)=3`
-/

namespace A134421.P992477388211172562
noncomputable section

def f2 : ℕ → ℚ := SequenceMachineLib.rec [3] fun n f2 =>
  4 / f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log ((∑ j ∈ Finset.range (n + 1), f2 j : ℚ) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P992477388211172562

/-! ## A134421.P3249193127748635109

`∑[∑[char[ceil(3^n/2)]]]+1`
-/

namespace A134421.P3249193127748635109
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(3 ^ n : ℚ) / 2⌉

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A134421.P3249193127748635109

/-! ## A134421.P3628971993481293509

`∑[a(floor((n+1)/3))+1]` with `a(0)=1, a(1)=1`
-/

namespace A134421.P3628971993481293509
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 ⌊(n + 1 : ℚ) / 3⌋.toNat + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P3628971993481293509

/-! ## A134421.P2293056009790407925

`∑[A134021(n)]`
-/

namespace A134421.P2293056009790407925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134021 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P2293056009790407925

/-! ## A134421.P1972475912805622048

`∑[A081604(2*n)]`
-/

namespace A134421.P1972475912805622048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081604 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P1972475912805622048

/-! ## A134421.P18245278913108150581

`∑[round(log(A183422(n+1)))]`
-/

namespace A134421.P18245278913108150581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.log (A183422 (n + 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134421.P18245278913108150581

/-!
# A134422: Square numbers which are sums of 2 distinct nonzero squares.

The programs for A134422, the canonical program `A134422.P8034551626620170611` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134422 has offset 1).

The definition of A134422 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A009003, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A134422.P8034551626620170611

`A009003(n+1)²`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A134422

/-- `A009003(n+1)²` -/
def P8034551626620170611.Spec : Prop :=
  ∀ n, P8034551626620170611.a n = A134422 (n + 1)

theorem P8034551626620170611.correct : P8034551626620170611.Spec := by
  intro n
  simp only [A134422, Nat.add_sub_cancel]

end A134422

/-! ## A134422.P15953116593938288650

`A292313(1+n)/3`
-/

namespace A134422.P15953116593938288650
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A292313 (1 + n) : ℚ) / 3

end

end A134422.P15953116593938288650

namespace A134422

/-- `A292313(1+n)/3` -/
def P15953116593938288650.Spec : Prop :=
  ∀ n, P15953116593938288650.a n = (A134422 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15953116593938288650.correct : P15953116593938288650.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134422] [A134422.P15953116593938288650.a, A134422.P8034551626620170611.a] [A009003, A009003.P4153996351455582682.f1, A009003.P4153996351455582682.a, A292313, A292313.P8889937152342281429.a, A004144, A004144.P913922460274700359.a, A050804, A050804.P602634809057237247.a, A081324, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a]

end A134422

/-! ## A134422.P15805961741617464367

`A009003(1+n)^2`
-/

namespace A134422.P15805961741617464367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009003 (1 + n) ^ 2

end

end A134422.P15805961741617464367

namespace A134422

/-- `A009003(1+n)^2` -/
def P15805961741617464367.Spec : Prop :=
  ∀ n, P15805961741617464367.a n = A134422 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P15805961741617464367.correct : P15805961741617464367.Spec := by
  intro n
  simp only [A134422, Nat.add_sub_cancel, A134422.P15805961741617464367.a, A134422.P8034551626620170611.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134422

/-! ## A134422.P3842345444869461210

`(A072592(1+n)/2)²`
-/

namespace A134422.P3842345444869461210
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A072592 (1 + n) : ℚ) / 2) ^ 2

end

end A134422.P3842345444869461210

namespace A134422

/-- `(A072592(1+n)/2)²` -/
def P3842345444869461210.Spec : Prop :=
  ∀ n, P3842345444869461210.a n = (A134422 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3842345444869461210.correct : P3842345444869461210.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134422] [A134422.P3842345444869461210.a, A134422.P8034551626620170611.a] [A009003, A009003.P4153996351455582682.f1, A009003.P4153996351455582682.a, A072592, A072592.P3017284684776919269.a, A004144, A004144.P913922460274700359.a, A050804, A050804.P602634809057237247.a, A081324, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a]

end A134422

/-! ## A134422.P11186544364289506201

`A088896(n+1)^(2/3)`
-/

namespace A134422.P11186544364289506201
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A088896 (n + 1) : ℝ) ^ ((2 : ℚ) / 3 : ℝ)

end

end A134422.P11186544364289506201

namespace A134422

/-- `A088896(n+1)^(2/3)` -/
def P11186544364289506201.Spec : Prop :=
  ∀ n, P11186544364289506201.a n = (A134422 (n + 1) : ℝ)

end A134422

/-! ## A134422.P1095889738674031362

`(lt[0, A046080(n+1)]+1)²`
-/

namespace A134422.P1095889738674031362
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046080 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P1095889738674031362

namespace A134422

/-- `(lt[0, A046080(n+1)]+1)²` -/
def P1095889738674031362.Spec : Prop :=
  ∀ n, (P1095889738674031362.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P5976897021001479277

`A088896(n+1)/A009003(n+1)`
-/

namespace A134422.P5976897021001479277
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A088896 (n + 1) : ℚ) / (A009003 (n + 1) : ℚ)

end

end A134422.P5976897021001479277

namespace A134422

/-- `A088896(n+1)/A009003(n+1)` -/
def P5976897021001479277.Spec : Prop :=
  ∀ n, P5976897021001479277.a n = (A134422 (n + 1) : ℚ)

end A134422

/-! ## A134422.P17839734007623818707

`∪[A009177(n+1), A084645(n+1)]²`
-/

namespace A134422.P17839734007623818707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084645 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A134422.P17839734007623818707

namespace A134422

/-- `∪[A009177(n+1), A084645(n+1)]²` -/
def P17839734007623818707.Spec : Prop :=
  ∀ n, (P17839734007623818707.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P1373107642439305952

`∪[A009177(n+1), A209922(n+1)]²`
-/

namespace A134422.P1373107642439305952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009177 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209922 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n ^ 2

end

end A134422.P1373107642439305952

namespace A134422

/-- `∪[A009177(n+1), A209922(n+1)]²` -/
def P1373107642439305952.Spec : Prop :=
  ∀ n, (P1373107642439305952.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P7646535087157023228

`A009003(A000027(n+1))*A009003(n+1)`
-/

namespace A134422.P7646535087157023228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009003 (A000027 (n + 1)).toNat * A009003 (n + 1)

end

end A134422.P7646535087157023228

namespace A134422

/-- `A009003(A000027(n+1))*A009003(n+1)` -/
def P7646535087157023228.Spec : Prop :=
  ∀ n, P7646535087157023228.a n = A134422 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7646535087157023228.correct : P7646535087157023228.Spec := by
  sequence_tactic Tactics.window7_closers_references [A134422] [A134422.P7646535087157023228.a, A134422.P8034551626620170611.a] [A000027, A000027.P10331202704469894836.a, A009003, A009003.P4153996351455582682.f1, A009003.P4153996351455582682.a, A004144, A004144.P913922460274700359.a, A050804, A050804.P602634809057237247.a, A081324, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a]

end A134422

/-! ## A134422.P13692507301599252922

`(A072592(n+1)-A009003(n+1))*A009003(n+1)`
-/

namespace A134422.P13692507301599252922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A072592 (n + 1) - A009003 (n + 1)) * A009003 (n + 1)

end

end A134422.P13692507301599252922

namespace A134422

/-- `(A072592(n+1)-A009003(n+1))*A009003(n+1)` -/
def P13692507301599252922.Spec : Prop :=
  ∀ n, P13692507301599252922.a n = A134422 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13692507301599252922.correct : P13692507301599252922.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134422] [A134422.P13692507301599252922.a, A134422.P8034551626620170611.a] [A009003, A009003.P4153996351455582682.f1, A009003.P4153996351455582682.a, A072592, A072592.P3017284684776919269.a, A004144, A004144.P913922460274700359.a, A050804, A050804.P602634809057237247.a, A081324, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a]

end A134422

/-! ## A134422.P15695961838669392792

`(A009003(n+2)-A278647(n+1))*A009003(n+1)`
-/

namespace A134422.P15695961838669392792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A009003 (n + 2) - A278647 (n + 1)) * A009003 (n + 1)

end

end A134422.P15695961838669392792

namespace A134422

/-- `(A009003(n+2)-A278647(n+1))*A009003(n+1)` -/
def P15695961838669392792.Spec : Prop :=
  ∀ n, P15695961838669392792.a n = A134422 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15695961838669392792.correct : P15695961838669392792.Spec := by
  intro n
  simp only [A134422, Nat.add_sub_cancel, A134422.P15695961838669392792.a, A134422.P8034551626620170611.a, A009003, A009003.P4153996351455582682.f1, A009003.P4153996351455582682.a, A278647, A278647.P12690470526946050067.a, A004144, A004144.P913922460274700359.a, A050804, A050804.P602634809057237247.a, A081324, A081324.P12063373289040437378.f1, A081324.P12063373289040437378.f2, A081324.P12063373289040437378.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134422

/-! ## A134422.P3819083337733960783

`∩[n², A266927(n+1)]`
-/

namespace A134422.P3819083337733960783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266927 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134422.P3819083337733960783

namespace A134422

/-- `∩[n², A266927(n+1)]` -/
def P3819083337733960783.Spec : Prop :=
  ∀ n, (P3819083337733960783.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P15523062453596687017

`lt[1, A063014(n)]²`
-/

namespace A134422.P15523062453596687017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063014 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n ^ 2

end

end A134422.P15523062453596687017

namespace A134422

/-- `lt[1, A063014(n)]²` -/
def P15523062453596687017.Spec : Prop :=
  ∀ n, (P15523062453596687017.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P6189271320981909713

`(lt[0, A005080(n+1)]+1)²`
-/

namespace A134422.P6189271320981909713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005080 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P6189271320981909713

namespace A134422

/-- `(lt[0, A005080(n+1)]+1)²` -/
def P6189271320981909713.Spec : Prop :=
  ∀ n, (P6189271320981909713.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P10541711797147722344

`(lt[0, A005081(n+1)]+1)²`
-/

namespace A134422.P10541711797147722344
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005081 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P10541711797147722344

namespace A134422

/-- `(lt[0, A005081(n+1)]+1)²` -/
def P10541711797147722344.Spec : Prop :=
  ∀ n, (P10541711797147722344.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P11955082861509379178

`(lt[0, A108707(n+1)]+1)²`
-/

namespace A134422.P11955082861509379178
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108707 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P11955082861509379178

namespace A134422

/-- `(lt[0, A108707(n+1)]+1)²` -/
def P11955082861509379178.Spec : Prop :=
  ∀ n, (P11955082861509379178.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P17931553722577973024

`(lt[0, A108708(n+1)]+1)²`
-/

namespace A134422.P17931553722577973024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108708 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P17931553722577973024

namespace A134422

/-- `(lt[0, A108708(n+1)]+1)²` -/
def P17931553722577973024.Spec : Prop :=
  ∀ n, (P17931553722577973024.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P13769482213072989580

`(lt[1, A170818(n+1)]+1)²`
-/

namespace A134422.P13769482213072989580
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170818 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P13769482213072989580

namespace A134422

/-- `(lt[1, A170818(n+1)]+1)²` -/
def P13769482213072989580.Spec : Prop :=
  ∀ n, (P13769482213072989580.a n : ℤ) = A134422 (n + 1)

end A134422

/-! ## A134422.P16706160959078559672

`(lt[1, A256452(n+1)]+1)²`
-/

namespace A134422.P16706160959078559672
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256452 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1) ^ 2

end

end A134422.P16706160959078559672

namespace A134422

/-- `(lt[1, A256452(n+1)]+1)²` -/
def P16706160959078559672.Spec : Prop :=
  ∀ n, (P16706160959078559672.a n : ℤ) = A134422 (n + 1)

end A134422

/-!
# A134423: Triangle read by rows: T(n,k) is the number of paths in the first quadrant from (0,0) to (n,0) using steps U=(1,1), D=(1,-1), h=(1,0) and H=(2,0), such that the area between the x-axis and the path is k (n>=0, 0<=k<=floor(n^2/4)).

The programs for A134423, there is no canonical definition to state claims against.
-/

/-! ## A134423.P16291781433080080761

`A120250(A215366(n)^A212382(n))`
-/

namespace A134423.P16291781433080080761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120250 (SequenceMachineLib.roundAway ((A215366 n : ℚ) ^ (A212382 n : ℤ))).toNat

end

end A134423.P16291781433080080761

/-! ## A134423.P12441932076640744026

`A000005(A118851(n)^A265005(n+1))`
-/

namespace A134423.P12441932076640744026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A118851 n : ℚ) ^ (A265005 (n + 1) : ℤ))).toNat

end

end A134423.P12441932076640744026

/-! ## A134423.P16264459945450222682

`A204927(n+1)+A098854(A204928(n+1))`
-/

namespace A134423.P16264459945450222682
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204927 (n + 1) + A098854 (A204928 (n + 1)).toNat

end

end A134423.P16264459945450222682

/-! ## A134423.P16760232934343181871

`A105150(A344607(n+3)-A105153(2*n))`
-/

namespace A134423.P16760232934343181871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105150 (A344607 (n + 3) - A105153 (2 * n)).toNat

end

end A134423.P16760232934343181871

/-! ## A134423.P8485456810310436869

`A233905(A334436(n))+A057427(A029744(2*(n+1)))`
-/

namespace A134423.P8485456810310436869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233905 (A334436 n).toNat + A057427 (A029744 (2 * (n + 1))).toNat

end

end A134423.P8485456810310436869

/-!
# A134424: Area under all paths in the first quadrant from (0,0) to (n,0) using steps U=(1,1), D=(1,-1), h=(1,0) and H=(2,0).

The programs for A134424, there is no canonical definition to state claims against.
-/

/-! ## A134424.P6058049859700754209

`A268584(A000105(n))+A094578(n)`
-/

namespace A134424.P6058049859700754209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268584 (A000105 n).toNat + A094578 n

end

end A134424.P6058049859700754209

/-! ## A134424.P4425394359680872527

`A106228(n)-A068909(A322705(n))`
-/

namespace A134424.P4425394359680872527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106228 n - A068909 (A322705 n).toNat

end

end A134424.P4425394359680872527

/-! ## A134424.P10855069543797074200

`A148736(n)-A366627(A148731(n))`
-/

namespace A134424.P10855069543797074200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148736 n - A366627 (A148731 n).toNat

end

end A134424.P10855069543797074200

/-!
# A134425: Number of paths of length n in the first quadrant, starting at the origin and consisting of 2 kinds of upsteps U=(1,1) (U1 and U2), 3 kinds of flatsteps F=(1,0) (F1, F2 and F3) and 1 kind of downsteps D=(1,-1).

The programs for A134425, the canonical program `A134425.P9961486418266130695` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134425 has offset 0).

The definition of A134425 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134425.P10871240729532363129

`A321574(n+1)/4`
-/

namespace A134425.P10871240729532363129
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A321574 (n + 1) : ℚ) / 4

end

end A134425.P10871240729532363129

namespace A134425

/-- `A321574(n+1)/4` -/
def P10871240729532363129.Spec : Prop :=
  ∀ n, P10871240729532363129.a n = (A134425 n : ℚ)

end A134425

/-! ## A134425.P3415509038943674710

`Δ[∑[A321574(n)]/4]`
-/

namespace A134425.P3415509038943674710
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321574 n

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℤ) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134425.P3415509038943674710

namespace A134425

/-- `Δ[∑[A321574(n)]/4]` -/
def P3415509038943674710.Spec : Prop :=
  ∀ n, P3415509038943674710.a n = (A134425 n : ℚ)

end A134425

/-! ## A134425.P9961486418266130695

`6*a(n-1)-A001003(n)` with `a(0)=1`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134425

/-- `6*a(n-1)-A001003(n)` -/
def P9961486418266130695.Spec : Prop :=
  ∀ n, P9961486418266130695.a n = A134425 n

theorem P9961486418266130695.correct : P9961486418266130695.Spec := by
  intro n
  simp only [A134425]

end A134425

/-! ## A134425.P8753965371940693634

`A085403(n+1)/2+6*a(n-1)` with `a(0)=1`
-/

namespace A134425.P8753965371940693634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A085403 (n + 1) : ℚ) / 2 + 6 * a (n - 1)

end

end A134425.P8753965371940693634

namespace A134425

/-- `A085403(n+1)/2+6*a(n-1)` -/
def P8753965371940693634.Spec : Prop :=
  ∀ n, P8753965371940693634.a n = (A134425 n : ℚ)

end A134425

/-! ## A134425.P9130449502171300371

`6*a(n-1)-A104219(A000217(n))` with `a(0)=1`
-/

namespace A134425.P9130449502171300371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  6 * a (n - 1) - A104219 (A000217 n).toNat

end

end A134425.P9130449502171300371

namespace A134425

/-- `6*a(n-1)-A104219(A000217(n))` -/
def P9130449502171300371.Spec : Prop :=
  ∀ n, P9130449502171300371.a n = A134425 n

end A134425

/-! ## A134425.P13189973190835252594

`∑{#}[n, C(n, #)*A151251(#)]`
-/

namespace A134425.P13189973190835252594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A151251 k

end

end A134425.P13189973190835252594

namespace A134425

/-- `∑{#}[n, C(n, #)*A151251(#)]` -/
def P13189973190835252594.Spec : Prop :=
  ∀ n, P13189973190835252594.a n = A134425 n

end A134425

/-!
# A134426: Triangle read by rows: T(n,k) is the number of paths of length n in the first quadrant, starting at the origin, ending at height k and consisting of 2 kind of upsteps U=(1,1) (U1 and U2), 3 kind of flatsteps F=(1,0) (F1, F2 and F3) and 1 kind of downsteps D=(1,-1).

The programs for A134426, there is no canonical definition to state claims against.
-/

/-! ## A134426.P7998544029610032077

`2*T(n-1,k-1)+3*T(n-1,k)+T(n-1,k+1)` with `a(0)=1`
-/

namespace A134426.P7998544029610032077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n + 3 * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpRight a n

end

end A134426.P7998544029610032077

/-! ## A134426.P13427460944981842570

`A059268(n)*A110440(n)`
-/

namespace A134426.P13427460944981842570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059268 n * A110440 n

end

end A134426.P13427460944981842570

/-! ## A134426.P11163812306690504060

`A000079(col(n))*A110440(n)`
-/

namespace A134426.P11163812306690504060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (SequenceMachineLib.triCol n) * A110440 n

end

end A134426.P11163812306690504060

/-! ## A134426.P7964187385071436471

`2^A002262(n)*A110440(n)`
-/

namespace A134426.P7964187385071436471
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A002262 n : ℤ) * (A110440 n : ℚ)

end

end A134426.P7964187385071436471

/-! ## A134426.P7492365368071984303

`2^val(A036561(n), 3)*A110440(n)`
-/

namespace A134426.P7492365368071984303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ SequenceMachineLib.valuation (A036561 n).toNat 3 : ℤ) * A110440 n

end

end A134426.P7492365368071984303

/-!
# A134427: Numbers k such that k^2 + 1 is a composite squarefree number.

The programs for A134427, the canonical program `A134427.P16697126977781777019` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134427 has offset 1).

The definition of A134427 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8111 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134427.P12608882557689823197

`floor(sqrt(A134420(1+n)))`
-/

namespace A134427.P12608882557689823197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A134420 (1 + n))

end

end A134427.P12608882557689823197

namespace A134427

/-- `floor(sqrt(A134420(1+n)))` -/
def P12608882557689823197.Spec : Prop :=
  ∀ n, P12608882557689823197.a n = A134427 (n + 1)

end A134427

/-! ## A134427.P17431517657651404574

`round(sqrt(A134420(n+1)))`
-/

namespace A134427.P17431517657651404574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A134420 (n + 1) : ℝ))

end

end A134427.P17431517657651404574

namespace A134427

/-- `round(sqrt(A134420(n+1)))` -/
def P17431517657651404574.Spec : Prop :=
  ∀ n, P17431517657651404574.a n = A134427 (n + 1)

end A134427

/-! ## A134427.P13935393263743984869

`∩[A049533(n+1), A134407(n+1)]`
-/

namespace A134427.P13935393263743984869
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049533 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134407 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134427.P13935393263743984869

namespace A134427

/-- `∩[A049533(n+1), A134407(n+1)]` -/
def P13935393263743984869.Spec : Prop :=
  ∀ n, (P13935393263743984869.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P16697126977781777019

`lt[2, A278162(n)%12]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A134427

/-- `lt[2, A278162(n)%12]` -/
def P16697126977781777019.Spec : Prop :=
  ∀ n, (P16697126977781777019.a n : ℤ) = A134427 (n + 1)

theorem P16697126977781777019.correct : P16697126977781777019.Spec := by
  intro n
  simp only [A134427, Nat.add_sub_cancel]

end A134427

/-! ## A134427.P16772887695552988659

`filter[A134407(n+1), A059592(#)]`
-/

namespace A134427.P16772887695552988659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134407 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A059592 (f1 j).toNat = 1) n)

end

end A134427.P16772887695552988659

namespace A134427

/-- `filter[A134407(n+1), A059592(#)]` -/
def P16772887695552988659.Spec : Prop :=
  ∀ n, P16772887695552988659.a n = A134427 (n + 1)

end A134427

/-! ## A134427.P4061126429180008991

`lt[2, A014673(A278162(n))]`
-/

namespace A134427.P4061126429180008991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014673 (A278162 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A134427.P4061126429180008991

namespace A134427

/-- `lt[2, A014673(A278162(n))]` -/
def P4061126429180008991.Spec : Prop :=
  ∀ n, (P4061126429180008991.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P1569751078968888192

`eq[A260190(A278162(n)), A260196(n)]`
-/

namespace A134427.P1569751078968888192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260190 (A278162 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134427.P1569751078968888192

namespace A134427

/-- `eq[A260190(A278162(n)), A260196(n)]` -/
def P1569751078968888192.Spec : Prop :=
  ∀ n, (P1569751078968888192.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P1264053335998347885

`lt[A000010(n²+1)+1, A059591(n)]`
-/

namespace A134427.P1264053335998347885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n ^ 2 + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059591 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134427.P1264053335998347885

namespace A134427

/-- `lt[A000010(n²+1)+1, A059591(n)]` -/
def P1264053335998347885.Spec : Prop :=
  ∀ n, (P1264053335998347885.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P1891388764443571302

`eq[2, dr(A000040(A101296(n²+1)+1))]`
-/

namespace A134427.P1891388764443571302
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A000040 (A101296 (n ^ 2 + 1) + 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134427.P1891388764443571302

namespace A134427

/-- `eq[2, dr(A000040(A101296(n²+1)+1))]` -/
def P1891388764443571302.Spec : Prop :=
  ∀ n, (P1891388764443571302.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P11234387782573298698

`lt[A059100(n), A000203(A059591(n))]`
-/

namespace A134427.P11234387782573298698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059100 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A059591 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134427.P11234387782573298698

namespace A134427

/-- `lt[A059100(n), A000203(A059591(n))]` -/
def P11234387782573298698.Spec : Prop :=
  ∀ n, (P11234387782573298698.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P3018108233800349464

`lt[A059592(n), A001221(A059591(n))]`
-/

namespace A134427.P3018108233800349464
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059592 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A059591 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A134427.P3018108233800349464

namespace A134427

/-- `lt[A059592(n), A001221(A059591(n))]` -/
def P3018108233800349464.Spec : Prop :=
  ∀ n, (P3018108233800349464.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P12246980775222324006

`eq[2, A317751(n²+1)]`
-/

namespace A134427.P12246980775222324006
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317751 (n ^ 2 + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134427.P12246980775222324006

namespace A134427

/-- `eq[2, A317751(n²+1)]` -/
def P12246980775222324006.Spec : Prop :=
  ∀ n, (P12246980775222324006.a n : ℤ) = A134427 (n + 1)

end A134427

/-! ## A134427.P16114256798254586591

`eq[3, A316314(3*A316314(n²+1)+1)]`
-/

namespace A134427.P16114256798254586591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316314 (3 * A316314 (n ^ 2 + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134427.P16114256798254586591

namespace A134427

/-- `eq[3, A316314(3*A316314(n²+1)+1)]` -/
def P16114256798254586591.Spec : Prop :=
  ∀ n, (P16114256798254586591.a n : ℤ) = A134427 (n + 1)

end A134427

/-!
# A134428: Primes formed by concatenating k with k+1, where k+1 is a prime.

The programs for A134428, there is no canonical definition to state claims against.
-/

/-! ## A134428.P644909307048521642

`∩[A030458(n+1), A280376(n+1)]`
-/

namespace A134428.P644909307048521642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P644909307048521642

/-! ## A134428.P7050075753996031576

`∩[A052087(n+1), A280376(n+1)]`
-/

namespace A134428.P7050075753996031576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P7050075753996031576

/-! ## A134428.P17171942880782970480

`∩[A154530(n+1), A280376(n+1)]`
-/

namespace A134428.P17171942880782970480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154530 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P17171942880782970480

/-! ## A134428.P4614330061939776958

`A127421(A396878(n+1))`
-/

namespace A134428.P4614330061939776958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127421 (A396878 (n + 1)).toNat

end

end A134428.P4614330061939776958

/-! ## A134428.P10002521763309994381

`∩[A001704(n+1), A280376(n+1)]`
-/

namespace A134428.P10002521763309994381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001704 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P10002521763309994381

/-! ## A134428.P2062833251007171833

`∩[A127421(n+1), A280376(n+1)]`
-/

namespace A134428.P2062833251007171833
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127421 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P2062833251007171833

/-! ## A134428.P713367696488844865

`∩[A127421(A006093(n+1)+1), A052087(n+1)]`
-/

namespace A134428.P713367696488844865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127421 (A006093 (n + 1) + 1).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P713367696488844865

/-! ## A134428.P16803349364523927665

`∩[A280376(n+1), A030656(n)]`
-/

namespace A134428.P16803349364523927665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030656 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P16803349364523927665

/-! ## A134428.P12725712632511914018

`A049852(A396878(n+1)-1)`
-/

namespace A134428.P12725712632511914018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049852 (A396878 (n + 1) - 1).toNat

end

end A134428.P12725712632511914018

/-! ## A134428.P15760800149569264960

`∩[A280376(n+1), A275238(n)]`
-/

namespace A134428.P15760800149569264960
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275238 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P15760800149569264960

/-! ## A134428.P12065039647170814508

`∩[A030458(n+1), A049852(n+1)]`
-/

namespace A134428.P12065039647170814508
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030458 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049852 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P12065039647170814508

/-! ## A134428.P10589056780290538333

`∩[A049852(n+1), A052087(n+1)]`
-/

namespace A134428.P10589056780290538333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049852 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052087 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P10589056780290538333

/-! ## A134428.P3076807753294286982

`∩[A049852(n+1), A154530(n+1)]`
-/

namespace A134428.P3076807753294286982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049852 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154530 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P3076807753294286982

/-! ## A134428.P9436304521959090710

`∩[A035333(n+1), A280376(n+1)]`
-/

namespace A134428.P9436304521959090710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035333 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280376 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A134428.P9436304521959090710

/-!
# A134429: a(n) = (-1)^(1 + n) * 2 * ( -1/2 -n + (-1)^((1 + n)*(2 + n)/2)).

The programs for A134429, the canonical program `A134429.P17278861480416670295` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134429 has offset 0).

The definition of A134429 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134429.P17278861480416670295

`(-1)^(1+n)*2*(-1/2-n+(-1)^((1+n)*(2+n)/2))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134429

/-- `(-1)^(1+n)*2*(-1/2-n+(-1)^((1+n)*(2+n)/2))` -/
def P17278861480416670295.Spec : Prop :=
  ∀ n, P17278861480416670295.a n = (A134429 n : ℝ)

end A134429

/-! ## A134429.P16814526685944268172

`Δ[xor(Δ[xor(1, n)], n)]`
-/

namespace A134429.P16814526685944268172
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134429.P16814526685944268172

namespace A134429

/-- `Δ[xor(Δ[xor(1, n)], n)]` -/
def P16814526685944268172.Spec : Prop :=
  ∀ n, P16814526685944268172.a n = A134429 n

end A134429

/-! ## A134429.P14659579748620812090

`ogf((3+x-x^2-3x^3)/(1+2x+2x^2+2x^3+x^4))`
-/

namespace A134429.P14659579748620812090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1, -1, -3] [1, 2, 2, 2, 1] n

end

end A134429.P14659579748620812090

namespace A134429

/-- `ogf((3+x-x^2-3x^3)/(1+2x+2x^2+2x^3+x^4))` -/
def P14659579748620812090.Spec : Prop :=
  ∀ n, P14659579748620812090.a n = A134429 n

end A134429

/-! ## A134429.P6198395607552531381

`(xor(2, n)+n+1)*(-1)^n`
-/

namespace A134429.P6198395607552531381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 n + (n + 1) : ℤ) * (-1) ^ n

end

end A134429.P6198395607552531381

namespace A134429

/-- `(xor(2, n)+n+1)*(-1)^n` -/
def P6198395607552531381.Spec : Prop :=
  ∀ n, P6198395607552531381.a n = A134429 n

end A134429

/-! ## A134429.P10971825761306755265

`(xor(2, n)+n+1)/(-1)^n`
-/

namespace A134429.P10971825761306755265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 2 n + (n + 1) : ℚ) / ((-1) ^ n : ℚ)

end

end A134429.P10971825761306755265

namespace A134429

/-- `(xor(2, n)+n+1)/(-1)^n` -/
def P10971825761306755265.Spec : Prop :=
  ∀ n, P10971825761306755265.a n = (A134429 n : ℚ)

end A134429

/-! ## A134429.P6860148475147675385

`or(4, A157142(n))-2`
-/

namespace A134429.P6860148475147675385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 4 (A157142 n) - 2

end

end A134429.P6860148475147675385

namespace A134429

/-- `or(4, A157142(n))-2` -/
def P6860148475147675385.Spec : Prop :=
  ∀ n, P6860148475147675385.a n = A134429 n

end A134429

/-! ## A134429.P13104757190056376334

`xor(xor(2, n)+n, A033999(n))`
-/

namespace A134429.P13104757190056376334
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (Nat.xor 2 n + n : ℤ) (A033999 n)

end

end A134429.P13104757190056376334

namespace A134429

/-- `xor(xor(2, n)+n, A033999(n))` -/
def P13104757190056376334.Spec : Prop :=
  ∀ n, P13104757190056376334.a n = A134429 n

end A134429

/-! ## A134429.P15126076368911951365

`A134314(n-1)+a(n-1)` with `a(0)=3`
-/

namespace A134429.P15126076368911951365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A134314 (n - 1) + a (n - 1)

end

end A134429.P15126076368911951365

namespace A134429

/-- `A134314(n-1)+a(n-1)` -/
def P15126076368911951365.Spec : Prop :=
  ∀ n, P15126076368911951365.a n = A134429 n

end A134429

/-! ## A134429.P9661698488785532259

`A038608(xor(2, n))-A038608(n+1)`
-/

namespace A134429.P9661698488785532259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038608 (Nat.xor 2 n) - A038608 (n + 1)

end

end A134429.P9661698488785532259

namespace A134429

/-- `A038608(xor(2, n))-A038608(n+1)` -/
def P9661698488785532259.Spec : Prop :=
  ∀ n, P9661698488785532259.a n = A134429 n

end A134429

/-! ## A134429.P7673458083478807893

`A057077(n+1)+A157142(n)+A057077(n+1)`
-/

namespace A134429.P7673458083478807893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (n + 1) + (A157142 n + A057077 (n + 1))

end

end A134429.P7673458083478807893

namespace A134429

/-- `A057077(n+1)+A157142(n)+A057077(n+1)` -/
def P7673458083478807893.Spec : Prop :=
  ∀ n, P7673458083478807893.a n = A134429 n

end A134429

/-! ## A134429.P4118842395804880044

`A157142(n)+A066043(n+2)/A030640(n+1)`
-/

namespace A134429.P4118842395804880044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A157142 n : ℚ) + (A066043 (n + 2) : ℚ) / (A030640 (n + 1) : ℚ)

end

end A134429.P4118842395804880044

namespace A134429

/-- `A157142(n)+A066043(n+2)/A030640(n+1)` -/
def P4118842395804880044.Spec : Prop :=
  ∀ n, P4118842395804880044.a n = (A134429 n : ℚ)

end A134429

/-! ## A134429.P5389787756412968313

`Δ[Δ[A134405(n)]]`
-/

namespace A134429.P5389787756412968313
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134405 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134429.P5389787756412968313

namespace A134429

/-- `Δ[Δ[A134405(n)]]` -/
def P5389787756412968313.Spec : Prop :=
  ∀ n, P5389787756412968313.a n = A134429 n

end A134429

/-! ## A134429.P18101377560893264661

`Δ[Δ[A083220(n)-A064455(n+1)]]`
-/

namespace A134429.P18101377560893264661
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083220 n - A064455 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134429.P18101377560893264661

namespace A134429

/-- `Δ[Δ[A083220(n)-A064455(n+1)]]` -/
def P18101377560893264661.Spec : Prop :=
  ∀ n, P18101377560893264661.a n = A134429 n

end A134429

/-! ## A134429.P1736649004123967151

`A030640(2*n)+A066043(n+2)/A030640(n+1)`
-/

namespace A134429.P1736649004123967151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030640 (2 * n) : ℚ) + (A066043 (n + 2) : ℚ) / (A030640 (n + 1) : ℚ)

end

end A134429.P1736649004123967151

namespace A134429

/-- `A030640(2*n)+A066043(n+2)/A030640(n+1)` -/
def P1736649004123967151.Spec : Prop :=
  ∀ n, P1736649004123967151.a n = (A134429 n : ℚ)

end A134429

/-!
# A134430: Period 4: repeat [1, -2, -2, 1].

The programs for A134430, the canonical program `A134430.P12772919969290294464` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134430 has offset 0).

The definition of A134430 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A134430.anchor (n : ℕ) : A134430 n = [1, -2, -2, 1].getD (n % 4) 0` in `Proof.A134.A134430`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134430.P12772919969290294464

`a(n-4)` with `a(0)=1, a(1)=-2, a(2)=-2, a(3)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134430

/-- `a(n-4)` -/
def P12772919969290294464.Spec : Prop :=
  ∀ n, P12772919969290294464.a n = A134430 n

theorem P12772919969290294464.correct : P12772919969290294464.Spec := by
  intro n
  simp only [A134430]

end A134430

/-!
# A134432: Sum of entries in all the arrangements of the set {1,2,...,n} (to n=0 there corresponds the empty set).

The programs for A134432, the canonical program `A134432.P9059587501440405088` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134432 has offset 0).

The definition of A134432 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134432.P9059587501440405088

`(n+1)/2*∑{#}[n, #*#!*C(n, #)]`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134432

/-- `(n+1)/2*∑{#}[n, #*#!*C(n, #)]` -/
def P9059587501440405088.Spec : Prop :=
  ∀ n, P9059587501440405088.a n = (A134432 n : ℚ)

end A134432

/-! ## A134432.P11528168596717670166

`(1+n)/2*A093964(n)`
-/

namespace A134432.P11528168596717670166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / 2 * (A093964 n : ℚ)

end

end A134432.P11528168596717670166

namespace A134432

/-- `(1+n)/2*A093964(n)` -/
def P11528168596717670166.Spec : Prop :=
  ∀ n, P11528168596717670166.a n = (A134432 n : ℚ)

end A134432

/-! ## A134432.P2350454364416469401

`A281912(n)+a(n-1)` with `a(0)=0`
-/

namespace A134432.P2350454364416469401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A281912 n + a (n - 1)

end

end A134432.P2350454364416469401

namespace A134432

/-- `A281912(n)+a(n-1)` -/
def P2350454364416469401.Spec : Prop :=
  ∀ n, P2350454364416469401.a n = A134432 n

end A134432

/-! ## A134432.P3359503897324097308

`∑[n]*A143409(∑[n]+1)`
-/

namespace A134432.P3359503897324097308
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) * A143409 (∑ j ∈ Finset.range (n + 1), f2 j + 1)

end

end A134432.P3359503897324097308

namespace A134432

/-- `∑[n]*A143409(∑[n]+1)` -/
def P3359503897324097308.Spec : Prop :=
  ∀ n, P3359503897324097308.a n = A134432 n

end A134432

/-! ## A134432.P17024143696645390997

`A006183(n+1)/2*∑[n]`
-/

namespace A134432.P17024143696645390997
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006183 (n + 1) : ℚ) / 2 * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ)

end

end A134432.P17024143696645390997

namespace A134432

/-- `A006183(n+1)/2*∑[n]` -/
def P17024143696645390997.Spec : Prop :=
  ∀ n, P17024143696645390997.a n = (A134432 n : ℚ)

end A134432

/-! ## A134432.P12089325133147289006

`∑[A082030(n)-(floor(Δ[e*n!])+1)]`
-/

namespace A134432.P12089325133147289006
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp 1 * (Nat.factorial n : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082030 n - (⌊f2 (n + 1) - f2 n⌋ + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134432.P12089325133147289006

namespace A134432

/-- `∑[A082030(n)-(floor(Δ[e*n!])+1)]` -/
def P12089325133147289006.Spec : Prop :=
  ∀ n, P12089325133147289006.a n = A134432 n

end A134432

/-! ## A134432.P2614309936923469141

`∑[A082030(n)-A001339(n)]`
-/

namespace A134432.P2614309936923469141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082030 n - A001339 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134432.P2614309936923469141

namespace A134432

/-- `∑[A082030(n)-A001339(n)]` -/
def P2614309936923469141.Spec : Prop :=
  ∀ n, P2614309936923469141.a n = A134432 n

end A134432

/-! ## A134432.P7870175473198839156

`∑[A001340(n)-A144495(n)]`
-/

namespace A134432.P7870175473198839156
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001340 n - A144495 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134432.P7870175473198839156

namespace A134432

/-- `∑[A001340(n)-A144495(n)]` -/
def P7870175473198839156.Spec : Prop :=
  ∀ n, P7870175473198839156.a n = A134432 n

end A134432

/-! ## A134432.P16917290452991811048

`A036919(n+1)-∑[A001339(n)]`
-/

namespace A134432.P16917290452991811048
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001339 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036919 (n + 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134432.P16917290452991811048

namespace A134432

/-- `A036919(n+1)-∑[A001339(n)]` -/
def P16917290452991811048.Spec : Prop :=
  ∀ n, P16917290452991811048.a n = A134432 n

end A134432

/-! ## A134432.P212204926180081488

`n*Δ[A038155(n)]-A038155(n)`
-/

namespace A134432.P212204926180081488
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038155 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (f1 (n + 1) - f1 n) - A038155 n

end

end A134432.P212204926180081488

namespace A134432

/-- `n*Δ[A038155(n)]-A038155(n)` -/
def P212204926180081488.Spec : Prop :=
  ∀ n, P212204926180081488.a n = A134432 n

end A134432

/-!
# A134434: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} having k even entries that are followed by a smaller entry (n>=0, k>=0).

The programs for A134434, there is no canonical definition to state claims against.
-/

/-! ## A134434.P15038995556694321524

`A145894(lt[0, A145894(n)])`
-/

namespace A134434.P15038995556694321524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145894 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A134434.P15038995556694321524

/-! ## A134434.P17539189253196856420

`A145891(A271647(n+1)-1)`
-/

namespace A134434.P17539189253196856420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145891 (A271647 (n + 1) - 1).toNat

end

end A134434.P17539189253196856420

/-! ## A134434.P14852779294842058011

`filter[A145894(n), A011558(#)]`
-/

namespace A134434.P14852779294842058011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A011558 (f1 j).toNat = 1) n)

end

end A134434.P14852779294842058011

/-! ## A134434.P14389633511420685514

`filter[A145894(n), A109720(#)]`
-/

namespace A134434.P14389633511420685514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A109720 (f1 j).toNat = 1) n)

end

end A134434.P14389633511420685514

/-! ## A134434.P9131870228965105072

`filter[A145894(n), A145568(#)]`
-/

namespace A134434.P9131870228965105072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145894 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A145568 (f1 j).toNat = 1) n)

end

end A134434.P9131870228965105072

/-!
# A134435: Triangle read by rows: T(n,k) is the number of permutations of {1,2,...,n} having k odd entries that are followed by a smaller entry (n >= 0, k >= 0).

The programs for A134435, there is no canonical definition to state claims against.
-/

/-! ## A134435.P16143555685784501934

`A099259(A136424(n+1))`
-/

namespace A134435.P16143555685784501934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099259 (A136424 (n + 1)).toNat

end

end A134435.P16143555685784501934

/-! ## A134435.P10809920759390528828

`A371531(∏[A289439(n+4)])`
-/

namespace A134435.P10809920759390528828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289439 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371531 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A134435.P10809920759390528828

/-! ## A134435.P17314748803278405478

`A325404(2^A004001(n+1))`
-/

namespace A134435.P17314748803278405478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325404 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A004001 (n + 1) : ℤ))).toNat

end

end A134435.P17314748803278405478

/-! ## A134435.P15231139574036034226

`∏[gcd(A096048(n), A096059(n+1))]`
-/

namespace A134435.P15231139574036034226
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A096048 n) (A096059 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A134435.P15231139574036034226

/-! ## A134435.P15823492976203309826

`A052275(A051451(n+1)/(n+1))`
-/

namespace A134435.P15823492976203309826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052275 (SequenceMachineLib.roundAway ((A051451 (n + 1) : ℚ) / (n + 1 : ℚ))).toNat

end

end A134435.P15823492976203309826

/-!
# A134436: Triangle read by rows: T(n,k) is the number of deco polyominoes of height n with k cells in the second row (0<=k<=n-1; a deco polyomino is a directed column-convex polyomino in which the height, measured along the diagonal, is attained only in the last column).

The programs for A134436, there is no canonical definition to state claims against.
-/

/-! ## A134436.P10702509412361953980

`A056151(n+1)-Δ[A016389(A022166(n))]`
-/

namespace A134436.P10702509412361953980
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016389 (A022166 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056151 (n + 1) - (f1 (n + 1) - f1 n)

end

end A134436.P10702509412361953980

/-! ## A134436.P4899727886172442121

`A056151(n+1)-A016389(A267392(n+1))`
-/

namespace A134436.P4899727886172442121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056151 (n + 1) - A016389 (A267392 (n + 1)).toNat

end

end A134436.P4899727886172442121

/-! ## A134436.P6598525828627856271

`A056151(n+1)+Δ[A185284(A292382(n+1))]`
-/

namespace A134436.P6598525828627856271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185284 (A292382 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056151 (n + 1) + (f1 (n + 1) - f1 n)

end

end A134436.P6598525828627856271

/-!
# A134437: Number of cells in the 2nd rows of all deco polyominoes of height n. A deco polyomino is a directed column-convex polyomino in which the height, measured along the diagonal, is attained only in the last column.

The programs for A134437, the canonical program `A134437.P18264970887442011309` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134437 has offset 1).

The definition of A134437 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134437.P18264970887442011309

`1/4*(3*(n+1)-2)*n*n!`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134437

/-- `1/4*(3*(n+1)-2)*n*n!` -/
def P18264970887442011309.Spec : Prop :=
  ∀ n, P18264970887442011309.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P3025365843612293265

`(3*(n+1)-2)*n*n!/4`
-/

namespace A134437.P3025365843612293265
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((3 * (n + 1) : ℤ) - 2) * (n : ℤ) * (Nat.factorial n : ℤ) : ℚ) / 4

end

end A134437.P3025365843612293265

namespace A134437

/-- `(3*(n+1)-2)*n*n!/4` -/
def P3025365843612293265.Spec : Prop :=
  ∀ n, P3025365843612293265.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P13695081837911402274

`(3*n+1)/4*Δ[n!]`
-/

namespace A134437.P13695081837911402274
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℚ) / 4 * ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A134437.P13695081837911402274

namespace A134437

/-- `(3*n+1)/4*Δ[n!]` -/
def P13695081837911402274.Spec : Prop :=
  ∀ n, P13695081837911402274.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P6589388104185548537

`(3*n+1)*n/4*n!`
-/

namespace A134437.P6589388104185548537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * n + 1 : ℚ) * ((n : ℚ) / 4 * (Nat.factorial n : ℚ))

end

end A134437.P6589388104185548537

namespace A134437

/-- `(3*n+1)*n/4*n!` -/
def P6589388104185548537.Spec : Prop :=
  ∀ n, P6589388104185548537.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P18172257861617643707

`floor(Δ[n²/4*(n-1)]*n!)`
-/

namespace A134437.P18172257861617643707
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℚ) / 4 * ((n : ℤ) - 1 : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (n + 1) - f1 n) * (Nat.factorial n : ℚ)⌋

end

end A134437.P18172257861617643707

namespace A134437

/-- `floor(Δ[n²/4*(n-1)]*n!)` -/
def P18172257861617643707.Spec : Prop :=
  ∀ n, P18172257861617643707.a n = A134437 (n + 1)

end A134437

/-! ## A134437.P12026497248501352306

`n/2*A066114(n)`
-/

namespace A134437.P12026497248501352306
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A066114 n : ℚ)

end

end A134437.P12026497248501352306

namespace A134437

/-- `n/2*A066114(n)` -/
def P12026497248501352306.Spec : Prop :=
  ∀ n, P12026497248501352306.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P10839577859712542749

`n/4*A082033(n)`
-/

namespace A134437.P10839577859712542749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 4 * (A082033 n : ℚ)

end

end A134437.P10839577859712542749

namespace A134437

/-- `n/4*A082033(n)` -/
def P10839577859712542749.Spec : Prop :=
  ∀ n, P10839577859712542749.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P9864796958335627799

`Δ[(n!+1)/4]*A016777(n)`
-/

namespace A134437.P9864796958335627799
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial n + 1 : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (A016777 n : ℚ)

end

end A134437.P9864796958335627799

namespace A134437

/-- `Δ[(n!+1)/4]*A016777(n)` -/
def P9864796958335627799.Spec : Prop :=
  ∀ n, P9864796958335627799.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P8767967982111620797

`(∑[n]+n²)/2*A000142(n)`
-/

namespace A134437.P8767967982111620797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2 : ℕ) : ℚ) / 2 * (A000142 n : ℚ)

end

end A134437.P8767967982111620797

namespace A134437

/-- `(∑[n]+n²)/2*A000142(n)` -/
def P8767967982111620797.Spec : Prop :=
  ∀ n, P8767967982111620797.a n = (A134437 (n + 1) : ℚ)

end A134437

/-! ## A134437.P17073846811049439026

`A180119(n)+A001809(n)`
-/

namespace A134437.P17073846811049439026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180119 n + A001809 n

end

end A134437.P17073846811049439026

namespace A134437

/-- `A180119(n)+A001809(n)` -/
def P17073846811049439026.Spec : Prop :=
  ∀ n, P17073846811049439026.a n = A134437 (n + 1)

end A134437

/-!
# A134438: Number of tilings of a 3 X n rectangle with n trominoes.

The programs for A134438, the canonical program `A134438.P3908405905194749399` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134438 has offset 0).

The definition of A134438 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134438.P4305176330027789783

`ogf((1-x^3)/(1-x-2x^2-6x^3-x^4+x^6))`
-/

namespace A134438.P4305176330027789783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 0, -1] [1, -1, -2, -6, -1, 0, 1] n

end

end A134438.P4305176330027789783

namespace A134438

/-- `ogf((1-x^3)/(1-x-2x^2-6x^3-x^4+x^6))` -/
def P4305176330027789783.Spec : Prop :=
  ∀ n, P4305176330027789783.a n = A134438 n

/-- Found by the tactic `generating_function`. -/
theorem P4305176330027789783.correct : P4305176330027789783.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134438, Nat.add_sub_cancel, A134438.P4305176330027789783.a, A134438.P3908405905194749399.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A134438

/-! ## A134438.P3908405905194749399

`a(n-1)+2*a(n-2)+6*a(n-3)+a(n-4)-a(n-6)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=10, a(4)=23, a(5)=62`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134438

/-- `a(n-1)+2*a(n-2)+6*a(n-3)+a(n-4)-a(n-6)` -/
def P3908405905194749399.Spec : Prop :=
  ∀ n, P3908405905194749399.a n = A134438 n

theorem P3908405905194749399.correct : P3908405905194749399.Spec := by
  intro n
  simp only [A134438]

end A134438

/-! ## A134438.P13198884912906151963

`A233320(eq[3, col(n)])`
-/

namespace A134438.P13198884912906151963
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233320 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A134438.P13198884912906151963

namespace A134438

/-- `A233320(eq[3, col(n)])` -/
def P13198884912906151963.Spec : Prop :=
  ∀ n, P13198884912906151963.a n = A134438 n

end A134438

/-!
# A134441: Last two digits of primes of form 4n+1 (A002144), excluding 5. Leading 0's omitted.

The programs for A134441, there is no canonical definition to state claims against.
-/

/-! ## A134441.P11272737020347471590

`4-or(3, -(5*n))`
-/

namespace A134441.P11272737020347471590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 - Int.lor 3 (-(5 * n : ℤ))

end

end A134441.P11272737020347471590

/-! ## A134441.P17945379622966938086

`fp[-(or(3, -n)/5)]`
-/

namespace A134441.P17945379622966938086
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((Int.lor 3 (-(n : ℤ)) : ℚ) / 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A134441.P17945379622966938086

/-! ## A134441.P4199979386086656840

`or(3, 5*n-1)+2`
-/

namespace A134441.P4199979386086656840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 3 ((5 * n : ℤ) - 1) + 2

end

end A134441.P4199979386086656840

/-! ## A134441.P5471637082824562468

`xor(2, or(3, 5*n+3))`
-/

namespace A134441.P5471637082824562468
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.lor 3 (5 * n + 3))

end

end A134441.P5471637082824562468

/-! ## A134441.P5801055695126164569

`abs(or(3, -(5*n+4)))`
-/

namespace A134441.P5801055695126164569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.lor 3 (-(5 * n + 4 : ℤ))|

end

end A134441.P5801055695126164569

/-!
# A134442: Last two digits of primes of form 4n+3 (A002145). Leading 0's omitted.

The programs for A134442, there is no canonical definition to state claims against.
-/

/-! ## A134442.P5344614325400864745

`or(3, 1+5*n)`
-/

namespace A134442.P5344614325400864745
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 3 (1 + 5 * n)

end

end A134442.P5344614325400864745

/-! ## A134442.P17413727631161457025

`record[lcm(5, or(3, n))/5]`
-/

namespace A134442.P17413727631161457025
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lcm 5 (Nat.lor 3 n) : ℚ) / 5

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134442.P17413727631161457025

/-! ## A134442.P12398120337634354118

`fp[or(3, n)/5]+3`
-/

namespace A134442.P12398120337634354118
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.lor 3 n : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + 3

end

end A134442.P12398120337634354118

/-! ## A134442.P13252616164991083172

`fp[or(3, n-3)/5]`
-/

namespace A134442.P13252616164991083172
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 3 ((n : ℤ) - 3) : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0

end

end A134442.P13252616164991083172

/-! ## A134442.P4253242480521602101

`fp[xor(3, n)/5]+3`
-/

namespace A134442.P4253242480521602101
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.xor 3 n : ℚ) / 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f1 j) 0 + 3

end

end A134442.P4253242480521602101

/-!
# A134443: A007318^2 * A007248.

The programs for A134443, there is no canonical definition to state claims against.
-/

/-! ## A134443.P6561939559190735049

`A065625(A038846(n))*A368520(n+1)`
-/

namespace A134443.P6561939559190735049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065625 (A038846 n).toNat * A368520 (n + 1)

end

end A134443.P6561939559190735049

/-!
# A134444: (A000012 * A128174 + A128174 * A000012) - A000012.

The programs for A134444, the canonical program `A134444.P9215337130777568354` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134444 has offset 0).

The definition of A134444 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134444.P15185707021629720032

`or(1, 1+T(n-1,k+1))` with `a(0)=1`
-/

namespace A134444.P15185707021629720032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (1 + SequenceMachineLib.triUpRight a n)

end

end A134444.P15185707021629720032

namespace A134444

/-- `or(1, 1+T(n-1,k+1))` -/
def P15185707021629720032.Spec : Prop :=
  ∀ n, (P15185707021629720032.a n : ℤ) = A134444 n

end A134444

/-! ## A134444.P4600564014175986072

`or(1, 1+T(n-2,k))` with `a(0)=1`
-/

namespace A134444.P4600564014175986072
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor 1 (1 + SequenceMachineLib.triUp2 a n)

end

end A134444.P4600564014175986072

namespace A134444

/-- `or(1, 1+T(n-2,k))` -/
def P4600564014175986072.Spec : Prop :=
  ∀ n, (P4600564014175986072.a n : ℤ) = A134444 n

end A134444

/-! ## A134444.P13441691941653990116

`gcd(2+T(n-1,k+1), T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A134444.P13441691941653990116
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.gcd (2 + SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpLeft a n)

end

end A134444.P13441691941653990116

namespace A134444

/-- `gcd(2+T(n-1,k+1), T(n-1,k-1))` -/
def P13441691941653990116.Spec : Prop :=
  ∀ n, (P13441691941653990116.a n : ℤ) = A134444 n

end A134444

/-! ## A134444.P16541606281178556802

`or(1, row(n)-col(n))`
-/

namespace A134444.P16541606281178556802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A134444.P16541606281178556802

namespace A134444

/-- `or(1, row(n)-col(n))` -/
def P16541606281178556802.Spec : Prop :=
  ∀ n, P16541606281178556802.a n = A134444 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P16541606281178556802.correct : P16541606281178556802.Spec := by
  sequence_tactic Tactics.offset_window_closers [A134444] [A134444.P16541606281178556802.a, A134444.P9215337130777568354.a] []

end A134444

/-! ## A134444.P6879661624460533568

`lcm(2, 2+T(n-2,k))/2` with `a(0)=1`
-/

namespace A134444.P6879661624460533568
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (Int.lcm 2 (SequenceMachineLib.roundAway (2 + SequenceMachineLib.triUp2 a n)) : ℚ) / 2

end

end A134444.P6879661624460533568

namespace A134444

/-- `lcm(2, 2+T(n-2,k))/2` -/
def P6879661624460533568.Spec : Prop :=
  ∀ n, P6879661624460533568.a n = (A134444 n : ℚ)

end A134444

/-! ## A134444.P8597981076569978287

`T(n-2,k)+T(n-2,k)%2+1` with `a(0)=1`
-/

namespace A134444.P8597981076569978287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2 a n % 2 + 1

end

end A134444.P8597981076569978287

namespace A134444

/-- `T(n-2,k)+T(n-2,k)%2+1` -/
def P8597981076569978287.Spec : Prop :=
  ∀ n, (P8597981076569978287.a n : ℤ) = A134444 n

end A134444

/-! ## A134444.P7827660228605585931

`and(row(n)-col(n), -2)+1`
-/

namespace A134444.P7827660228605585931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) (-2) + 1

end

end A134444.P7827660228605585931

namespace A134444

/-- `and(row(n)-col(n), -2)+1` -/
def P7827660228605585931.Spec : Prop :=
  ∀ n, P7827660228605585931.a n = A134444 n

end A134444

/-! ## A134444.P17304543459481079805

`T(T(n-1,k+1), T(n-1,k+1)-1)+T(n-1,k+1)+1` with `a(0)=1`
-/

namespace A134444.P17304543459481079805
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) - 1) + SequenceMachineLib.triUpRight a n + 1

end

end A134444.P17304543459481079805

namespace A134444

/-- `T(T(n-1,k+1), T(n-1,k+1)-1)+T(n-1,k+1)+1` -/
def P17304543459481079805.Spec : Prop :=
  ∀ n, (P17304543459481079805.a n : ℤ) = A134444 n

end A134444

/-! ## A134444.P4397136933411570014

`-or(1, n-C(comp[∑[n]]-n, 2))`
-/

namespace A134444.P4397136933411570014
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.lor 1 ((n : ℤ) - (Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ))

end

end A134444.P4397136933411570014

namespace A134444

/-- `-or(1, n-C(comp[∑[n]]-n, 2))` -/
def P4397136933411570014.Spec : Prop :=
  ∀ n, P4397136933411570014.a n = A134444 n

end A134444

/-! ## A134444.P6270836488340511135

`T(T(n-1,k+1), T(T(n-1,k+1), 2)+1)+T(n-1,k+1)+1` with `a(0)=1`
-/

namespace A134444.P6270836488340511135
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) (SequenceMachineLib.triAt a ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) 2 + 1 : ℤ) + SequenceMachineLib.triUpRight a n + 1

end

end A134444.P6270836488340511135

namespace A134444

/-- `T(T(n-1,k+1), T(T(n-1,k+1), 2)+1)+T(n-1,k+1)+1` -/
def P6270836488340511135.Spec : Prop :=
  ∀ n, (P6270836488340511135.a n : ℤ) = A134444 n

end A134444

/-! ## A134444.P3394450286949495623

`or(1, C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A134444.P3394450286949495623
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ))

end

end A134444.P3394450286949495623

namespace A134444

/-- `or(1, C(comp[∑[n]]-n, 2)-(n+1))` -/
def P3394450286949495623.Spec : Prop :=
  ∀ n, P3394450286949495623.a n = A134444 n

end A134444

/-! ## A134444.P3789328417259967357

`or(1, C(comp[∑[n]]-n, 2)-1-n)`
-/

namespace A134444.P3789328417259967357
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - 1 - (n : ℤ))

end

end A134444.P3789328417259967357

namespace A134444

/-- `or(1, C(comp[∑[n]]-n, 2)-1-n)` -/
def P3789328417259967357.Spec : Prop :=
  ∀ n, P3789328417259967357.a n = A134444 n

end A134444

/-! ## A134444.P16594263653056043455

`(1-T(n-1,k-1))*(T(n-1,k+1)+1-T(n-1,k-1))+1` with `a(0)=1, a(1)=1`
-/

namespace A134444.P16594263653056043455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (1 - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triUpRight a n + 1 - SequenceMachineLib.triUpLeft a n) + 1

end

end A134444.P16594263653056043455

namespace A134444

/-- `(1-T(n-1,k-1))*(T(n-1,k+1)+1-T(n-1,k-1))+1` -/
def P16594263653056043455.Spec : Prop :=
  ∀ n, P16594263653056043455.a n = A134444 n

end A134444

/-! ## A134444.P14148932430305955124

`row(n)-(col(n)-T(T(n-1,k+1), T(n-1,k)))*T(T(n-1,k+1), T(n-1,k+1))` with `a(0)=1`
-/

namespace A134444.P14148932430305955124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - ((SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n)) * SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUpRight a n)

end

end A134444.P14148932430305955124

namespace A134444

/-- `row(n)-(col(n)-T(T(n-1,k+1), T(n-1,k)))*T(T(n-1,k+1), T(n-1,k+1))` -/
def P14148932430305955124.Spec : Prop :=
  ∀ n, P14148932430305955124.a n = A134444 n

end A134444

/-! ## A134444.P10984318466078338265

`2*ceil((C(comp[∑[n]]-n, 2)-n)/2)-1`
-/

namespace A134444.P10984318466078338265
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌈((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) : ℚ) / 2⌉ - 1

end

end A134444.P10984318466078338265

namespace A134444

/-- `2*ceil((C(comp[∑[n]]-n, 2)-n)/2)-1` -/
def P10984318466078338265.Spec : Prop :=
  ∀ n, P10984318466078338265.a n = A134444 n

end A134444

/-! ## A134444.P10689037576155098929

`T(T(row(n)-2, col(n)), T(n-1,k))+row(n)-col(n)` with `a(0)=1`
-/

namespace A134444.P10689037576155098929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ)) (SequenceMachineLib.triUp a n) + (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)

end

end A134444.P10689037576155098929

namespace A134444

/-- `T(T(row(n)-2, col(n)), T(n-1,k))+row(n)-col(n)` -/
def P10689037576155098929.Spec : Prop :=
  ∀ n, P10689037576155098929.a n = A134444 n

end A134444

/-! ## A134444.P417670100424000857

`2*floor((C(comp[∑[n]]-n, 2)-(n+1))/2)+1`
-/

namespace A134444.P417670100424000857
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ⌊((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℚ) / 2⌋ + 1

end

end A134444.P417670100424000857

namespace A134444

/-- `2*floor((C(comp[∑[n]]-n, 2)-(n+1))/2)+1` -/
def P417670100424000857.Spec : Prop :=
  ∀ n, P417670100424000857.a n = A134444 n

end A134444

/-! ## A134444.P4396212921819242731

`xor(2-gcd(2, comp[∑[4*n]]), C(comp[∑[n]]-n, 2)-(n+1))`
-/

namespace A134444.P4396212921819242731
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (2 - (Nat.gcd 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) : ℤ)) ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ))

end

end A134444.P4396212921819242731

namespace A134444

/-- `xor(2-gcd(2, comp[∑[4*n]]), C(comp[∑[n]]-n, 2)-(n+1))` -/
def P4396212921819242731.Spec : Prop :=
  ∀ n, P4396212921819242731.a n = A134444 n

end A134444

/-! ## A134444.P1213513752762685753

`comp[2*(n²+n)]%2+C(comp[∑[n]]-n, 2)-(n+1)`
-/

namespace A134444.P1213513752762685753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n ^ 2 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n % 2 : ℕ) : ℤ) + ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ))

end

end A134444.P1213513752762685753

namespace A134444

/-- `comp[2*(n²+n)]%2+C(comp[∑[n]]-n, 2)-(n+1)` -/
def P1213513752762685753.Spec : Prop :=
  ∀ n, P1213513752762685753.a n = A134444 n

end A134444

/-! ## A134444.P9215337130777568354

`or(1, A025581(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134444

/-- `or(1, A025581(n))` -/
def P9215337130777568354.Spec : Prop :=
  ∀ n, P9215337130777568354.a n = A134444 n

theorem P9215337130777568354.correct : P9215337130777568354.Spec := by
  intro n
  simp only [A134444]

end A134444

/-!
# A134446: A128174 * A002260.

The programs for A134446, the canonical program `A134446.P11979990693566020530` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134446 has offset 1).

The definition of A134446 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134446.P14891693744110820257

`1+col(n)+T(n-2,k)` with `a(0)=1`
-/

namespace A134446.P14891693744110820257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  1 + SequenceMachineLib.triCol n + SequenceMachineLib.triUp2 a n

end

end A134446.P14891693744110820257

namespace A134446

/-- `1+col(n)+T(n-2,k)` -/
def P14891693744110820257.Spec : Prop :=
  ∀ n, (P14891693744110820257.a n : ℤ) = A134446 (n + 1)

end A134446

/-! ## A134446.P5251465102600270693

`T(n-2,k)-xor(col(n), -1)` with `a(0)=1`
-/

namespace A134446.P5251465102600270693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n - Int.xor (SequenceMachineLib.triCol n : ℤ) (-1)

end

end A134446.P5251465102600270693

namespace A134446

/-- `T(n-2,k)-xor(col(n), -1)` -/
def P5251465102600270693.Spec : Prop :=
  ∀ n, P5251465102600270693.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P4737769874251339193

`1+T(n-1,k+1)+T(n-1,k-1)-T(n-2,k)` with `a(0)=1`
-/

namespace A134446.P4737769874251339193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + SequenceMachineLib.triUpRight a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n

end

end A134446.P4737769874251339193

namespace A134446

/-- `1+T(n-1,k+1)+T(n-1,k-1)-T(n-2,k)` -/
def P4737769874251339193.Spec : Prop :=
  ∀ n, P4737769874251339193.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P12589367272344852227

`T(n,k-1)-T(n-2,k-1)+T(n-2,k)+1` with `a(0)=1`
-/

namespace A134446.P12589367272344852227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n - SequenceMachineLib.triUp2Left a n + (SequenceMachineLib.triUp2 a n + 1)

end

end A134446.P12589367272344852227

namespace A134446

/-- `T(n,k-1)-T(n-2,k-1)+T(n-2,k)+1` -/
def P12589367272344852227.Spec : Prop :=
  ∀ n, P12589367272344852227.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P17910657155950892809

`T(n-2,k)+1-C(∑[char[∑[n]]], 2)+n` with `a(0)=1`
-/

namespace A134446.P17910657155950892809
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2 a n + (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ))

end

end A134446.P17910657155950892809

namespace A134446

/-- `T(n-2,k)+1-C(∑[char[∑[n]]], 2)+n` -/
def P17910657155950892809.Spec : Prop :=
  ∀ n, P17910657155950892809.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P3283659170876500209

`n-C(row(n)+1, 2)+T(n-2,k)+1` with `a(0)=1`
-/

namespace A134446.P3283659170876500209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - (Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + (SequenceMachineLib.triUp2 a n + 1)

end

end A134446.P3283659170876500209

namespace A134446

/-- `n-C(row(n)+1, 2)+T(n-2,k)+1` -/
def P3283659170876500209.Spec : Prop :=
  ∀ n, P3283659170876500209.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P11715961626429628915

`T(n-1,k-1)+floor((row(n)+2-col(n))/2)` with `a(0)=1`
-/

namespace A134446.P11715961626429628915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + ⌊((SequenceMachineLib.triRow n + 2 : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) / 2⌋

end

end A134446.P11715961626429628915

namespace A134446

/-- `T(n-1,k-1)+floor((row(n)+2-col(n))/2)` -/
def P11715961626429628915.Spec : Prop :=
  ∀ n, P11715961626429628915.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P16036521717442435456

`T(row(n)-2, col(n))+col(n)+1` with `a(0)=1`
-/

namespace A134446.P16036521717442435456
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 2) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triCol n + 1

end

end A134446.P16036521717442435456

namespace A134446

/-- `T(row(n)-2, col(n))+col(n)+1` -/
def P16036521717442435456.Spec : Prop :=
  ∀ n, (P16036521717442435456.a n : ℤ) = A134446 (n + 1)

end A134446

/-! ## A134446.P9769421687327807197

`T(n-2,k-1)+T(n-1,k-1)+row(n)+1-(T(n-1,k)+col(n))` with `a(0)=1`
-/

namespace A134446.P9769421687327807197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triRow n : ℤ) + 1 - (SequenceMachineLib.triUp a n + (SequenceMachineLib.triCol n : ℤ))

end

end A134446.P9769421687327807197

namespace A134446

/-- `T(n-2,k-1)+T(n-1,k-1)+row(n)+1-(T(n-1,k)+col(n))` -/
def P9769421687327807197.Spec : Prop :=
  ∀ n, P9769421687327807197.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P8380357445555171118

`(col(n)+1)*(row(n)+1-col(n))-T(n-1,k)` with `a(0)=1`
-/

namespace A134446.P8380357445555171118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ)) - SequenceMachineLib.triUp a n

end

end A134446.P8380357445555171118

namespace A134446

/-- `(col(n)+1)*(row(n)+1-col(n))-T(n-1,k)` -/
def P8380357445555171118.Spec : Prop :=
  ∀ n, P8380357445555171118.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P11979990693566020530

`A002260(n+1)*A115514(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134446

/-- `A002260(n+1)*A115514(n+1)` -/
def P11979990693566020530.Spec : Prop :=
  ∀ n, P11979990693566020530.a n = A134446 (n + 1)

theorem P11979990693566020530.correct : P11979990693566020530.Spec := by
  intro n
  simp only [A134446, Nat.add_sub_cancel]

end A134446

/-! ## A134446.P13637337740202524148

`(A002262(n)+1)*A115514(n+1)`
-/

namespace A134446.P13637337740202524148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A115514 (n + 1)

end

end A134446.P13637337740202524148

namespace A134446

/-- `(A002262(n)+1)*A115514(n+1)` -/
def P13637337740202524148.Spec : Prop :=
  ∀ n, P13637337740202524148.a n = A134446 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P13637337740202524148.correct : P13637337740202524148.Spec := by
  intro n
  simp only [A134446, Nat.add_sub_cancel, A134446.P13637337740202524148.a, A134446.P11979990693566020530.a, A002260, A002260.P9170571874073898642.a, A002262, A002262.P17823619022233514403.a, A115514, A115514.P10787854986318995920.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134446

/-! ## A134446.P1295782663530585857

`(val(A054582(n), 4)+1)*A002260(n+1)`
-/

namespace A134446.P1295782663530585857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.valuation (A054582 n).toNat 4 + 1 : ℤ) * A002260 (n + 1)

end

end A134446.P1295782663530585857

namespace A134446

/-- `(val(A054582(n), 4)+1)*A002260(n+1)` -/
def P1295782663530585857.Spec : Prop :=
  ∀ n, P1295782663530585857.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P6017448889167132250

`ceil(A004736(n+1)/2)*A002260(n+1)`
-/

namespace A134446.P6017448889167132250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A004736 (n + 1) : ℚ) / 2⌉ * A002260 (n + 1)

end

end A134446.P6017448889167132250

namespace A134446

/-- `ceil(A004736(n+1)/2)*A002260(n+1)` -/
def P6017448889167132250.Spec : Prop :=
  ∀ n, P6017448889167132250.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P6634869594964753799

`ceil((A025581(n)+1)/2)*A002260(n+1)`
-/

namespace A134446.P6634869594964753799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A025581 n + 1 : ℚ) / 2⌉ * A002260 (n + 1)

end

end A134446.P6634869594964753799

namespace A134446

/-- `ceil((A025581(n)+1)/2)*A002260(n+1)` -/
def P6634869594964753799.Spec : Prop :=
  ∀ n, P6634869594964753799.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P4042071391514559600

`A002260(n+1)*A008619(A025581(n))`
-/

namespace A134446.P4042071391514559600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A008619 (A025581 n).toNat

end

end A134446.P4042071391514559600

namespace A134446

/-- `A002260(n+1)*A008619(A025581(n))` -/
def P4042071391514559600.Spec : Prop :=
  ∀ n, P4042071391514559600.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P10467648299289955226

`(A002262(n)+1)*A008619(A025581(n))`
-/

namespace A134446.P10467648299289955226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A008619 (A025581 n).toNat

end

end A134446.P10467648299289955226

namespace A134446

/-- `(A002262(n)+1)*A008619(A025581(n))` -/
def P10467648299289955226.Spec : Prop :=
  ∀ n, P10467648299289955226.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P13718935516304600012

`A002260(n+1)*A008621(A099375(n))`
-/

namespace A134446.P13718935516304600012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A008621 (A099375 n).toNat

end

end A134446.P13718935516304600012

namespace A134446

/-- `A002260(n+1)*A008621(A099375(n))` -/
def P13718935516304600012.Spec : Prop :=
  ∀ n, P13718935516304600012.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P13082096393007609851

`A002260(n+1)*A008619(log2(A130321(n)))`
-/

namespace A134446.P13082096393007609851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A008619 (SequenceMachineLib.roundAway (Real.logb 2 (A130321 n : ℝ))).toNat

end

end A134446.P13082096393007609851

namespace A134446

/-- `A002260(n+1)*A008619(log2(A130321(n)))` -/
def P13082096393007609851.Spec : Prop :=
  ∀ n, P13082096393007609851.a n = A134446 (n + 1)

end A134446

/-! ## A134446.P16615443973001946478

`A002260(n+1)*A065033(A004736(n+1))`
-/

namespace A134446.P16615443973001946478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A065033 (A004736 (n + 1)).toNat

end

end A134446.P16615443973001946478

namespace A134446

/-- `A002260(n+1)*A065033(A004736(n+1))` -/
def P16615443973001946478.Spec : Prop :=
  ∀ n, P16615443973001946478.a n = A134446 (n + 1)

end A134446

/-!
# A134447: A002260 * A128174.

The programs for A134447, the canonical program `A134447.P15320589086750567618` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134447 has offset 1).

The definition of A134447 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134447.P13748222474436195592

`col(n)+2*T(n-1,k+1)+1-T(n-2,k)` with `a(0)=1`
-/

namespace A134447.P13748222474436195592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) + 2 * SequenceMachineLib.triUpRight a n + 1 - SequenceMachineLib.triUp2 a n

end

end A134447.P13748222474436195592

namespace A134447

/-- `col(n)+2*T(n-1,k+1)+1-T(n-2,k)` -/
def P13748222474436195592.Spec : Prop :=
  ∀ n, P13748222474436195592.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P13118621087541704773

`A128621(n+1)+T(n-1,k)` with `a(0)=1`
-/

namespace A134447.P13118621087541704773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A128621 (n + 1) + SequenceMachineLib.triUp a n

end

end A134447.P13118621087541704773

namespace A134447

/-- `A128621(n+1)+T(n-1,k)` -/
def P13118621087541704773.Spec : Prop :=
  ∀ n, P13118621087541704773.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P14169347661159813877

`ceil((C(comp[∑[n]]-n, 2)-n)/2)*A008619(n-C(∑[char[∑[n+1]]], 2))`
-/

namespace A134447.P14169347661159813877
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ) : ℚ) / 2⌉ * A008619 (n - Nat.choose (∑ j ∈ Finset.range (n + 1), f3 j) 2)

end

end A134447.P14169347661159813877

namespace A134447

/-- `ceil((C(comp[∑[n]]-n, 2)-n)/2)*A008619(n-C(∑[char[∑[n+1]]], 2))` -/
def P14169347661159813877.Spec : Prop :=
  ∀ n, P14169347661159813877.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P1720847933439003060

`(A128180(n+1)-col(n))*A128180(n+1)`
-/

namespace A134447.P1720847933439003060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A128180 (n + 1) - (SequenceMachineLib.triCol n : ℤ)) * A128180 (n + 1)

end

end A134447.P1720847933439003060

namespace A134447

/-- `(A128180(n+1)-col(n))*A128180(n+1)` -/
def P1720847933439003060.Spec : Prop :=
  ∀ n, P1720847933439003060.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P15320589086750567618

`A008619(A051162(n))*A115514(n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134447

/-- `A008619(A051162(n))*A115514(n+1)` -/
def P15320589086750567618.Spec : Prop :=
  ∀ n, P15320589086750567618.a n = A134447 (n + 1)

theorem P15320589086750567618.correct : P15320589086750567618.Spec := by
  intro n
  simp only [A134447, Nat.add_sub_cancel]

end A134447

/-! ## A134447.P16990672129683538651

`A008619(A134478(n))*A115514(n+1)`
-/

namespace A134447.P16990672129683538651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A134478 n).toNat * A115514 (n + 1)

end

end A134447.P16990672129683538651

namespace A134447

/-- `A008619(A134478(n))*A115514(n+1)` -/
def P16990672129683538651.Spec : Prop :=
  ∀ n, P16990672129683538651.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P12992773119889715913

`A004526(A108872(n+1))*A115514(n+1)`
-/

namespace A134447.P12992773119889715913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A108872 (n + 1)).toNat * A115514 (n + 1)

end

end A134447.P12992773119889715913

namespace A134447

/-- `A004526(A108872(n+1))*A115514(n+1)` -/
def P12992773119889715913.Spec : Prop :=
  ∀ n, P12992773119889715913.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P8388493392283738386

`A002260(A115514(n+1)+n)*A115514(n+1)`
-/

namespace A134447.P8388493392283738386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A115514 (n + 1) + (n : ℤ)).toNat * A115514 (n + 1)

end

end A134447.P8388493392283738386

namespace A134447

/-- `A002260(A115514(n+1)+n)*A115514(n+1)` -/
def P8388493392283738386.Spec : Prop :=
  ∀ n, P8388493392283738386.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P3173856806886225278

`(A115514(n+1)+A002262(n))*A115514(n+1)`
-/

namespace A134447.P3173856806886225278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A115514 (n + 1) + A002262 n) * A115514 (n + 1)

end

end A134447.P3173856806886225278

namespace A134447

/-- `(A115514(n+1)+A002262(n))*A115514(n+1)` -/
def P3173856806886225278.Spec : Prop :=
  ∀ n, P3173856806886225278.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P7450424477793055777

`A128179(n+1)+A128590(n+1)-A211161(n+1)`
-/

namespace A134447.P7450424477793055777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128179 (n + 1) + (A128590 (n + 1) - A211161 (n + 1))

end

end A134447.P7450424477793055777

namespace A134447

/-- `A128179(n+1)+A128590(n+1)-A211161(n+1)` -/
def P7450424477793055777.Spec : Prop :=
  ∀ n, P7450424477793055777.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P11915275072373577286

`A008619(A025581(n))*A008619(A051162(n))`
-/

namespace A134447.P11915275072373577286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A025581 n).toNat * A008619 (A051162 n).toNat

end

end A134447.P11915275072373577286

namespace A134447

/-- `A008619(A025581(n))*A008619(A051162(n))` -/
def P11915275072373577286.Spec : Prop :=
  ∀ n, P11915275072373577286.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P12712265693439820028

`A065033(A004736(n+1))*A065033(A094727(n+1))`
-/

namespace A134447.P12712265693439820028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A004736 (n + 1)).toNat * A065033 (A094727 (n + 1)).toNat

end

end A134447.P12712265693439820028

namespace A134447

/-- `A065033(A004736(n+1))*A065033(A094727(n+1))` -/
def P12712265693439820028.Spec : Prop :=
  ∀ n, P12712265693439820028.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P2462944698204537039

`A243866(A093995(n+1)+A063656(n))`
-/

namespace A134447.P2462944698204537039
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243866 (A093995 (n + 1) + A063656 n).toNat

end

end A134447.P2462944698204537039

namespace A134447

/-- `A243866(A093995(n+1)+A063656(n))` -/
def P2462944698204537039.Spec : Prop :=
  ∀ n, P2462944698204537039.a n = A134447 (n + 1)

end A134447

/-! ## A134447.P16388120413239827108

`A269837(A246694(n)-1)`
-/

namespace A134447.P16388120413239827108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269837 (A246694 n - 1).toNat

end

end A134447.P16388120413239827108

namespace A134447

/-- `A269837(A246694(n)-1)` -/
def P16388120413239827108.Spec : Prop :=
  ∀ n, P16388120413239827108.a n = A134447 (n + 1)

end A134447

/-!
# A134448: a(n) = discriminant of Brioschi quintic polynomial x^5 - 10*n*x^3 + 45*n^2*x - n^2.

The programs for A134448, there is no canonical definition to state claims against.
-/

/-! ## A134448.P10566157092731679504

`5*A134450(n+1)²`
-/

namespace A134448.P10566157092731679504
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A134450 (n + 1) ^ 2

end

end A134448.P10566157092731679504

/-!
# A134449: Sum of even products minus sum of odd products of different pairs of numbers from 1 to n.

The programs for A134449, the canonical program `A134449.P1567331003036363513` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134449 has offset 1).

The definition of A134449 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134449.P14380995491673680773

`ogf((2x+3x^2+16x^3-2x^4+6x^5-x^6)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))`
-/

namespace A134449.P14380995491673680773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 3, 16, -2, 6, -1] [1, -1, -4, 4, 6, -6, -4, 4, 1, -1] n

end

end A134449.P14380995491673680773

namespace A134449

/-- `ogf((2x+3x^2+16x^3-2x^4+6x^5-x^6)/(1-x-4x^2+4x^3+6x^4-6x^5-4x^6+4x^7+x^8-x^9))` -/
def P14380995491673680773.Spec : Prop :=
  ∀ n, P14380995491673680773.a n = A134449 (n + 1)

end A134449

/-! ## A134449.P6746483813220206362

`∑[(n%2*n+1)*∑[n]]`
-/

namespace A134449.P6746483813220206362
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n % 2 * n + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P6746483813220206362

namespace A134449

/-- `∑[(n%2*n+1)*∑[n]]` -/
def P6746483813220206362.Spec : Prop :=
  ∀ n, (P6746483813220206362.a n : ℤ) = A134449 (n + 1)

end A134449

/-! ## A134449.P1567331003036363513

`∑[(lcm(2, n)-(n-1))*∑[n]]`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134449

/-- `∑[(lcm(2, n)-(n-1))*∑[n]]` -/
def P1567331003036363513.Spec : Prop :=
  ∀ n, P1567331003036363513.a n = A134449 (n + 1)

theorem P1567331003036363513.correct : P1567331003036363513.Spec := by
  intro n
  simp only [A134449, Nat.add_sub_cancel]

end A134449

/-! ## A134449.P8418178922195459236

`∑[(C(n, xor(1, n))+1)*∑[n]]`
-/

namespace A134449.P8418178922195459236
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (Nat.choose n (Nat.xor 1 n) + 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P8418178922195459236

namespace A134449

/-- `∑[(C(n, xor(1, n))+1)*∑[n]]` -/
def P8418178922195459236.Spec : Prop :=
  ∀ n, (P8418178922195459236.a n : ℤ) = A134449 (n + 1)

end A134449

/-! ## A134449.P2632448815940727057

`∑[∏{d}[n+1, C(n+1, C(2, #))]]`
-/

namespace A134449.P2632448815940727057
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f2 n), Nat.choose (n + 1) (Nat.choose 2 d)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P2632448815940727057

namespace A134449

/-- `∑[∏{d}[n+1, C(n+1, C(2, #))]]` -/
def P2632448815940727057.Spec : Prop :=
  ∀ n, (P2632448815940727057.a n : ℤ) = A134449 (n + 1)

end A134449

/-! ## A134449.P11479199588776706522

`∑[(n+1)*gcd(a(n-1)+n, ∑[n])]` with `a(0)=0`
-/

namespace A134449.P11479199588776706522
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f1 =>
  (n + 1) * Nat.gcd (f1 (n - 1) + n) (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P11479199588776706522

namespace A134449

/-- `∑[(n+1)*gcd(a(n-1)+n, ∑[n])]` -/
def P11479199588776706522.Spec : Prop :=
  ∀ n, (P11479199588776706522.a n : ℤ) = A134449 (n + 1)

end A134449

/-! ## A134449.P15399499967110164566

`∑[gcd(n+1, A007590(n))*∑[n]]`
-/

namespace A134449.P15399499967110164566
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A007590 n) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P15399499967110164566

namespace A134449

/-- `∑[gcd(n+1, A007590(n))*∑[n]]` -/
def P15399499967110164566.Spec : Prop :=
  ∀ n, (P15399499967110164566.a n : ℤ) = A134449 (n + 1)

end A134449

/-! ## A134449.P9940487230509661798

`∑[lcm((n+1)*A001057(n), ∑[n])]`
-/

namespace A134449.P9940487230509661798
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n + 1 : ℤ) * A001057 n) ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P9940487230509661798

namespace A134449

/-- `∑[lcm((n+1)*A001057(n), ∑[n])]` -/
def P9940487230509661798.Spec : Prop :=
  ∀ n, (P9940487230509661798.a n : ℤ) = A134449 (n + 1)

end A134449

/-! ## A134449.P13073013868500500858

`∑[n/2*A065679(n+1)]`
-/

namespace A134449.P13073013868500500858
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / 2 * (A065679 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P13073013868500500858

namespace A134449

/-- `∑[n/2*A065679(n+1)]` -/
def P13073013868500500858.Spec : Prop :=
  ∀ n, P13073013868500500858.a n = (A134449 (n + 1) : ℚ)

end A134449

/-! ## A134449.P1590276423842211084

`∑[∑[n]*A124625(n+2)]`
-/

namespace A134449.P1590276423842211084
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) * A124625 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P1590276423842211084

namespace A134449

/-- `∑[∑[n]*A124625(n+2)]` -/
def P1590276423842211084.Spec : Prop :=
  ∀ n, P1590276423842211084.a n = A134449 (n + 1)

end A134449

/-! ## A134449.P10784652535614416349

`∑[∑[n]*runs[char[n²]]]`
-/

namespace A134449.P10784652535614416349
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) * (SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134449.P10784652535614416349

namespace A134449

/-- `∑[∑[n]*runs[char[n²]]]` -/
def P10784652535614416349.Spec : Prop :=
  ∀ n, (P10784652535614416349.a n : ℤ) = A134449 (n + 1)

end A134449

/-!
# A134451: Ternary digital root of n.

The programs for A134451, the canonical program `A134451.P12605129592745265341` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134451 has offset 0).

The definition of A134451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134451.P12605129592745265341

`a(A053735(n))` with `a(0)=0, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134451

/-- `a(A053735(n))` -/
def P12605129592745265341.Spec : Prop :=
  ∀ n, (P12605129592745265341.a n : ℤ) = A134451 n

theorem P12605129592745265341.correct : P12605129592745265341.Spec := by
  intro n
  simp only [A134451]

end A134451

/-! ## A134451.P62655110841992221

`∑{d}[n, round(1/#)]`
-/

namespace A134451.P62655110841992221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), SequenceMachineLib.roundAway (1 / (d : ℚ))

end

end A134451.P62655110841992221

namespace A134451

/-- `∑{d}[n, round(1/#)]` -/
def P62655110841992221.Spec : Prop :=
  ∀ n, P62655110841992221.a n = A134451 n

end A134451

/-!
# A134452: Balanced ternary digital root of n.

The programs for A134452, the canonical program `A134452.P3090733538934837598` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134452 has offset 0).

The definition of A134452 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 366 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134452.P18348322146291733374

`A188510(A229115(n+1)-A065363(n))`
-/

namespace A134452.P18348322146291733374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188510 (A229115 (n + 1) - A065363 n).toNat

end

end A134452.P18348322146291733374

namespace A134452

/-- `A188510(A229115(n+1)-A065363(n))` -/
def P18348322146291733374.Spec : Prop :=
  ∀ n, P18348322146291733374.a n = A134452 n

end A134452

/-! ## A134452.P3090733538934837598

`A257170(A229115(n+1)-A065363(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A134452

/-- `A257170(A229115(n+1)-A065363(n))` -/
def P3090733538934837598.Spec : Prop :=
  ∀ n, P3090733538934837598.a n = A134452 n

theorem P3090733538934837598.correct : P3090733538934837598.Spec := by
  intro n
  simp only [A134452]

end A134452

/-! ## A134452.P4951305191433746155

`A065363(n)%A020639(A237520(n))`
-/

namespace A134452.P4951305191433746155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065363 n) (A020639 (A237520 n).toNat)

end

end A134452.P4951305191433746155

namespace A134452

/-- `A065363(n)%A020639(A237520(n))` -/
def P4951305191433746155.Spec : Prop :=
  ∀ n, P4951305191433746155.a n = A134452 n

end A134452

/-! ## A134452.P12721449993856058267

`(A065363(n)*A081350(A081350(n)))%2`
-/

namespace A134452.P12721449993856058267
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065363 n * A081350 (A081350 n).toNat) 2

end

end A134452.P12721449993856058267

namespace A134452

/-- `(A065363(n)*A081350(A081350(n)))%2` -/
def P12721449993856058267.Spec : Prop :=
  ∀ n, P12721449993856058267.a n = A134452 n

end A134452

/-!
# A134453: Numbers m such that the digital root in balanced ternary representation equals -1.

The programs for A134453, the canonical program `A134453.P14282000105266514445` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134453 has offset 1).

The definition of A134453 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134453.P14282000105266514445

`lt[A134452(n), 0]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A134453

/-- `lt[A134452(n), 0]` -/
def P14282000105266514445.Spec : Prop :=
  ∀ n, (P14282000105266514445.a n : ℤ) = A134453 (n + 1)

theorem P14282000105266514445.correct : P14282000105266514445.Spec := by
  intro n
  simp only [A134453, Nat.add_sub_cancel]

end A134453

/-! ## A134453.P4848697249098724436

`eq[A033999(n), A134452(n)]`
-/

namespace A134453.P4848697249098724436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033999 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P4848697249098724436

namespace A134453

/-- `eq[A033999(n), A134452(n)]` -/
def P4848697249098724436.Spec : Prop :=
  ∀ n, (P4848697249098724436.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P3764195202985671572

`eq[A081729(n), A134452(n)]`
-/

namespace A134453.P3764195202985671572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081729 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P3764195202985671572

namespace A134453

/-- `eq[A081729(n), A134452(n)]` -/
def P3764195202985671572.Spec : Prop :=
  ∀ n, (P3764195202985671572.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P2207293181323562148

`eq[A134452(n), A164117(n)]`
-/

namespace A134453.P2207293181323562148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164117 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P2207293181323562148

namespace A134453

/-- `eq[A134452(n), A164117(n)]` -/
def P2207293181323562148.Spec : Prop :=
  ∀ n, (P2207293181323562148.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P2795653999322118403

`eq[A134452(n), A260196(n)]`
-/

namespace A134453.P2795653999322118403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260196 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P2795653999322118403

namespace A134453

/-- `eq[A134452(n), A260196(n)]` -/
def P2795653999322118403.Spec : Prop :=
  ∀ n, (P2795653999322118403.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P6466439712799991127

`eq[A134452(n), A280193(n)]`
-/

namespace A134453.P6466439712799991127
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280193 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P6466439712799991127

namespace A134453

/-- `eq[A134452(n), A280193(n)]` -/
def P6466439712799991127.Spec : Prop :=
  ∀ n, (P6466439712799991127.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P17293532554780733791

`eq[A134452(n), A153881(n+1)]`
-/

namespace A134453.P17293532554780733791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P17293532554780733791

namespace A134453

/-- `eq[A134452(n), A153881(n+1)]` -/
def P17293532554780733791.Spec : Prop :=
  ∀ n, (P17293532554780733791.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P13876527492860243950

`eq[A134452(n), A168361(n+1)]`
-/

namespace A134453.P13876527492860243950
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168361 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134453.P13876527492860243950

namespace A134453

/-- `eq[A134452(n), A168361(n+1)]` -/
def P13876527492860243950.Spec : Prop :=
  ∀ n, (P13876527492860243950.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P8024285438509066156

`eq[2, A010127(n)-A134452(n)]`
-/

namespace A134453.P8024285438509066156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010127 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P8024285438509066156

namespace A134453

/-- `eq[2, A010127(n)-A134452(n)]` -/
def P8024285438509066156.Spec : Prop :=
  ∀ n, (P8024285438509066156.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P10931597841711982060

`eq[2, A010130(n)-A134452(n)]`
-/

namespace A134453.P10931597841711982060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010130 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P10931597841711982060

namespace A134453

/-- `eq[2, A010130(n)-A134452(n)]` -/
def P10931597841711982060.Spec : Prop :=
  ∀ n, (P10931597841711982060.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P12673324286713383666

`eq[2, A010132(n)-A134452(n)]`
-/

namespace A134453.P12673324286713383666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010132 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P12673324286713383666

namespace A134453

/-- `eq[2, A010132(n)-A134452(n)]` -/
def P12673324286713383666.Spec : Prop :=
  ∀ n, (P12673324286713383666.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P10143135966149307447

`eq[2, A010137(n)-A134452(n)]`
-/

namespace A134453.P10143135966149307447
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010137 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P10143135966149307447

namespace A134453

/-- `eq[2, A010137(n)-A134452(n)]` -/
def P10143135966149307447.Spec : Prop :=
  ∀ n, (P10143135966149307447.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P9899556705320500204

`eq[2, A010146(n)-A134452(n)]`
-/

namespace A134453.P9899556705320500204
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010146 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P9899556705320500204

namespace A134453

/-- `eq[2, A010146(n)-A134452(n)]` -/
def P9899556705320500204.Spec : Prop :=
  ∀ n, (P9899556705320500204.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P33674441912352230

`eq[2, A010153(n)-A134452(n)]`
-/

namespace A134453.P33674441912352230
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010153 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P33674441912352230

namespace A134453

/-- `eq[2, A010153(n)-A134452(n)]` -/
def P33674441912352230.Spec : Prop :=
  ∀ n, (P33674441912352230.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P9221025236091313452

`eq[2, A010156(n)-A134452(n)]`
-/

namespace A134453.P9221025236091313452
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010156 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P9221025236091313452

namespace A134453

/-- `eq[2, A010156(n)-A134452(n)]` -/
def P9221025236091313452.Spec : Prop :=
  ∀ n, (P9221025236091313452.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P8195067335330525519

`eq[2, A010157(n)-A134452(n)]`
-/

namespace A134453.P8195067335330525519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010157 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P8195067335330525519

namespace A134453

/-- `eq[2, A010157(n)-A134452(n)]` -/
def P8195067335330525519.Spec : Prop :=
  ∀ n, (P8195067335330525519.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P3157653593811842464

`eq[2, A010167(n)-A134452(n)]`
-/

namespace A134453.P3157653593811842464
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010167 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P3157653593811842464

namespace A134453

/-- `eq[2, A010167(n)-A134452(n)]` -/
def P3157653593811842464.Spec : Prop :=
  ∀ n, (P3157653593811842464.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P5734113370967696428

`eq[2, A010169(n)-A134452(n)]`
-/

namespace A134453.P5734113370967696428
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010169 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P5734113370967696428

namespace A134453

/-- `eq[2, A010169(n)-A134452(n)]` -/
def P5734113370967696428.Spec : Prop :=
  ∀ n, (P5734113370967696428.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P14558903559354949405

`eq[2, A010170(n)-A134452(n)]`
-/

namespace A134453.P14558903559354949405
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010170 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P14558903559354949405

namespace A134453

/-- `eq[2, A010170(n)-A134452(n)]` -/
def P14558903559354949405.Spec : Prop :=
  ∀ n, (P14558903559354949405.a n : ℤ) = A134453 (n + 1)

end A134453

/-! ## A134453.P11615660457541558059

`eq[2, A010184(n)-A134452(n)]`
-/

namespace A134453.P11615660457541558059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010184 n - A134452 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134453.P11615660457541558059

namespace A134453

/-- `eq[2, A010184(n)-A134452(n)]` -/
def P11615660457541558059.Spec : Prop :=
  ∀ n, (P11615660457541558059.a n : ℤ) = A134453 (n + 1)

end A134453

/-!
# A134454: Numbers m such that the digital root in balanced ternary representation equals +1.

The programs for A134454, the canonical program `A134454.P11482993315645850512` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134454 has offset 1).

The definition of A134454 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134454.P11482993315645850512

`lt[0, A134452(n)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A134454

/-- `lt[0, A134452(n)]` -/
def P11482993315645850512.Spec : Prop :=
  ∀ n, (P11482993315645850512.a n : ℤ) = A134454 (n + 1)

theorem P11482993315645850512.correct : P11482993315645850512.Spec := by
  intro n
  simp only [A134454, Nat.add_sub_cancel]

end A134454

/-! ## A134454.P14617625391342483640

`eq[1, A134452(3*n)]`
-/

namespace A134454.P14617625391342483640
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 (3 * n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A134454.P14617625391342483640

namespace A134454

/-- `eq[1, A134452(3*n)]` -/
def P14617625391342483640.Spec : Prop :=
  ∀ n, (P14617625391342483640.a n : ℤ) = A134454 (n + 1)

end A134454

/-! ## A134454.P6735543310634516486

`eq[1, A134452(1+n)]+1`
-/

namespace A134454.P6735543310634516486
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A134454.P6735543310634516486

namespace A134454

/-- `eq[1, A134452(1+n)]+1` -/
def P6735543310634516486.Spec : Prop :=
  ∀ n, (P6735543310634516486.a n : ℤ) = A134454 (n + 1)

end A134454

/-! ## A134454.P13906855244149684791

`filter[2*n+1, A134452(#)]`
-/

namespace A134454.P13906855244149684791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A134452 (f1 j) = 1) n)

end

end A134454.P13906855244149684791

namespace A134454

/-- `filter[2*n+1, A134452(#)]` -/
def P13906855244149684791.Spec : Prop :=
  ∀ n, (P13906855244149684791.a n : ℤ) = A134454 (n + 1)

end A134454

/-! ## A134454.P11139929914467990703

`eq[A134452(n), A329696(n)]`
-/

namespace A134454.P11139929914467990703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329696 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134454.P11139929914467990703

namespace A134454

/-- `eq[A134452(n), A329696(n)]` -/
def P11139929914467990703.Spec : Prop :=
  ∀ n, (P11139929914467990703.a n : ℤ) = A134454 (n + 1)

end A134454

/-! ## A134454.P9351637360538073184

`eq[A134452(n), A134761(n)]`
-/

namespace A134454.P9351637360538073184
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134761 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134454.P9351637360538073184

namespace A134454

/-- `eq[A134452(n), A134761(n)]` -/
def P9351637360538073184.Spec : Prop :=
  ∀ n, (P9351637360538073184.a n : ℤ) = A134454 (n + 1)

end A134454

/-! ## A134454.P5901045392529727538

`eq[A134452(n), A166752(n)]`
-/

namespace A134454.P5901045392529727538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166752 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134454.P5901045392529727538

namespace A134454

/-- `eq[A134452(n), A166752(n)]` -/
def P5901045392529727538.Spec : Prop :=
  ∀ n, (P5901045392529727538.a n : ℤ) = A134454 (n + 1)

end A134454

/-! ## A134454.P13172048595160722693

`eq[A134452(n), A157780(n)]`
-/

namespace A134454.P13172048595160722693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134452 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157780 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134454.P13172048595160722693

namespace A134454

/-- `eq[A134452(n), A157780(n)]` -/
def P13172048595160722693.Spec : Prop :=
  ∀ n, (P13172048595160722693.a n : ℤ) = A134454 (n + 1)

end A134454

/-!
# A134455: a(0) = a(1) = 1, a(2) = 2; a(n) = 2*a(n-2) + a(n-1)*a(n-3).

The programs for A134455, the canonical program `A134455.P1055170546352297441` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134455 has offset 0).

The definition of A134455 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-2)+a(n-1)*a(n-3)` (program `A134455.P1055170546352297441`, by `A134455.P1055170546352297441.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134455.P1055170546352297441

`2*a(n-2)+a(n-1)*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134455

/-- `2*a(n-2)+a(n-1)*a(n-3)` -/
def P1055170546352297441.Spec : Prop :=
  ∀ n, (P1055170546352297441.a n : ℤ) = A134455 n

theorem P1055170546352297441.correct : P1055170546352297441.Spec := by
  intro n
  simp only [A134455]

end A134455

/-! ## A134455.P8588643804599203201

`or(A004528(n), A030102(A053625(n)))`
-/

namespace A134455.P8588643804599203201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A004528 n) (A030102 (A053625 n).toNat)

end

end A134455.P8588643804599203201

namespace A134455

/-- `or(A004528(n), A030102(A053625(n)))` -/
def P8588643804599203201.Spec : Prop :=
  ∀ n, P8588643804599203201.a n = A134455 n

end A134455

/-! ## A134455.P13612077091258945068

`∑{d}[C((1-n)²+n, n), gcd(n, #)]`
-/

namespace A134455.P13612077091258945068
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((1 - (n : ℤ)) ^ 2 + (n : ℤ)).toNat n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d

end

end A134455.P13612077091258945068

namespace A134455

/-- `∑{d}[C((1-n)²+n, n), gcd(n, #)]` -/
def P13612077091258945068.Spec : Prop :=
  ∀ n, (P13612077091258945068.a n : ℤ) = A134455 n

end A134455

/-!
# A134458: First differences of A000043.

The programs for A134458, there is no canonical definition to state claims against.
-/

/-! ## A134458.P10054073122772797697

`Δ[A000043(1+n)]`
-/

namespace A134458.P10054073122772797697
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000043 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134458.P10054073122772797697

/-! ## A134458.P2361520029103758223

`Δ[A090748(1+n)]`
-/

namespace A134458.P2361520029103758223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090748 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134458.P2361520029103758223

/-! ## A134458.P1436258086824537482

`Δ[A153798(1+n)]`
-/

namespace A134458.P1436258086824537482
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153798 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134458.P1436258086824537482

/-! ## A134458.P10948922315988233998

`1+A157891(n+1)`
-/

namespace A134458.P10948922315988233998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A157891 (n + 1)

end

end A134458.P10948922315988233998

/-! ## A134458.P6489957262993860207

`Δ[sqrt(A395178(1+n))]`
-/

namespace A134458.P6489957262993860207
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A395178 (1 + n) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134458.P6489957262993860207

/-! ## A134458.P15054616227601536989

`Δ[A134712(n+1)]+1`
-/

namespace A134458.P15054616227601536989
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134712 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A134458.P15054616227601536989

/-! ## A134458.P12044708354602672681

`Δ[A134713(n+1)]+1`
-/

namespace A134458.P12044708354602672681
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134713 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A134458.P12044708354602672681

/-! ## A134458.P11561659945770906495

`Δ[A061645(n+1)]/2`
-/

namespace A134458.P11561659945770906495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061645 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A134458.P11561659945770906495

/-! ## A134458.P12659131107542827352

`Δ[A133033(n+1)]/2`
-/

namespace A134458.P12659131107542827352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133033 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 2

end

end A134458.P12659131107542827352

/-! ## A134458.P5664804164377585203

`A157894(n+1)+A135701(n+1)`
-/

namespace A134458.P5664804164377585203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157894 (n + 1) + A135701 (n + 1)

end

end A134458.P5664804164377585203

/-!
# A134459: Numbers n such that lcm(1,...,n-1) < lcm(1,...,n) < lcm(1,...,n+1).

The programs for A134459, there is no canonical definition to state claims against.
-/

/-! ## A134459.P7761901663547837200

`A006549(n+2)`
-/

namespace A134459.P7761901663547837200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006549 (n + 2)

end

end A134459.P7761901663547837200

/-! ## A134459.P3361642256054909045

`A164512(Δ[n²])`
-/

namespace A134459.P3361642256054909045
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164512 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A134459.P3361642256054909045

/-! ## A134459.P11707540803972351573

`A120430(n+2)-1`
-/

namespace A134459.P11707540803972351573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120430 (n + 2) - 1

end

end A134459.P11707540803972351573

/-! ## A134459.P12518541535558157355

`A164512(2*(n+1))-1`
-/

namespace A134459.P12518541535558157355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164512 (2 * (n + 1)) - 1

end

end A134459.P12518541535558157355

/-! ## A134459.P12947419774750007201

`record[A164512(abs(A009001(n)))]`
-/

namespace A134459.P12947419774750007201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164512 |A009001 n|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134459.P12947419774750007201

/-!
# A134460: First differences of A067186.

The programs for A134460, there is no canonical definition to state claims against.
-/

/-! ## A134460.P13956170360995761446

`Δ[A067186(1+n)]`
-/

namespace A134460.P13956170360995761446
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067186 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134460.P13956170360995761446

/-! ## A134460.P818175774536240061

`Δ[row(A055469(n+1))]`
-/

namespace A134460.P818175774536240061
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A055469 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A134460.P818175774536240061

/-! ## A134460.P15677148613720445938

`Δ[row(A129545(n+1))]`
-/

namespace A134460.P15677148613720445938
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A129545 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A134460.P15677148613720445938

/-! ## A134460.P11489867642961139896

`Δ[A110872(1+n)/2]`
-/

namespace A134460.P11489867642961139896
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A110872 (1 + n) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134460.P11489867642961139896

/-! ## A134460.P593969173314720310

`Δ[sqrt(A110873(1+n))/2]`
-/

namespace A134460.P593969173314720310
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A110873 (1 + n) : ℝ) / 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134460.P593969173314720310

/-! ## A134460.P10663222269362625948

`A001281(Δ[A110872(n+1)])`
-/

namespace A134460.P10663222269362625948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (f1 (n + 1) - f1 n).toNat

end

end A134460.P10663222269362625948

/-! ## A134460.P16226677122965261825

`A004525(Δ[A110872(n+1)])`
-/

namespace A134460.P16226677122965261825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (f1 (n + 1) - f1 n).toNat

end

end A134460.P16226677122965261825

/-! ## A134460.P12018047242912834706

`A004526(Δ[A110872(n+1)])`
-/

namespace A134460.P12018047242912834706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f1 (n + 1) - f1 n).toNat

end

end A134460.P12018047242912834706

/-! ## A134460.P1505901950220700619

`A026741(Δ[A110872(n+1)])`
-/

namespace A134460.P1505901950220700619
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (f1 (n + 1) - f1 n).toNat

end

end A134460.P1505901950220700619

/-! ## A134460.P15347165824604917

`A065033(Δ[A110872(n+1)])`
-/

namespace A134460.P15347165824604917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110872 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (f1 (n + 1) - f1 n).toNat

end

end A134460.P15347165824604917

/-! ## A134460.P17015460309470436509

`A067186(n+2)-A067186(n+1)`
-/

namespace A134460.P17015460309470436509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067186 (n + 2) - A067186 (n + 1)

end

end A134460.P17015460309470436509

/-! ## A134460.P14241354956791801557

`Δ[eq[1, A129634(n)]]`
-/

namespace A134460.P14241354956791801557
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129634 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A134460.P14241354956791801557

/-! ## A134460.P13583587650101900289

`Δ[A000463(A110872(n+1)+2)]`
-/

namespace A134460.P13583587650101900289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000463 (A110872 (n + 1) + 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134460.P13583587650101900289

/-!
# A134461: Expansion of (phi(x) * psi(-x))^4 in powers of x where phi(), psi() are Ramanujan theta functions.

The programs for A134461, there is no canonical definition to state claims against.
-/

/-! ## A134461.P16923017010009955460

`(-1)^n*A030211(n)`
-/

namespace A134461.P16923017010009955460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A030211 n

end

end A134461.P16923017010009955460

/-! ## A134461.P18369973057107577401

`A030211(n)*A033999(n)`
-/

namespace A134461.P18369973057107577401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030211 n * A033999 n

end

end A134461.P18369973057107577401

/-! ## A134461.P18054980222622048402

`A030211(n)/∑[A280560(n)]`
-/

namespace A134461.P18054980222622048402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280560 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030211 n : ℚ) / ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ)

end

end A134461.P18054980222622048402

/-! ## A134461.P6461408677797011014

`A030211(n)*A062157(n+1)`
-/

namespace A134461.P6461408677797011014
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030211 n * A062157 (n + 1)

end

end A134461.P6461408677797011014

/-! ## A134461.P13271800234224285908

`A030211(n)/A009001(2*n)`
-/

namespace A134461.P13271800234224285908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030211 n : ℚ) / (A009001 (2 * n) : ℚ)

end

end A134461.P13271800234224285908

/-! ## A134461.P4074051180879511616

`A030211(n)/A033999(n+2)`
-/

namespace A134461.P4074051180879511616
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030211 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A134461.P4074051180879511616

/-! ## A134461.P16713009303753962990

`A030211(n)*A097807(Δ[A004526(n)])`
-/

namespace A134461.P16713009303753962990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030211 n * A097807 (f1 (n + 1) - f1 n).toNat

end

end A134461.P16713009303753962990

/-! ## A134461.P5763735456385483691

`A030211(n)*A057077(xor(n, n+1))`
-/

namespace A134461.P5763735456385483691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030211 n * A057077 (Nat.xor n (n + 1))

end

end A134461.P5763735456385483691

/-! ## A134461.P2838595067979729363

`A030211(n)*A057077(2*n)`
-/

namespace A134461.P2838595067979729363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030211 n * A057077 (2 * n)

end

end A134461.P2838595067979729363

/-! ## A134461.P5717831320378494707

`A030211(n)*A087960(2*n)`
-/

namespace A134461.P5717831320378494707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030211 n * A087960 (2 * n)

end

end A134461.P5717831320378494707

/-! ## A134461.P3099585376425339607

`A030211(n)/A057077(A005843(n))`
-/

namespace A134461.P3099585376425339607
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030211 n : ℚ) / (A057077 (A005843 n).toNat : ℚ)

end

end A134461.P3099585376425339607

/-! ## A134461.P12732470042218025031

`A030211(n)/A009531(A016921(n))`
-/

namespace A134461.P12732470042218025031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030211 n : ℚ) / (A009531 (A016921 n).toNat : ℚ)

end

end A134461.P12732470042218025031

/-! ## A134461.P14240371234725414843

`∑{#}[n, A138515(#)*A138515(n-#)]`
-/

namespace A134461.P14240371234725414843
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A138515 k * A138515 (n - k)

end

end A134461.P14240371234725414843

/-!
# A134463: Values of k such that 5k^2 + 5k + 1 is a palindromic prime.

The programs for A134463, there is no canonical definition to state claims against.
-/

/-! ## A134463.P14519689778078907999

`round(sqrt(A134462(n+1)/5))`
-/

namespace A134463.P14519689778078907999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((A134462 (n + 1) : ℚ) / 5 : ℝ))

end

end A134463.P14519689778078907999

/-!
# A134464: (A127648 * A000012 + A000012 * A127773) - A000012.

The programs for A134464, the canonical program `A134464.P6205349550978109766` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134464 has offset 1).

The definition of A134464 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134464.P3647263922785996265

`C(col(n)+2, 2)+row(n)`
-/

namespace A134464.P3647263922785996265
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n + 2) 2 + SequenceMachineLib.triRow n

end

end A134464.P3647263922785996265

namespace A134464

/-- `C(col(n)+2, 2)+row(n)` -/
def P3647263922785996265.Spec : Prop :=
  ∀ n, (P3647263922785996265.a n : ℤ) = A134464 (n + 1)

end A134464

/-! ## A134464.P264631192759445705

`T(n,k-1)+col(comp[∑[n+1]])+1` with `a(0)=1`
-/

namespace A134464.P264631192759445705
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + (SequenceMachineLib.triCol (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) + 1)

end

end A134464.P264631192759445705

namespace A134464

/-- `T(n,k-1)+col(comp[∑[n+1]])+1` -/
def P264631192759445705.Spec : Prop :=
  ∀ n, (P264631192759445705.a n : ℤ) = A134464 (n + 1)

end A134464

/-! ## A134464.P13138080670023324384

`∑{#}[col(n), #]+col(n)+1+row(n)`
-/

namespace A134464.P13138080670023324384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), k + (SequenceMachineLib.triCol n + 1 + SequenceMachineLib.triRow n)

end

end A134464.P13138080670023324384

namespace A134464

/-- `∑{#}[col(n), #]+col(n)+1+row(n)` -/
def P13138080670023324384.Spec : Prop :=
  ∀ n, (P13138080670023324384.a n : ℤ) = A134464 (n + 1)

end A134464

/-! ## A134464.P1292316393452609668

`T(col(n), col(n)-1)+row(n)+1` with `a(0)=1`
-/

namespace A134464.P1292316393452609668
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - 1) + SequenceMachineLib.triRow n + 1

end

end A134464.P1292316393452609668

namespace A134464

/-- `T(col(n), col(n)-1)+row(n)+1` -/
def P1292316393452609668.Spec : Prop :=
  ∀ n, (P1292316393452609668.a n : ℤ) = A134464 (n + 1)

end A134464

/-! ## A134464.P4417921427212762585

`(col(n)+1)*(col(n)+2)/2+row(n)`
-/

namespace A134464.P4417921427212762585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triCol n + 1) * (SequenceMachineLib.triCol n + 2) : ℚ) / 2 + (SequenceMachineLib.triRow n : ℚ)

end

end A134464.P4417921427212762585

namespace A134464

/-- `(col(n)+1)*(col(n)+2)/2+row(n)` -/
def P4417921427212762585.Spec : Prop :=
  ∀ n, P4417921427212762585.a n = (A134464 (n + 1) : ℚ)

end A134464

/-! ## A134464.P5406888661553100254

`1+row(n)+(col(n)+1)²/2-(col(n)+1)/2+col(n)`
-/

namespace A134464.P5406888661553100254
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + SequenceMachineLib.triRow n : ℚ) + ((SequenceMachineLib.triCol n + 1) ^ 2 : ℚ) / 2 - (SequenceMachineLib.triCol n + 1 : ℚ) / 2 + (SequenceMachineLib.triCol n : ℚ)

end

end A134464.P5406888661553100254

namespace A134464

/-- `1+row(n)+(col(n)+1)²/2-(col(n)+1)/2+col(n)` -/
def P5406888661553100254.Spec : Prop :=
  ∀ n, P5406888661553100254.a n = (A134464 (n + 1) : ℚ)

end A134464

/-! ## A134464.P17030163857384633225

`A131818(n+1)+T(n,k-1)` with `a(0)=1`
-/

namespace A134464.P17030163857384633225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A131818 (n + 1) + SequenceMachineLib.triLeft a n

end

end A134464.P17030163857384633225

namespace A134464

/-- `A131818(n+1)+T(n,k-1)` -/
def P17030163857384633225.Spec : Prop :=
  ∀ n, P17030163857384633225.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P13472395311865262567

`row(n)+A000096(col(n))+1`
-/

namespace A134464.P13472395311865262567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triRow n : ℤ) + (A000096 (SequenceMachineLib.triCol n) + 1)

end

end A134464.P13472395311865262567

namespace A134464

/-- `row(n)+A000096(col(n))+1` -/
def P13472395311865262567.Spec : Prop :=
  ∀ n, P13472395311865262567.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P9139535378142358345

`A000217(col(n)+1)+row(n)`
-/

namespace A134464.P9139535378142358345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 (SequenceMachineLib.triCol n + 1) + (SequenceMachineLib.triRow n : ℤ)

end

end A134464.P9139535378142358345

namespace A134464

/-- `A000217(col(n)+1)+row(n)` -/
def P9139535378142358345.Spec : Prop :=
  ∀ n, P9139535378142358345.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P9981618193702387339

`A003056(n)+C(2+col(n), col(n))`
-/

namespace A134464.P9981618193702387339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + (Nat.choose (2 + SequenceMachineLib.triCol n) (SequenceMachineLib.triCol n) : ℤ)

end

end A134464.P9981618193702387339

namespace A134464

/-- `A003056(n)+C(2+col(n), col(n))` -/
def P9981618193702387339.Spec : Prop :=
  ∀ n, P9981618193702387339.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P6002458361911461270

`A034856(col(n)+1)+row(n)-col(n)`
-/

namespace A134464.P6002458361911461270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034856 (SequenceMachineLib.triCol n + 1) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A134464.P6002458361911461270

namespace A134464

/-- `A034856(col(n)+1)+row(n)-col(n)` -/
def P6002458361911461270.Spec : Prop :=
  ∀ n, P6002458361911461270.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P6491777670419678335

`A193973(n)-A077028(n)`
-/

namespace A134464.P6491777670419678335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193973 n - A077028 n

end

end A134464.P6491777670419678335

namespace A134464

/-- `A193973(n)-A077028(n)` -/
def P6491777670419678335.Spec : Prop :=
  ∀ n, P6491777670419678335.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P6205349550978109766

`A112367(n)+A094727(n+1)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134464

/-- `A112367(n)+A094727(n+1)` -/
def P6205349550978109766.Spec : Prop :=
  ∀ n, P6205349550978109766.a n = A134464 (n + 1)

theorem P6205349550978109766.correct : P6205349550978109766.Spec := by
  intro n
  simp only [A134464, Nat.add_sub_cancel]

end A134464

/-! ## A134464.P4643011581960736327

`A400671(n)+A158405(n+1)`
-/

namespace A134464.P4643011581960736327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400671 n + A158405 (n + 1)

end

end A134464.P4643011581960736327

namespace A134464

/-- `A400671(n)+A158405(n+1)` -/
def P4643011581960736327.Spec : Prop :=
  ∀ n, P4643011581960736327.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P16497502311303227747

`A365582(n+1)+A279891(n)`
-/

namespace A134464.P16497502311303227747
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365582 (n + 1) + A279891 n

end

end A134464.P16497502311303227747

namespace A134464

/-- `A365582(n+1)+A279891(n)` -/
def P16497502311303227747.Spec : Prop :=
  ∀ n, P16497502311303227747.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P16512192078766019093

`A007401(n+1)-A049780(n)`
-/

namespace A134464.P16512192078766019093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007401 (n + 1) - A049780 n

end

end A134464.P16512192078766019093

namespace A134464

/-- `A007401(n+1)-A049780(n)` -/
def P16512192078766019093.Spec : Prop :=
  ∀ n, P16512192078766019093.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P10517456788589367963

`A075362(n+1)-A087401(n)`
-/

namespace A134464.P10517456788589367963
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075362 (n + 1) - A087401 n

end

end A134464.P10517456788589367963

namespace A134464

/-- `A075362(n+1)-A087401(n)` -/
def P10517456788589367963.Spec : Prop :=
  ∀ n, P10517456788589367963.a n = A134464 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P10517456788589367963.correct : P10517456788589367963.Spec := by
  intro n
  simp only [A134464, Nat.add_sub_cancel, A134464.P10517456788589367963.a, A134464.P6205349550978109766.a, A075362, A075362.P14519753816398962141.a, A087401, A087401.P10568550885334757291.a, A094727, A094727.P1041695477673985807.a, A112367, A112367.P5378126856570841990.a, A000217, A000217.P10269402890581615239.a, A057944, A057944.P16851463738746886639.a, A079904, A079904.P681072687927778273.a, A003056, A003056.P5318256527314048597.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A134464

/-! ## A134464.P9417816095491615335

`A131422(n+1)-A057944(n)`
-/

namespace A134464.P9417816095491615335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131422 (n + 1) - A057944 n

end

end A134464.P9417816095491615335

namespace A134464

/-- `A131422(n+1)-A057944(n)` -/
def P9417816095491615335.Spec : Prop :=
  ∀ n, P9417816095491615335.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P12102127861293013162

`∑[A010054(n)]+n-A049780(n)`
-/

namespace A134464.P12102127861293013162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ((n : ℤ) - A049780 n)

end

end A134464.P12102127861293013162

namespace A134464

/-- `∑[A010054(n)]+n-A049780(n)` -/
def P12102127861293013162.Spec : Prop :=
  ∀ n, P12102127861293013162.a n = A134464 (n + 1)

end A134464

/-! ## A134464.P1354423959430590751

`A014132(n+1)-(A049780(n)+1)`
-/

namespace A134464.P1354423959430590751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014132 (n + 1) - (A049780 n + 1)

end

end A134464.P1354423959430590751

namespace A134464

/-- `A014132(n+1)-(A049780(n)+1)` -/
def P1354423959430590751.Spec : Prop :=
  ∀ n, P1354423959430590751.a n = A134464 (n + 1)

end A134464

/-!
# A134465: Row sums of triangle A134464.

The programs for A134465, the canonical program `A134465.P16491643903936341346` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134465 has offset 1).

The definition of A134465 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134465.P12064187697075369802

`ogf((1+2x-2x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A134465.P12064187697075369802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -2] [1, -4, 6, -4, 1] n

end

end A134465.P12064187697075369802

namespace A134465

/-- `ogf((1+2x-2x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P12064187697075369802.Spec : Prop :=
  ∀ n, P12064187697075369802.a n = A134465 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12064187697075369802.correct : P12064187697075369802.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134465, Nat.add_sub_cancel, A134465.P12064187697075369802.a, A134465.P16491643903936341346.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A134465

/-! ## A134465.P16491643903936341346

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=6, a(2)=16, a(3)=32`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134465

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P16491643903936341346.Spec : Prop :=
  ∀ n, P16491643903936341346.a n = A134465 (n + 1)

theorem P16491643903936341346.correct : P16491643903936341346.Spec := by
  intro n
  simp only [A134465, Nat.add_sub_cancel]

end A134465

/-! ## A134465.P7625465998839457246

`∑[∑[3+n]-2]`
-/

namespace A134465.P7625465998839457246
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134465.P7625465998839457246

namespace A134465

/-- `∑[∑[3+n]-2]` -/
def P7625465998839457246.Spec : Prop :=
  ∀ n, P7625465998839457246.a n = A134465 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P7625465998839457246.correct : P7625465998839457246.Spec := by
  sequence_tactic Tactics.keepers_merged [A134465] [A134465.P7625465998839457246.f2, A134465.P7625465998839457246.f1, A134465.P7625465998839457246.a, A134465.P16491643903936341346.a] []

end A134465

/-! ## A134465.P10542657485201169440

`∑[2*n]+C(n+3, 3)`
-/

namespace A134465.P10542657485201169440
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.choose (n + 3) 3

end

end A134465.P10542657485201169440

namespace A134465

/-- `∑[2*n]+C(n+3, 3)` -/
def P10542657485201169440.Spec : Prop :=
  ∀ n, (P10542657485201169440.a n : ℤ) = A134465 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P10542657485201169440.correct : P10542657485201169440.Spec := by
  sequence_tactic Tactics.offset_window_closers [A134465] [A134465.P10542657485201169440.f1, A134465.P10542657485201169440.a, A134465.P16491643903936341346.a] []

end A134465

/-! ## A134465.P4910524108646977992

`C(3+n, 3)+n²+n`
-/

namespace A134465.P4910524108646977992
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 + n) 3 + n ^ 2 + n

end

end A134465.P4910524108646977992

namespace A134465

/-- `C(3+n, 3)+n²+n` -/
def P4910524108646977992.Spec : Prop :=
  ∀ n, (P4910524108646977992.a n : ℤ) = A134465 (n + 1)

end A134465

/-! ## A134465.P14649191020842092898

`C(n+3, 3)+(n+1)*n`
-/

namespace A134465.P14649191020842092898
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 3) 3 + (n + 1) * n

end

end A134465.P14649191020842092898

namespace A134465

/-- `C(n+3, 3)+(n+1)*n` -/
def P14649191020842092898.Spec : Prop :=
  ∀ n, (P14649191020842092898.a n : ℤ) = A134465 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P14649191020842092898.correct : P14649191020842092898.Spec := by
  sequence_tactic Tactics.offset_window_closers [A134465] [A134465.P14649191020842092898.a, A134465.P16491643903936341346.a] []

end A134465

/-! ## A134465.P13146261326421679582

`∑[∑[n+1]]+lcm(n, n+1)`
-/

namespace A134465.P13146261326421679582
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.lcm n (n + 1)

end

end A134465.P13146261326421679582

namespace A134465

/-- `∑[∑[n+1]]+lcm(n, n+1)` -/
def P13146261326421679582.Spec : Prop :=
  ∀ n, (P13146261326421679582.a n : ℤ) = A134465 (n + 1)

end A134465

/-! ## A134465.P4151292417936800467

`∑[C(n+2, 2)+n]+∑[n]`
-/

namespace A134465.P4151292417936800467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (n + 2) 2 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A134465.P4151292417936800467

namespace A134465

/-- `∑[C(n+2, 2)+n]+∑[n]` -/
def P4151292417936800467.Spec : Prop :=
  ∀ n, (P4151292417936800467.a n : ℤ) = A134465 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4151292417936800467.correct : P4151292417936800467.Spec := by
  sequence_tactic Tactics.offset_window_closers [A134465] [A134465.P4151292417936800467.f1, A134465.P4151292417936800467.f2, A134465.P4151292417936800467.a, A134465.P16491643903936341346.a] []

end A134465

/-! ## A134465.P15970531297197372238

`∑[∑[n]]-∑[a(n-1)-3]` with `a(0)=-1`
-/

namespace A134465.P15970531297197372238
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f3 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f3 =>
  f3 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f3 j

end

end A134465.P15970531297197372238

namespace A134465

/-- `∑[∑[n]]-∑[a(n-1)-3]` -/
def P15970531297197372238.Spec : Prop :=
  ∀ n, P15970531297197372238.a n = A134465 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15970531297197372238.correct : P15970531297197372238.Spec := by
  sequence_tactic Tactics.keepers_merged [A134465] [A134465.P15970531297197372238.f2, A134465.P15970531297197372238.f1, A134465.P15970531297197372238.f3, A134465.P15970531297197372238.a, A134465.P16491643903936341346.a] []

end A134465

/-! ## A134465.P17604543838939998473

`∑[xor(1, 2*n+1)]+∑[∑[n+1]]`
-/

namespace A134465.P17604543838939998473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (2 * n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A134465.P17604543838939998473

namespace A134465

/-- `∑[xor(1, 2*n+1)]+∑[∑[n+1]]` -/
def P17604543838939998473.Spec : Prop :=
  ∀ n, (P17604543838939998473.a n : ℤ) = A134465 (n + 1)

end A134465

/-! ## A134465.P15645646036951100372

`(n+3)*a(n-1)/n-(n-3)` with `a(0)=1`
-/

namespace A134465.P15645646036951100372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 3 : ℚ) * (a (n - 1) / (n : ℚ)) - ((n : ℤ) - 3 : ℚ)

end

end A134465.P15645646036951100372

namespace A134465

/-- `(n+3)*a(n-1)/n-(n-3)` -/
def P15645646036951100372.Spec : Prop :=
  ∀ n, P15645646036951100372.a n = (A134465 (n + 1) : ℚ)

end A134465

/-! ## A134465.P16937356241716590356

`∑[∑[n+1]+2*n]+and(1, 2*n)`
-/

namespace A134465.P16937356241716590356
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + Nat.land 1 (2 * n)

end

end A134465.P16937356241716590356

namespace A134465

/-- `∑[∑[n+1]+2*n]+and(1, 2*n)` -/
def P16937356241716590356.Spec : Prop :=
  ∀ n, (P16937356241716590356.a n : ℤ) = A134465 (n + 1)

end A134465

/-! ## A134465.P7801193274813450220

`∑[∑[n+1]]+(n+1)*gcd(n, 2*n)`
-/

namespace A134465.P7801193274813450220
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) * Nat.gcd n (2 * n)

end

end A134465.P7801193274813450220

namespace A134465

/-- `∑[∑[n+1]]+(n+1)*gcd(n, 2*n)` -/
def P7801193274813450220.Spec : Prop :=
  ∀ n, (P7801193274813450220.a n : ℤ) = A134465 (n + 1)

end A134465

/-! ## A134465.P15665116969766447550

`(n+1)²+∑[∑[(n+1)%(2*n+1)]]`
-/

namespace A134465.P15665116969766447550
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) % (2 * n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134465.P15665116969766447550

namespace A134465

/-- `(n+1)²+∑[∑[(n+1)%(2*n+1)]]` -/
def P15665116969766447550.Spec : Prop :=
  ∀ n, (P15665116969766447550.a n : ℤ) = A134465 (n + 1)

end A134465

/-! ## A134465.P1322667147196217242

`A341209(n)+n²`
-/

namespace A134465.P1322667147196217242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341209 n + (n ^ 2 : ℤ)

end

end A134465.P1322667147196217242

namespace A134465

/-- `A341209(n)+n²` -/
def P1322667147196217242.Spec : Prop :=
  ∀ n, P1322667147196217242.a n = A134465 (n + 1)

end A134465

/-! ## A134465.P17860630013224667966

`A143058(n)-n²`
-/

namespace A134465.P17860630013224667966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143058 n - (n ^ 2 : ℤ)

end

end A134465.P17860630013224667966

namespace A134465

/-- `A143058(n)-n²` -/
def P17860630013224667966.Spec : Prop :=
  ∀ n, P17860630013224667966.a n = A134465 (n + 1)

end A134465

/-! ## A134465.P4108910832798884723

`A008778(n)+∑[n]`
-/

namespace A134465.P4108910832798884723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008778 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A134465.P4108910832798884723

namespace A134465

/-- `A008778(n)+∑[n]` -/
def P4108910832798884723.Spec : Prop :=
  ∀ n, P4108910832798884723.a n = A134465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4108910832798884723.correct : P4108910832798884723.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134465] [A134465.P4108910832798884723.f1, A134465.P4108910832798884723.a, A134465.P16491643903936341346.a] [A008778, A008778.P5727098079324999072.a, A000217, A000217.P10269402890581615239.a, A000292, A000292.P18322089543142633594.a]

end A134465

/-! ## A134465.P7751483312498650042

`A323221(n)-3*n`
-/

namespace A134465.P7751483312498650042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323221 n - (3 * n : ℤ)

end

end A134465.P7751483312498650042

namespace A134465

/-- `A323221(n)-3*n` -/
def P7751483312498650042.Spec : Prop :=
  ∀ n, P7751483312498650042.a n = A134465 (n + 1)

end A134465

/-! ## A134465.P10770204351823439623

`A006503(n)+∑[n+1]`
-/

namespace A134465.P10770204351823439623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006503 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A134465.P10770204351823439623

namespace A134465

/-- `A006503(n)+∑[n+1]` -/
def P10770204351823439623.Spec : Prop :=
  ∀ n, P10770204351823439623.a n = A134465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10770204351823439623.correct : P10770204351823439623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134465] [A134465.P10770204351823439623.f1, A134465.P10770204351823439623.a, A134465.P16491643903936341346.a] [A006503, A006503.P12448017910382800998.a]

end A134465

/-! ## A134465.P1124608786583565266

`n+1+∑[A055999(n)]`
-/

namespace A134465.P1124608786583565266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134465.P1124608786583565266

namespace A134465

/-- `n+1+∑[A055999(n)]` -/
def P1124608786583565266.Spec : Prop :=
  ∀ n, P1124608786583565266.a n = A134465 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1124608786583565266.correct : P1124608786583565266.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134465] [A134465.P1124608786583565266.f1, A134465.P1124608786583565266.a, A134465.P16491643903936341346.a] [A055999, A055999.P16398122736794671467.a]

end A134465

/-!
# A134466: See A134457.

The programs for A134466, there is no canonical definition to state claims against.
-/

/-! ## A134466.P3675057699029224896

`n^(char[n²]/2)*A354208(A353907(n+1))`
-/

namespace A134466.P3675057699029224896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n : ℝ) ^ (((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℚ) / 2 : ℝ) * (A354208 (A353907 (n + 1)).toNat : ℝ)

end

end A134466.P3675057699029224896

/-! ## A134466.P6773620125410882076

`A007477(n)*A305822(A007483(n))`
-/

namespace A134466.P6773620125410882076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007477 n * A305822 (A007483 n).toNat

end

end A134466.P6773620125410882076

/-! ## A134466.P13195116875235859569

`A007477(n)*A276084(A066535(n))`
-/

namespace A134466.P13195116875235859569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007477 n * A276084 (A066535 n).toNat

end

end A134466.P13195116875235859569

/-! ## A134466.P8769514115553917546

`A005361(A081920(n))*A274936(n)`
-/

namespace A134466.P8769514115553917546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A081920 n).toNat * A274936 n

end

end A134466.P8769514115553917546

/-! ## A134466.P14511437185015120191

`A001285(A107583(n))*A274936(n)`
-/

namespace A134466.P14511437185015120191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001285 (A107583 n).toNat * A274936 n

end

end A134466.P14511437185015120191

/-!
# A134467: a(n) = n(n+1) - A000120(n), where A000120(n) = number of 1's in binary expansion of n.

The programs for A134467, the canonical program `A134467.P13825419003851249081` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134467 has offset 0).

The definition of A134467 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(n+1)-A000120(n)` (program `A134467.P13825419003851249081`, by `A134467.P13825419003851249081.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134467.P13825419003851249081

`n*(n+1)-A000120(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A134467

/-- `n*(n+1)-A000120(n)` -/
def P13825419003851249081.Spec : Prop :=
  ∀ n, P13825419003851249081.a n = A134467 n

theorem P13825419003851249081.correct : P13825419003851249081.Spec := by
  intro n
  simp only [A134467]

end A134467

/-! ## A134467.P7744566478223215688

`n²+val(n!, 2)`
-/

namespace A134467.P7744566478223215688
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + SequenceMachineLib.valuation (Nat.factorial n) 2

end

end A134467.P7744566478223215688

namespace A134467

/-- `n²+val(n!, 2)` -/
def P7744566478223215688.Spec : Prop :=
  ∀ n, (P7744566478223215688.a n : ℤ) = A134467 n

end A134467

/-! ## A134467.P11695673656071426181

`∑[∑{e}[and(n, -n), #]]+n²`
-/

namespace A134467.P11695673656071426181
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A134467.P11695673656071426181

namespace A134467

/-- `∑[∑{e}[and(n, -n), #]]+n²` -/
def P11695673656071426181.Spec : Prop :=
  ∀ n, (P11695673656071426181.a n : ℤ) = A134467 n

end A134467

/-! ## A134467.P7361048058321363400

`∑[val(round(sqrt(n²+1)), 2)]+n²`
-/

namespace A134467.P7361048058321363400
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + n ^ 2

end

end A134467.P7361048058321363400

namespace A134467

/-- `∑[val(round(sqrt(n²+1)), 2)]+n²` -/
def P7361048058321363400.Spec : Prop :=
  ∀ n, (P7361048058321363400.a n : ℤ) = A134467 n

end A134467

/-! ## A134467.P5350545490957470633

`∑[∏{e}[xor(n, -n), #]-1]+n²`
-/

namespace A134467.P5350545490957470633
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p : ℕ) : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A134467.P5350545490957470633

namespace A134467

/-- `∑[∏{e}[xor(n, -n), #]-1]+n²` -/
def P5350545490957470633.Spec : Prop :=
  ∀ n, P5350545490957470633.a n = A134467 n

end A134467

/-! ## A134467.P5663975236443624109

`∑[n+∑{e}[or(n, -n), #]+n]-n`
-/

namespace A134467.P5663975236443624109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(n : ℤ))

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + (∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (n : ℤ)

end

end A134467.P5663975236443624109

namespace A134467

/-- `∑[n+∑{e}[or(n, -n), #]+n]-n` -/
def P5663975236443624109.Spec : Prop :=
  ∀ n, P5663975236443624109.a n = A134467 n

end A134467

/-! ## A134467.P13365486083010269715

`n²+∑[val(abs(1-n)+1, 2)]-1`
-/

namespace A134467.P13365486083010269715
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (|1 - (n : ℤ)| + 1).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A134467.P13365486083010269715

namespace A134467

/-- `n²+∑[val(abs(1-n)+1, 2)]-1` -/
def P13365486083010269715.Spec : Prop :=
  ∀ n, P13365486083010269715.a n = A134467 n

end A134467

/-! ## A134467.P15400591998279825126

`comp[2*(n+1)]+a(n-1)+val(n, 2)` with `a(0)=0`
-/

namespace A134467.P15400591998279825126
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + (a (n - 1) + SequenceMachineLib.valuation n 2)

end

end A134467.P15400591998279825126

namespace A134467

/-- `comp[2*(n+1)]+a(n-1)+val(n, 2)` -/
def P15400591998279825126.Spec : Prop :=
  ∀ n, (P15400591998279825126.a n : ℤ) = A134467 n

end A134467

/-! ## A134467.P9192119024771405035

`A011371(n)+n²`
-/

namespace A134467.P9192119024771405035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011371 n + (n ^ 2 : ℤ)

end

end A134467.P9192119024771405035

namespace A134467

/-- `A011371(n)+n²` -/
def P9192119024771405035.Spec : Prop :=
  ∀ n, P9192119024771405035.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P9192119024771405035.correct : P9192119024771405035.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P9192119024771405035.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A011371, A011371.P12398255777927387864.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P11467903532744792952

`∑[2*n-A088705(n)]`
-/

namespace A134467.P11467903532744792952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) - A088705 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134467.P11467903532744792952

namespace A134467

/-- `∑[2*n-A088705(n)]` -/
def P11467903532744792952.Spec : Prop :=
  ∀ n, P11467903532744792952.a n = A134467 n

end A134467

/-! ## A134467.P5042205860873585172

`n²+n-A000120(n)`
-/

namespace A134467.P5042205860873585172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) + ((n : ℤ) - A000120 n)

end

end A134467.P5042205860873585172

namespace A134467

/-- `n²+n-A000120(n)` -/
def P5042205860873585172.Spec : Prop :=
  ∀ n, P5042205860873585172.a n = A134467 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5042205860873585172.correct : P5042205860873585172.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P5042205860873585172.a, A134467.P13825419003851249081.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134467

/-! ## A134467.P14677614739899206565

`n²-n+A005187(n)`
-/

namespace A134467.P14677614739899206565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) - (n : ℤ) + A005187 n

end

end A134467.P14677614739899206565

namespace A134467

/-- `n²-n+A005187(n)` -/
def P14677614739899206565.Spec : Prop :=
  ∀ n, P14677614739899206565.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P14677614739899206565.correct : P14677614739899206565.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P14677614739899206565.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P9011692163091428799

`A004134(n)+n*(n-2)`
-/

namespace A134467.P9011692163091428799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004134 n + (n : ℤ) * ((n : ℤ) - 2)

end

end A134467.P9011692163091428799

namespace A134467

/-- `A004134(n)+n*(n-2)` -/
def P9011692163091428799.Spec : Prop :=
  ∀ n, P9011692163091428799.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P9011692163091428799.correct : P9011692163091428799.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P9011692163091428799.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A004134, A004134.P15858984416175637375.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P16694823311038121312

`n*(n+2)-A092391(n)`
-/

namespace A134467.P16694823311038121312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (n + 2) : ℤ) - A092391 n

end

end A134467.P16694823311038121312

namespace A134467

/-- `n*(n+2)-A092391(n)` -/
def P16694823311038121312.Spec : Prop :=
  ∀ n, P16694823311038121312.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P16694823311038121312.correct : P16694823311038121312.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P16694823311038121312.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A092391, A092391.P1831081500129819331.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P11138652503881305065

`(n+1)²-A230300(n+1)`
-/

namespace A134467.P11138652503881305065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) - A230300 (n + 1)

end

end A134467.P11138652503881305065

namespace A134467

/-- `(n+1)²-A230300(n+1)` -/
def P11138652503881305065.Spec : Prop :=
  ∀ n, P11138652503881305065.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P11138652503881305065.correct : P11138652503881305065.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P11138652503881305065.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A230300, A230300.P756127149429480426.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P8572523805123646893

`A067998(n)+A004134(n)`
-/

namespace A134467.P8572523805123646893
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067998 n + A004134 n

end

end A134467.P8572523805123646893

namespace A134467

/-- `A067998(n)+A004134(n)` -/
def P8572523805123646893.Spec : Prop :=
  ∀ n, P8572523805123646893.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P8572523805123646893.correct : P8572523805123646893.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P8572523805123646893.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A004134, A004134.P15858984416175637375.a, A067998, A067998.P12062298001294777272.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P6562886400066232162

`A165900(n)+A101925(n)`
-/

namespace A134467.P6562886400066232162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165900 n + A101925 n

end

end A134467.P6562886400066232162

namespace A134467

/-- `A165900(n)+A101925(n)` -/
def P6562886400066232162.Spec : Prop :=
  ∀ n, P6562886400066232162.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P6562886400066232162.correct : P6562886400066232162.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P6562886400066232162.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A101925, A101925.P9724492527127448858.a, A165900, A165900.P16246243669433487557.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P16000205613414203224

`A000326(n)-A127944(n)`
-/

namespace A134467.P16000205613414203224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 n - A127944 n

end

end A134467.P16000205613414203224

namespace A134467

/-- `A000326(n)-A127944(n)` -/
def P16000205613414203224.Spec : Prop :=
  ∀ n, P16000205613414203224.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P16000205613414203224.correct : P16000205613414203224.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P16000205613414203224.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A000326, A000326.P15785277619453972366.a, A127944, A127944.P14372493809634427534.a, A000217, A000217.P10269402890581615239.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134467

/-! ## A134467.P3096590924090564237

`A005187(A004526(n))+n²`
-/

namespace A134467.P3096590924090564237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005187 (A004526 n).toNat + (n ^ 2 : ℤ)

end

end A134467.P3096590924090564237

namespace A134467

/-- `A005187(A004526(n))+n²` -/
def P3096590924090564237.Spec : Prop :=
  ∀ n, P3096590924090564237.a n = A134467 n

end A134467

/-! ## A134467.P17128311532460249960

`A005563(n)-(A000120(n)+n)`
-/

namespace A134467.P17128311532460249960
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005563 n - (A000120 n + (n : ℤ))

end

end A134467.P17128311532460249960

namespace A134467

/-- `A005563(n)-(A000120(n)+n)` -/
def P17128311532460249960.Spec : Prop :=
  ∀ n, P17128311532460249960.a n = A134467 n

/-- Found by the tactic `unfold_references`. -/
theorem P17128311532460249960.correct : P17128311532460249960.Spec := by
  intro n
  simp only [A134467, Nat.add_sub_cancel, A134467.P17128311532460249960.a, A134467.P13825419003851249081.a, A000120, A000120.P2816527436160941581.a, A005563, A005563.P13300161655551567421.a, A005187, A005187.P3874015513960485494.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134467

/-!
# A134468: Numbers n such that 2^n and 3^n have the same leading digit.

The programs for A134468, there is no canonical definition to state claims against.
-/

/-! ## A134468.P16887357166717686430

`eq[A008952(n), A060956(n)]`
-/

namespace A134468.P16887357166717686430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008952 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060956 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134468.P16887357166717686430

/-! ## A134468.P483340089672289894

`eq[A000030(A247243(n+1)), A060956(n)]`
-/

namespace A134468.P483340089672289894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000030 (A247243 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060956 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A134468.P483340089672289894

/-!
# A134472: Denominators of the convergents of the continued fraction expansion of -zeta(1/2)/sqrt(2*Pi).

The programs for A134472, there is no canonical definition to state claims against.
-/

/-! ## A134472.P10305599617057214241

`A041033(A004891(n+1))`
-/

namespace A134472.P10305599617057214241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041033 (A004891 (n + 1)).toNat

end

end A134472.P10305599617057214241

/-!
# A134478: Triangle read by rows, T(0,0) = 1; n-th row = (n+1) terms of n, n+1, n+2, ...

The programs for A134478, the canonical program `A134478.P2824292591533028429` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134478 has offset 0).

The definition of A134478 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134478.P2824292591533028429

`1+gcd(T(n-1,k), T(n,k-1))` with `a(0)=1, a(1)=1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134478

/-- `1+gcd(T(n-1,k), T(n,k-1))` -/
def P2824292591533028429.Spec : Prop :=
  ∀ n, (P2824292591533028429.a n : ℤ) = A134478 n

theorem P2824292591533028429.correct : P2824292591533028429.Spec := by
  intro n
  simp only [A134478]

end A134478

/-! ## A134478.P17480400424363465985

`or(T(n-1,k), T(n,k-1))+1` with `a(0)=1, a(1)=1`
-/

namespace A134478.P17480400424363465985
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.lor (SequenceMachineLib.triUp a n) (SequenceMachineLib.triLeft a n) + 1

end

end A134478.P17480400424363465985

namespace A134478

/-- `or(T(n-1,k), T(n,k-1))+1` -/
def P17480400424363465985.Spec : Prop :=
  ∀ n, (P17480400424363465985.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P1817406098719495893

`gcd(col(n)+row(n), T(n-1,k+1))` with `a(0)=1`
-/

namespace A134478.P1817406098719495893
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.gcd (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n) (SequenceMachineLib.triUpRight a n)

end

end A134478.P1817406098719495893

namespace A134478

/-- `gcd(col(n)+row(n), T(n-1,k+1))` -/
def P1817406098719495893.Spec : Prop :=
  ∀ n, (P1817406098719495893.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P6778672073750856032

`or(col(n)+row(n), T(n-1,k+1))` with `a(0)=1`
-/

namespace A134478.P6778672073750856032
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n) (SequenceMachineLib.triUpRight a n)

end

end A134478.P6778672073750856032

namespace A134478

/-- `or(col(n)+row(n), T(n-1,k+1))` -/
def P6778672073750856032.Spec : Prop :=
  ∀ n, (P6778672073750856032.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P9021697571504821157

`row(gcd(n, C(2, n)))+col(n)`
-/

namespace A134478.P9021697571504821157
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.gcd n (Nat.choose 2 n)) + SequenceMachineLib.triCol n

end

end A134478.P9021697571504821157

namespace A134478

/-- `row(gcd(n, C(2, n)))+col(n)` -/
def P9021697571504821157.Spec : Prop :=
  ∀ n, (P9021697571504821157.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P2431771983049294373

`row(char[∑[n]]+n)+col(n)`
-/

namespace A134478.P2431771983049294373
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow ((if ∃ j, f1 j = n then 1 else 0) + n) + SequenceMachineLib.triCol n

end

end A134478.P2431771983049294373

namespace A134478

/-- `row(char[∑[n]]+n)+col(n)` -/
def P2431771983049294373.Spec : Prop :=
  ∀ n, (P2431771983049294373.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P11488884528480428330

`row(n)+col(n)+C(2, row(n)+2)`
-/

namespace A134478.P11488884528480428330
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + Nat.choose 2 (SequenceMachineLib.triRow n + 2)

end

end A134478.P11488884528480428330

namespace A134478

/-- `row(n)+col(n)+C(2, row(n)+2)` -/
def P11488884528480428330.Spec : Prop :=
  ∀ n, (P11488884528480428330.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P2669605836228535508

`T(row(n)-1, 1)+col(n)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A134478.P2669605836228535508
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) 1 + SequenceMachineLib.triCol n

end

end A134478.P2669605836228535508

namespace A134478

/-- `T(row(n)-1, 1)+col(n)` -/
def P2669605836228535508.Spec : Prop :=
  ∀ n, (P2669605836228535508.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P9474890108128244290

`row(n)+(T(n,k-1)-T(n-1,k-1))*col(n)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A134478.P9474890108128244290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) + (SequenceMachineLib.triLeft a n - SequenceMachineLib.triUpLeft a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A134478.P9474890108128244290

namespace A134478

/-- `row(n)+(T(n,k-1)-T(n-1,k-1))*col(n)` -/
def P9474890108128244290.Spec : Prop :=
  ∀ n, P9474890108128244290.a n = A134478 n

end A134478

/-! ## A134478.P11771692052748067967

`row(n)-(T(n-1,k-1)-T(n,k-1))*col(n)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A134478.P11771692052748067967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n) * (SequenceMachineLib.triCol n : ℤ)

end

end A134478.P11771692052748067967

namespace A134478

/-- `row(n)-(T(n-1,k-1)-T(n,k-1))*col(n)` -/
def P11771692052748067967.Spec : Prop :=
  ∀ n, P11771692052748067967.a n = A134478 n

end A134478

/-! ## A134478.P6874136560180333870

`(T(n,k-1)+1)*(row(n)+col(n)-T(n,k-1))` with `a(0)=1`
-/

namespace A134478.P6874136560180333870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triLeft a n + 1) * ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triLeft a n)

end

end A134478.P6874136560180333870

namespace A134478

/-- `(T(n,k-1)+1)*(row(n)+col(n)-T(n,k-1))` -/
def P6874136560180333870.Spec : Prop :=
  ∀ n, P6874136560180333870.a n = A134478 n

end A134478

/-! ## A134478.P3709494350341680911

`T(n-1,k+1)+(T(n-1,k-1)+2)*T(1, T(n-1,k+1))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A134478.P3709494350341680911
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triUpRight a n + (SequenceMachineLib.triUpLeft a n + 2) * SequenceMachineLib.triAt a 1 ((SequenceMachineLib.triUpRight a n : ℕ) : ℤ)

end

end A134478.P3709494350341680911

namespace A134478

/-- `T(n-1,k+1)+(T(n-1,k-1)+2)*T(1, T(n-1,k+1))` -/
def P3709494350341680911.Spec : Prop :=
  ∀ n, (P3709494350341680911.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P9696287650328294981

`T(1, T(n-1,k+1)+2)+row(n)+col(n)` with `a(0)=1`
-/

namespace A134478.P9696287650328294981
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUpRight a n + 2 : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134478.P9696287650328294981

namespace A134478

/-- `T(1, T(n-1,k+1)+2)+row(n)+col(n)` -/
def P9696287650328294981.Spec : Prop :=
  ∀ n, (P9696287650328294981.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P12991134071686784299

`T(1, T(n-1,k)+2)+row(n)+col(n)` with `a(0)=1`
-/

namespace A134478.P12991134071686784299
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUp a n + 2 : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134478.P12991134071686784299

namespace A134478

/-- `T(1, T(n-1,k)+2)+row(n)+col(n)` -/
def P12991134071686784299.Spec : Prop :=
  ∀ n, (P12991134071686784299.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P3015546471084732850

`T(1, T(n-1,k-1)+2)+row(n)+col(n)` with `a(0)=1`
-/

namespace A134478.P3015546471084732850
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUpLeft a n + 2 : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134478.P3015546471084732850

namespace A134478

/-- `T(1, T(n-1,k-1)+2)+row(n)+col(n)` -/
def P3015546471084732850.Spec : Prop :=
  ∀ n, (P3015546471084732850.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P16779700341391776492

`(T(n-1,k)+1)*(row(n)+col(n)-T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A134478.P16779700341391776492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUp a n + 1) * ((SequenceMachineLib.triRow n + SequenceMachineLib.triCol n : ℤ) - SequenceMachineLib.triUp a n)

end

end A134478.P16779700341391776492

namespace A134478

/-- `(T(n-1,k)+1)*(row(n)+col(n)-T(n-1,k))` -/
def P16779700341391776492.Spec : Prop :=
  ∀ n, P16779700341391776492.a n = A134478 n

end A134478

/-! ## A134478.P17860184770900228962

`T(1, row(n))+row(n)+col(n)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A134478.P17860184770900228962
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  SequenceMachineLib.triAt a 1 (SequenceMachineLib.triRow n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134478.P17860184770900228962

namespace A134478

/-- `T(1, row(n))+row(n)+col(n)` -/
def P17860184770900228962.Spec : Prop :=
  ∀ n, (P17860184770900228962.a n : ℤ) = A134478 n

end A134478

/-! ## A134478.P2609893451513973854

`row(n)-(T(1, T(n-1,k+1)-1)-1)*col(n)` with `a(0)=1`
-/

namespace A134478.P2609893451513973854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUpRight a n - 1) - 1) * (SequenceMachineLib.triCol n : ℤ)

end

end A134478.P2609893451513973854

namespace A134478

/-- `row(n)-(T(1, T(n-1,k+1)-1)-1)*col(n)` -/
def P2609893451513973854.Spec : Prop :=
  ∀ n, P2609893451513973854.a n = A134478 n

end A134478

/-! ## A134478.P17121610960853069911

`col(n)-(T(1-T(n-1,k), 2)-1)*row(n)` with `a(0)=1`
-/

namespace A134478.P17121610960853069911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triAt a (1 - SequenceMachineLib.triUp a n) 2 - 1) * (SequenceMachineLib.triRow n : ℤ)

end

end A134478.P17121610960853069911

namespace A134478

/-- `col(n)-(T(1-T(n-1,k), 2)-1)*row(n)` -/
def P17121610960853069911.Spec : Prop :=
  ∀ n, P17121610960853069911.a n = A134478 n

end A134478

/-! ## A134478.P10716907652747066455

`col(n)-(T(1-T(n-1,k-1), 2)-1)*row(n)` with `a(0)=1`
-/

namespace A134478.P10716907652747066455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triAt a (1 - SequenceMachineLib.triUpLeft a n) 2 - 1) * (SequenceMachineLib.triRow n : ℤ)

end

end A134478.P10716907652747066455

namespace A134478

/-- `col(n)-(T(1-T(n-1,k-1), 2)-1)*row(n)` -/
def P10716907652747066455.Spec : Prop :=
  ∀ n, P10716907652747066455.a n = A134478 n

end A134478

/-!
# A134479: Row sums of triangle A134478.

The programs for A134479, the canonical program `A134479.P17715061336719501876` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134479 has offset 0).

The definition of A134479 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134479.P16882415237903665133

`ogf((1+3x^2-x^3)/(1-3x+3x^2-x^3))`
-/

namespace A134479.P16882415237903665133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3, -1] [1, -3, 3, -1] n

end

end A134479.P16882415237903665133

namespace A134479

/-- `ogf((1+3x^2-x^3)/(1-3x+3x^2-x^3))` -/
def P16882415237903665133.Spec : Prop :=
  ∀ n, P16882415237903665133.a n = A134479 n

/-- Found by the tactic `generating_function`. -/
theorem P16882415237903665133.correct : P16882415237903665133.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A134479, Nat.add_sub_cancel, A134479.P16882415237903665133.a, A134479.P17715061336719501876.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A134479

/-! ## A134479.P17715061336719501876

`3*a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=18`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134479

/-- `3*a(n-1)-3*a(n-2)+a(n-3)` -/
def P17715061336719501876.Spec : Prop :=
  ∀ n, P17715061336719501876.a n = A134479 n

theorem P17715061336719501876.correct : P17715061336719501876.Spec := by
  intro n
  simp only [A134479]

end A134479

/-! ## A134479.P15366333516435722761

`floor(3/acot(∑[n]))`
-/

namespace A134479.P15366333516435722761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊3 / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌋

end

end A134479.P15366333516435722761

namespace A134479

/-- `floor(3/acot(∑[n]))` -/
def P15366333516435722761.Spec : Prop :=
  ∀ n, P15366333516435722761.a n = A134479 n

end A134479

/-! ## A134479.P12409858022479627780

`or(C(2, n), ∑[3*n])`
-/

namespace A134479.P12409858022479627780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (Nat.choose 2 n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134479.P12409858022479627780

namespace A134479

/-- `or(C(2, n), ∑[3*n])` -/
def P12409858022479627780.Spec : Prop :=
  ∀ n, (P12409858022479627780.a n : ℤ) = A134479 n

end A134479

/-! ## A134479.P16316908812632045357

`ceil(3/acot(∑[n]))-1`
-/

namespace A134479.P16316908812632045357
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ)⌉ - 1

end

end A134479.P16316908812632045357

namespace A134479

/-- `ceil(3/acot(∑[n]))-1` -/
def P16316908812632045357.Spec : Prop :=
  ∀ n, P16316908812632045357.a n = A134479 n

end A134479

/-! ## A134479.P9426141888063040752

`round(1/acot(∑[3*n]))`
-/

namespace A134479.P9426141888063040752
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (1 / SequenceMachineLib.acot ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A134479.P9426141888063040752

namespace A134479

/-- `round(1/acot(∑[3*n]))` -/
def P9426141888063040752.Spec : Prop :=
  ∀ n, P9426141888063040752.a n = A134479 n

end A134479

/-! ## A134479.P7243994079123188482

`∑[3*n]+floor(acot(n))`
-/

namespace A134479.P7243994079123188482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A134479.P7243994079123188482

namespace A134479

/-- `∑[3*n]+floor(acot(n))` -/
def P7243994079123188482.Spec : Prop :=
  ∀ n, P7243994079123188482.a n = A134479 n

end A134479

/-! ## A134479.P13472189079248789194

`∑[a(n-1)+3]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A134479.P13472189079248789194
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134479.P13472189079248789194

namespace A134479

/-- `∑[a(n-1)+3]` -/
def P13472189079248789194.Spec : Prop :=
  ∀ n, (P13472189079248789194.a n : ℤ) = A134479 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13472189079248789194.correct : P13472189079248789194.Spec := by
  sequence_tactic Tactics.keepers_merged [A134479] [A134479.P13472189079248789194.f1, A134479.P13472189079248789194.a, A134479.P17715061336719501876.a] []

end A134479

/-! ## A134479.P5839732183426322181

`a(n-1)+3*n` with `a(0)=1, a(1)=3`
-/

namespace A134479.P5839732183426322181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + 3 * n

end

end A134479.P5839732183426322181

namespace A134479

/-- `a(n-1)+3*n` -/
def P5839732183426322181.Spec : Prop :=
  ∀ n, (P5839732183426322181.a n : ℤ) = A134479 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5839732183426322181.correct : P5839732183426322181.Spec := by
  sequence_tactic Tactics.keepers_merged [A134479] [A134479.P5839732183426322181.a, A134479.P17715061336719501876.a] []

end A134479

/-! ## A134479.P15167545058720828780

`C(2, n+2)+∑[3*n]`
-/

namespace A134479.P15167545058720828780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134479.P15167545058720828780

namespace A134479

/-- `C(2, n+2)+∑[3*n]` -/
def P15167545058720828780.Spec : Prop :=
  ∀ n, (P15167545058720828780.a n : ℤ) = A134479 n

end A134479

/-! ## A134479.P8702332621179199563

`∑[1-char[1]+n]+n²`
-/

namespace A134479.P8702332621179199563
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A134479.P8702332621179199563

namespace A134479

/-- `∑[1-char[1]+n]+n²` -/
def P8702332621179199563.Spec : Prop :=
  ∀ n, P8702332621179199563.a n = A134479 n

end A134479

/-! ## A134479.P13753090439751341473

`round(acot(n+1)+∑[3*n])`
-/

namespace A134479.P13753090439751341473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (SequenceMachineLib.acot (n + 1 : ℝ) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ))

end

end A134479.P13753090439751341473

namespace A134479

/-- `round(acot(n+1)+∑[3*n])` -/
def P13753090439751341473.Spec : Prop :=
  ∀ n, P13753090439751341473.a n = A134479 n

end A134479

/-! ## A134479.P4676520548245937435

`∑[3*n]^floor(atan(n+1))`
-/

namespace A134479.P4676520548245937435
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) ^ (⌊Real.arctan (n + 1 : ℝ)⌋ : ℤ)

end

end A134479.P4676520548245937435

namespace A134479

/-- `∑[3*n]^floor(atan(n+1))` -/
def P4676520548245937435.Spec : Prop :=
  ∀ n, P4676520548245937435.a n = (A134479 n : ℚ)

end A134479

/-! ## A134479.P5825742746059846352

`a(((-1)^n)²)*∑[n]` with `a(0)=1, a(1)=3`
-/

namespace A134479.P5825742746059846352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (((-1) ^ n) ^ 2).toNat * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134479.P5825742746059846352

namespace A134479

/-- `a(((-1)^n)²)*∑[n]` -/
def P5825742746059846352.Spec : Prop :=
  ∀ n, (P5825742746059846352.a n : ℤ) = A134479 n

end A134479

/-! ## A134479.P9888514641053411666

`∑[ogf((1+3x^2-x^3)/(1-2x+x^2))]`
-/

namespace A134479.P9888514641053411666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 3, -1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134479.P9888514641053411666

namespace A134479

/-- `∑[ogf((1+3x^2-x^3)/(1-2x+x^2))]` -/
def P9888514641053411666.Spec : Prop :=
  ∀ n, P9888514641053411666.a n = A134479 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9888514641053411666.correct : P9888514641053411666.Spec := by
  sequence_tactic Tactics.keepers_merged [A134479] [A134479.P9888514641053411666.f1, A134479.P9888514641053411666.a, A134479.P17715061336719501876.a] []

end A134479

/-! ## A134479.P3142651226254650454

`3*n²-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A134479.P3142651226254650454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (3 * n ^ 2 : ℤ) - a (n - 1)

end

end A134479.P3142651226254650454

namespace A134479

/-- `3*n²-a(n-1)` -/
def P3142651226254650454.Spec : Prop :=
  ∀ n, P3142651226254650454.a n = A134479 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3142651226254650454.correct : P3142651226254650454.Spec := by
  sequence_tactic Tactics.keepers_merged [A134479] [A134479.P3142651226254650454.a, A134479.P17715061336719501876.a] []

end A134479

/-! ## A134479.P2279096121933663825

`gcd(3, a(n-1))*∑[n]` with `a(0)=1, a(1)=3`
-/

namespace A134479.P2279096121933663825
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.gcd 3 (a (n - 1)) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A134479.P2279096121933663825

namespace A134479

/-- `gcd(3, a(n-1))*∑[n]` -/
def P2279096121933663825.Spec : Prop :=
  ∀ n, (P2279096121933663825.a n : ℤ) = A134479 n

end A134479

/-! ## A134479.P17634201982485778348

`∑[∪[3*(n+2), (n+1)!]]`
-/

namespace A134479.P17634201982485778348
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 2)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134479.P17634201982485778348

namespace A134479

/-- `∑[∪[3*(n+2), (n+1)!]]` -/
def P17634201982485778348.Spec : Prop :=
  ∀ n, (P17634201982485778348.a n : ℤ) = A134479 n

end A134479

/-! ## A134479.P13950357353144259349

`∑[n*3%a(n-1)]` with `a(0)=1, a(1)=2, a(2)=6`
-/

namespace A134479.P13950357353144259349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6] fun n f1 =>
  n * (3 % f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134479.P13950357353144259349

namespace A134479

/-- `∑[n*3%a(n-1)]` -/
def P13950357353144259349.Spec : Prop :=
  ∀ n, (P13950357353144259349.a n : ℤ) = A134479 n

end A134479

/-! ## A134479.P16956002998171858810

`∑[3*n]^((n+2)%(n+1))`
-/

namespace A134479.P16956002998171858810
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ ((n + 2) % (n + 1))

end

end A134479.P16956002998171858810

namespace A134479

/-- `∑[3*n]^((n+2)%(n+1))` -/
def P16956002998171858810.Spec : Prop :=
  ∀ n, (P16956002998171858810.a n : ℤ) = A134479 n

end A134479

/-!
# A134480: Triangle read by rows: T(n,k) = Sum_{i=k..n} n + i.

The programs for A134480, the canonical program `A134480.P12508964545888919548` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134480 has offset 0).

The definition of A134480 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134480.P12508964545888919548

`row(n)*(2*row(n)+1)-(row(n)+col(n))*(row(n)+col(n)-1)/2`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134480

/-- `row(n)*(2*row(n)+1)-(row(n)+col(n))*(row(n)+col(n)-1)/2` -/
def P12508964545888919548.Spec : Prop :=
  ∀ n, P12508964545888919548.a n = (A134480 n : ℚ)

end A134480

/-! ## A134480.P17266584963141330145

`3*row(n)-col(n)+T(n-1,k)` with `a(0)=0`
-/

namespace A134480.P17266584963141330145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (3 * SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triUp a n

end

end A134480.P17266584963141330145

namespace A134480

/-- `3*row(n)-col(n)+T(n-1,k)` -/
def P17266584963141330145.Spec : Prop :=
  ∀ n, P17266584963141330145.a n = A134480 n

end A134480

/-! ## A134480.P2657626064463249514

`A104587(n)-(row(n)-col(n)+1)`
-/

namespace A134480.P2657626064463249514
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104587 n - ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) + 1)

end

end A134480.P2657626064463249514

namespace A134480

/-- `A104587(n)-(row(n)-col(n)+1)` -/
def P2657626064463249514.Spec : Prop :=
  ∀ n, P2657626064463249514.a n = A134480 n

end A134480

/-! ## A134480.P2507732356914389074

`A096037(n+1)-(col(n)+2)*(row(n)+1-col(n))`
-/

namespace A134480.P2507732356914389074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096037 (n + 1) - (SequenceMachineLib.triCol n + 2 : ℤ) * ((SequenceMachineLib.triRow n + 1 : ℤ) - (SequenceMachineLib.triCol n : ℤ))

end

end A134480.P2507732356914389074

namespace A134480

/-- `A096037(n+1)-(col(n)+2)*(row(n)+1-col(n))` -/
def P2507732356914389074.Spec : Prop :=
  ∀ n, P2507732356914389074.a n = A134480 n

end A134480

/-! ## A134480.P13201781655319117815

`A104587(n)-A004736(n+1)`
-/

namespace A134480.P13201781655319117815
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104587 n - A004736 (n + 1)

end

end A134480.P13201781655319117815

namespace A134480

/-- `A104587(n)-A004736(n+1)` -/
def P13201781655319117815.Spec : Prop :=
  ∀ n, P13201781655319117815.a n = A134480 n

end A134480

/-! ## A134480.P2096157969432557725

`A104587(n)-(A025581(n)+1)`
-/

namespace A134480.P2096157969432557725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104587 n - (A025581 n + 1)

end

end A134480.P2096157969432557725

namespace A134480

/-- `A104587(n)-(A025581(n)+1)` -/
def P2096157969432557725.Spec : Prop :=
  ∀ n, P2096157969432557725.a n = A134480 n

end A134480

/-! ## A134480.P4790268993051989668

`A095871(n+1)-A003991(n+1)`
-/

namespace A134480.P4790268993051989668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095871 (n + 1) - A003991 (n + 1)

end

end A134480.P4790268993051989668

namespace A134480

/-- `A095871(n+1)-A003991(n+1)` -/
def P4790268993051989668.Spec : Prop :=
  ∀ n, P4790268993051989668.a n = A134480 n

end A134480

/-! ## A134480.P18033603125059526161

`A096038(n+1)-A127738(n+1)`
-/

namespace A134480.P18033603125059526161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096038 (n + 1) - A127738 (n + 1)

end

end A134480.P18033603125059526161

namespace A134480

/-- `A096038(n+1)-A127738(n+1)` -/
def P18033603125059526161.Spec : Prop :=
  ∀ n, P18033603125059526161.a n = A134480 n

end A134480

/-! ## A134480.P3857645483736532756

`A096037(n+1)-A141429(n+1)`
-/

namespace A134480.P3857645483736532756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096037 (n + 1) - A141429 (n + 1)

end

end A134480.P3857645483736532756

namespace A134480

/-- `A096037(n+1)-A141429(n+1)` -/
def P3857645483736532756.Spec : Prop :=
  ∀ n, P3857645483736532756.a n = A134480 n

end A134480

/-!
# A134481: Row sums of triangle A134480.

The programs for A134481, the canonical program `A134481.P3195373075799668587` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134481 has offset 0).

The definition of A134481 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134481.P6627998493921904535

`5*C(n+2, 3)`
-/

namespace A134481.P6627998493921904535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * Nat.choose (n + 2) 3

end

end A134481.P6627998493921904535

namespace A134481

/-- `5*C(n+2, 3)` -/
def P6627998493921904535.Spec : Prop :=
  ∀ n, (P6627998493921904535.a n : ℤ) = A134481 n

/-- Found by the tactic `unfold_references`. -/
theorem P6627998493921904535.correct : P6627998493921904535.Spec := by
  intro n
  simp only [A134481, Nat.add_sub_cancel, A134481.P6627998493921904535.a, A134481.P3195373075799668587.a, A000292, A000292.P18322089543142633594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A134481

/-! ## A134481.P9590317615978373730

`ogf(5x/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A134481.P9590317615978373730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 5] [1, -4, 6, -4, 1] n

end

end A134481.P9590317615978373730

namespace A134481

/-- `ogf(5x/(1-4x+6x^2-4x^3+x^4))` -/
def P9590317615978373730.Spec : Prop :=
  ∀ n, P9590317615978373730.a n = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9590317615978373730.correct : P9590317615978373730.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P9590317615978373730.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a]

end A134481

/-! ## A134481.P3195373075799668587

`5*A000292(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134481

/-- `5*A000292(n)` -/
def P3195373075799668587.Spec : Prop :=
  ∀ n, P3195373075799668587.a n = A134481 n

theorem P3195373075799668587.correct : P3195373075799668587.Spec := by
  intro n
  simp only [A134481]

end A134481

/-! ## A134481.P10876506655279757671

`∑{#}[n, (n+#)*(1+#)]`
-/

namespace A134481.P10876506655279757671
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (n + k) * (1 + k)

end

end A134481.P10876506655279757671

namespace A134481

/-- `∑{#}[n, (n+#)*(1+#)]` -/
def P10876506655279757671.Spec : Prop :=
  ∀ n, (P10876506655279757671.a n : ℤ) = A134481 n

end A134481

/-! ## A134481.P3754253304646075863

`∑[∑[5*n]]`
-/

namespace A134481.P3754253304646075863
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134481.P3754253304646075863

namespace A134481

/-- `∑[∑[5*n]]` -/
def P3754253304646075863.Spec : Prop :=
  ∀ n, (P3754253304646075863.a n : ℤ) = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3754253304646075863.correct : P3754253304646075863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P3754253304646075863.f2, A134481.P3754253304646075863.f1, A134481.P3754253304646075863.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a]

end A134481

/-! ## A134481.P9367879279809268316

`∑[∑[n]]/cos(atan(2))²`
-/

namespace A134481.P9367879279809268316
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.cos (Real.arctan (2 : ℝ)) ^ 2

end

end A134481.P9367879279809268316

namespace A134481

/-- `∑[∑[n]]/cos(atan(2))²` -/
def P9367879279809268316.Spec : Prop :=
  ∀ n, P9367879279809268316.a n = (A134481 n : ℝ)

end A134481

/-! ## A134481.P9255226549538811427

`∑[∑[n]]/sin(acot(2))²`
-/

namespace A134481.P9255226549538811427
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) / Real.sin (SequenceMachineLib.acot (2 : ℝ)) ^ 2

end

end A134481.P9255226549538811427

namespace A134481

/-- `∑[∑[n]]/sin(acot(2))²` -/
def P9255226549538811427.Spec : Prop :=
  ∀ n, P9255226549538811427.a n = (A134481 n : ℝ)

end A134481

/-! ## A134481.P6138452511617271616

`∑[∑[a(n-1)+5]]` with `a(0)=0`
-/

namespace A134481.P6138452511617271616
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [0] fun n f2 =>
  f2 (n - 1) + 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134481.P6138452511617271616

namespace A134481

/-- `∑[∑[a(n-1)+5]]` -/
def P6138452511617271616.Spec : Prop :=
  ∀ n, (P6138452511617271616.a n : ℤ) = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6138452511617271616.correct : P6138452511617271616.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P6138452511617271616.f2, A134481.P6138452511617271616.f1, A134481.P6138452511617271616.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a]

end A134481

/-! ## A134481.P5825225135115648231

`a(n-2)+5*n²` with `a(0)=0, a(1)=5`
-/

namespace A134481.P5825225135115648231
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n a =>
  a (n - 2) + 5 * n ^ 2

end

end A134481.P5825225135115648231

namespace A134481

/-- `a(n-2)+5*n²` -/
def P5825225135115648231.Spec : Prop :=
  ∀ n, (P5825225135115648231.a n : ℤ) = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5825225135115648231.correct : P5825225135115648231.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P5825225135115648231.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a]

end A134481

/-! ## A134481.P5210671991172722337

`∑[∑[n]-∑[a(n-1)-4]]` with `a(0)=0`
-/

namespace A134481.P5210671991172722337
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f3 =>
  f3 (n - 1) - 4

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - ∑ j ∈ Finset.range (n + 1), f3 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134481.P5210671991172722337

namespace A134481

/-- `∑[∑[n]-∑[a(n-1)-4]]` -/
def P5210671991172722337.Spec : Prop :=
  ∀ n, P5210671991172722337.a n = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5210671991172722337.correct : P5210671991172722337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P5210671991172722337.f2, A134481.P5210671991172722337.f3, A134481.P5210671991172722337.f1, A134481.P5210671991172722337.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a]

end A134481

/-! ## A134481.P10541822063067646776

`floor(a(n-2)+n*5*n)` with `a(0)=0, a(1)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A134481.P10541822063067646776
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 5] fun n a =>
  a (n - 2) + n * (5 * n)

end

end A134481.P10541822063067646776

namespace A134481

/-- `floor(a(n-2)+n*5*n)` -/
def P10541822063067646776.Spec : Prop :=
  ∀ n, (P10541822063067646776.a n : ℤ) = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10541822063067646776.correct : P10541822063067646776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P10541822063067646776.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a]

end A134481

/-! ## A134481.P63259024240087020

`(n+2)/(n-1)*a(n-1)` with `a(0)=0, a(1)=5`
-/

namespace A134481.P63259024240087020
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 5] fun n a =>
  (n + 2 : ℚ) / ((n : ℤ) - 1 : ℚ) * a (n - 1)

end

end A134481.P63259024240087020

namespace A134481

/-- `(n+2)/(n-1)*a(n-1)` -/
def P63259024240087020.Spec : Prop :=
  ∀ n, P63259024240087020.a n = (A134481 n : ℚ)

end A134481

/-! ## A134481.P16838587006431206816

`lcm(n+2, (n+1)²)-∑[∑[n+2]]`
-/

namespace A134481.P16838587006431206816
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (n + 2) ((n + 1) ^ 2) : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A134481.P16838587006431206816

namespace A134481

/-- `lcm(n+2, (n+1)²)-∑[∑[n+2]]` -/
def P16838587006431206816.Spec : Prop :=
  ∀ n, P16838587006431206816.a n = A134481 n

end A134481

/-! ## A134481.P16468305708970576087

`a(n-1)/abs((n-1)/(n+2))` with `a(0)=0, a(1)=5`
-/

namespace A134481.P16468305708970576087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [0, 5] fun n a =>
  a (n - 1) / |((n : ℤ) - 1 : ℚ) / (n + 2 : ℚ)|

end

end A134481.P16468305708970576087

namespace A134481

/-- `a(n-1)/abs((n-1)/(n+2))` -/
def P16468305708970576087.Spec : Prop :=
  ∀ n, P16468305708970576087.a n = (A134481 n : ℚ)

end A134481

/-! ## A134481.P8039200889634535591

`A092185(n)-n`
-/

namespace A134481.P8039200889634535591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092185 n - (n : ℤ)

end

end A134481.P8039200889634535591

namespace A134481

/-- `A092185(n)-n` -/
def P8039200889634535591.Spec : Prop :=
  ∀ n, P8039200889634535591.a n = A134481 n

end A134481

/-! ## A134481.P16428360108048110647

`∑[A124080(n)]/2`
-/

namespace A134481.P16428360108048110647
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124080 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 2

end

end A134481.P16428360108048110647

namespace A134481

/-- `∑[A124080(n)]/2` -/
def P16428360108048110647.Spec : Prop :=
  ∀ n, P16428360108048110647.a n = (A134481 n : ℚ)

end A134481

/-! ## A134481.P675936624632628897

`∑[A194715(n)]/3`
-/

namespace A134481.P675936624632628897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194715 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 3

end

end A134481.P675936624632628897

namespace A134481

/-- `∑[A194715(n)]/3` -/
def P675936624632628897.Spec : Prop :=
  ∀ n, P675936624632628897.a n = (A134481 n : ℚ)

end A134481

/-! ## A134481.P1986502202107029998

`∑[A163761(n)]/4`
-/

namespace A134481.P1986502202107029998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163761 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 4

end

end A134481.P1986502202107029998

namespace A134481

/-- `∑[A163761(n)]/4` -/
def P1986502202107029998.Spec : Prop :=
  ∀ n, P1986502202107029998.a n = (A134481 n : ℚ)

end A134481

/-! ## A134481.P2909834415299828337

`∑[A123296(n)]/5`
-/

namespace A134481.P2909834415299828337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123296 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / 5

end

end A134481.P2909834415299828337

namespace A134481

/-- `∑[A123296(n)]/5` -/
def P2909834415299828337.Spec : Prop :=
  ∀ n, P2909834415299828337.a n = (A134481 n : ℚ)

end A134481

/-! ## A134481.P2367776352380542947

`A162148(n)+∑[n]`
-/

namespace A134481.P2367776352380542947
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162148 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A134481.P2367776352380542947

namespace A134481

/-- `A162148(n)+∑[n]` -/
def P2367776352380542947.Spec : Prop :=
  ∀ n, P2367776352380542947.a n = A134481 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2367776352380542947.correct : P2367776352380542947.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134481] [A134481.P2367776352380542947.f1, A134481.P2367776352380542947.a, A134481.P3195373075799668587.a] [A000292, A000292.P18322089543142633594.a, A162148, A162148.P5430377255311413739.a]

end A134481

/-!
# A134482: Triangle read by rows: row n consists of n followed by the numbers n through 2n-2.

The programs for A134482, the canonical program `A134482.P15143362080738563576` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134482 has offset 1).

The definition of A134482 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A134482.P7363101935857733214

`row(n)+a(C(col(n), 2))` with `a(0)=1`
-/

namespace A134482.P7363101935857733214
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triRow n + a (Nat.choose (SequenceMachineLib.triCol n) 2)

end

end A134482.P7363101935857733214

namespace A134482

/-- `row(n)+a(C(col(n), 2))` -/
def P7363101935857733214.Spec : Prop :=
  ∀ n, (P7363101935857733214.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P14863239940208268462

`char[∑[n]]+col(n)+row(n)`
-/

namespace A134482.P14863239940208268462
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + (SequenceMachineLib.triCol n + SequenceMachineLib.triRow n)

end

end A134482.P14863239940208268462

namespace A134482

/-- `char[∑[n]]+col(n)+row(n)` -/
def P14863239940208268462.Spec : Prop :=
  ∀ n, (P14863239940208268462.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P13921300662402856065

`floor(row(n)+sqrt(col(n)²+1))`
-/

namespace A134482.P13921300662402856065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.triRow n : ℝ) + Real.sqrt (SequenceMachineLib.triCol n ^ 2 + 1 : ℝ)⌋

end

end A134482.P13921300662402856065

namespace A134482

/-- `floor(row(n)+sqrt(col(n)²+1))` -/
def P13921300662402856065.Spec : Prop :=
  ∀ n, P13921300662402856065.a n = A134482 (n + 1)

end A134482

/-! ## A134482.P15680190614037958375

`round(sqrt(col(n)²+1))+row(n)`
-/

namespace A134482.P15680190614037958375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (SequenceMachineLib.triCol n ^ 2 + 1 : ℝ)) + (SequenceMachineLib.triRow n : ℤ)

end

end A134482.P15680190614037958375

namespace A134482

/-- `round(sqrt(col(n)²+1))+row(n)` -/
def P15680190614037958375.Spec : Prop :=
  ∀ n, P15680190614037958375.a n = A134482 (n + 1)

end A134482

/-! ## A134482.P9445265562304470993

`row(n)+row(C(col(n), 2))+1`
-/

namespace A134482.P9445265562304470993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n + (SequenceMachineLib.triRow (Nat.choose (SequenceMachineLib.triCol n) 2) + 1)

end

end A134482.P9445265562304470993

namespace A134482

/-- `row(n)+row(C(col(n), 2))+1` -/
def P9445265562304470993.Spec : Prop :=
  ∀ n, (P9445265562304470993.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P14960346978208707622

`T(n-1,k-1)+row(n)+col(n)+1-T(n,k-1)` with `a(0)=1`
-/

namespace A134482.P14960346978208707622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triRow n : ℤ) + (SequenceMachineLib.triCol n : ℤ) + 1 - SequenceMachineLib.triLeft a n

end

end A134482.P14960346978208707622

namespace A134482

/-- `T(n-1,k-1)+row(n)+col(n)+1-T(n,k-1)` -/
def P14960346978208707622.Spec : Prop :=
  ∀ n, P14960346978208707622.a n = A134482 (n + 1)

end A134482

/-! ## A134482.P2953812903016250528

`T(T(n-1,k-1), 2*T(n-1,k-1))+row(n)+col(n)` with `a(0)=1`
-/

namespace A134482.P2953812903016250528
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (2 * SequenceMachineLib.triUpLeft a n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P2953812903016250528

namespace A134482

/-- `T(T(n-1,k-1), 2*T(n-1,k-1))+row(n)+col(n)` -/
def P2953812903016250528.Spec : Prop :=
  ∀ n, (P2953812903016250528.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P13002911458606038198

`T(T(n-1,k+1)-T(n-1,k), T(n-1,k-1))+row(n)+col(n)` with `a(0)=1, a(1)=2`
-/

namespace A134482.P13002911458606038198
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n a =>
  SequenceMachineLib.triAt a (((SequenceMachineLib.triUpRight a n : ℕ) : ℤ) - ((SequenceMachineLib.triUp a n : ℕ) : ℤ)) ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P13002911458606038198

namespace A134482

/-- `T(T(n-1,k+1)-T(n-1,k), T(n-1,k-1))+row(n)+col(n)` -/
def P13002911458606038198.Spec : Prop :=
  ∀ n, (P13002911458606038198.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P4607695418966773485

`T(T(n-1,k-1), T(n-1,k-1)+col(n))+row(n)+col(n)` with `a(0)=1`
-/

namespace A134482.P4607695418966773485
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triUpLeft a n : ℕ) : ℤ) (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P4607695418966773485

namespace A134482

/-- `T(T(n-1,k-1), T(n-1,k-1)+col(n))+row(n)+col(n)` -/
def P4607695418966773485.Spec : Prop :=
  ∀ n, (P4607695418966773485.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P16721047442332282716

`char[∑[n]]+n-C(∑[char[∑[n+1]]], 2)`
-/

namespace A134482.P16721047442332282716
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def f5 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f5 j

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) + ((n : ℤ) - (Nat.choose (∑ j ∈ Finset.range (n + 1), f3 j) 2 : ℤ))

end

end A134482.P16721047442332282716

namespace A134482

/-- `char[∑[n]]+n-C(∑[char[∑[n+1]]], 2)` -/
def P16721047442332282716.Spec : Prop :=
  ∀ n, P16721047442332282716.a n = A134482 (n + 1)

end A134482

/-! ## A134482.P9820533621408659618

`T(col(n), 2*col(n))+row(n)+col(n)` with `a(0)=1`
-/

namespace A134482.P9820533621408659618
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (2 * SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P9820533621408659618

namespace A134482

/-- `T(col(n), 2*col(n))+row(n)+col(n)` -/
def P9820533621408659618.Spec : Prop :=
  ∀ n, (P9820533621408659618.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P13691170866690415645

`T(T(n-1,k)-row(n), col(n))+row(n)+col(n)` with `a(0)=1`
-/

namespace A134482.P13691170866690415645
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (((SequenceMachineLib.triUp a n : ℕ) : ℤ) - (SequenceMachineLib.triRow n : ℤ)) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P13691170866690415645

namespace A134482

/-- `T(T(n-1,k)-row(n), col(n))+row(n)+col(n)` -/
def P13691170866690415645.Spec : Prop :=
  ∀ n, (P13691170866690415645.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P3577177623954277366

`T(T(1, T(n-1,k+1)+2), col(n))+row(n)+col(n)` with `a(0)=1`
-/

namespace A134482.P3577177623954277366
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUpRight a n + 2 : ℤ) : ℕ) : ℤ) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P3577177623954277366

namespace A134482

/-- `T(T(1, T(n-1,k+1)+2), col(n))+row(n)+col(n)` -/
def P3577177623954277366.Spec : Prop :=
  ∀ n, (P3577177623954277366.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P14571509684797257740

`T(T(1, T(n-1,k)+2), col(n))+row(n)+col(n)` with `a(0)=1`
-/

namespace A134482.P14571509684797257740
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triAt a 1 (SequenceMachineLib.triUp a n + 2 : ℤ) : ℕ) : ℤ) (SequenceMachineLib.triCol n : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P14571509684797257740

namespace A134482

/-- `T(T(1, T(n-1,k)+2), col(n))+row(n)+col(n)` -/
def P14571509684797257740.Spec : Prop :=
  ∀ n, (P14571509684797257740.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P6805174645822908348

`T(col(n), T(col(n), 1))+row(n)+col(n)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A134482.P6805174645822908348
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) 1 : ℕ) : ℤ) + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n

end

end A134482.P6805174645822908348

namespace A134482

/-- `T(col(n), T(col(n), 1))+row(n)+col(n)` -/
def P6805174645822908348.Spec : Prop :=
  ∀ n, (P6805174645822908348.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P15143362080738563576

`A134403(n)+1`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A134482

/-- `A134403(n)+1` -/
def P15143362080738563576.Spec : Prop :=
  ∀ n, P15143362080738563576.a n = A134482 (n + 1)

theorem P15143362080738563576.correct : P15143362080738563576.Spec := by
  intro n
  simp only [A134482, Nat.add_sub_cancel]

end A134482

/-! ## A134482.P6207830771256820021

`floor(log2(A130324(n)+1))`
-/

namespace A134482.P6207830771256820021
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A130324 n + 1).toNat

end

end A134482.P6207830771256820021

namespace A134482

/-- `floor(log2(A130324(n)+1))` -/
def P6207830771256820021.Spec : Prop :=
  ∀ n, (P6207830771256820021.a n : ℤ) = A134482 (n + 1)

end A134482

/-! ## A134482.P7706048073955855366

`A051162(char[∑[n]]+n)`
-/

namespace A134482.P7706048073955855366
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A134482.P7706048073955855366

namespace A134482

/-- `A051162(char[∑[n]]+n)` -/
def P7706048073955855366.Spec : Prop :=
  ∀ n, P7706048073955855366.a n = A134482 (n + 1)

end A134482

/-! ## A134482.P11320716518859282802

`A094727(char[∑[n]]+n)`
-/

namespace A134482.P11320716518859282802
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A134482.P11320716518859282802

namespace A134482

/-- `A094727(char[∑[n]]+n)` -/
def P11320716518859282802.Spec : Prop :=
  ∀ n, P11320716518859282802.a n = A134482 (n + 1)

end A134482

/-! ## A134482.P5761654306731613802

`A134478(char[∑[n]]+n)`
-/

namespace A134482.P5761654306731613802
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134478 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A134482.P5761654306731613802

namespace A134482

/-- `A134478(char[∑[n]]+n)` -/
def P5761654306731613802.Spec : Prop :=
  ∀ n, P5761654306731613802.a n = A134482 (n + 1)

end A134482

/-!
# A134483: Triangle read by rows: T(n,k) = 2n + k - 2; 1 <= k <= n.

The programs for A134483, the canonical program `A134483.P6787010063290850942` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134483 has offset 1).

The definition of A134483 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*row(n)+col(n)+1` (program `A134483.P6787010063290850942`, by `A134483.P6787010063290850942.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134483.P6787010063290850942

`2*row(n)+col(n)+1`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134483

/-- `2*row(n)+col(n)+1` -/
def P6787010063290850942.Spec : Prop :=
  ∀ n, (P6787010063290850942.a n : ℤ) = A134483 (n + 1)

theorem P6787010063290850942.correct : P6787010063290850942.Spec := by
  intro n
  simp only [A134483, Nat.add_sub_cancel]

end A134483

/-! ## A134483.P12793673870016331572

`2*(row(n)+1)+col(n)+1-2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A134483.P12793673870016331572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (SequenceMachineLib.triRow n + 1) + (SequenceMachineLib.triCol n + 1) : ℤ) - 2

end

end A134483.P12793673870016331572

namespace A134483

/-- `2*(row(n)+1)+col(n)+1-2` -/
def P12793673870016331572.Spec : Prop :=
  ∀ n, P12793673870016331572.a n = A134483 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12793673870016331572.correct : P12793673870016331572.Spec := by
  intro n
  simp only [A134483, Nat.add_sub_cancel, A134483.P12793673870016331572.a, A134483.P6787010063290850942.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134483

/-! ## A134483.P1096721902368672084

`A002260(n+1)+2*A003056(n)`
-/

namespace A134483.P1096721902368672084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) + 2 * A003056 n

end

end A134483.P1096721902368672084

namespace A134483

/-- `A002260(n+1)+2*A003056(n)` -/
def P1096721902368672084.Spec : Prop :=
  ∀ n, P1096721902368672084.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P15965750842521568071

`or(T(n-1,k), T(n-1,k-1)+1)+2` with `a(0)=1`
-/

namespace A134483.P15965750842521568071
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  Nat.lor (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n + 1) + 2

end

end A134483.P15965750842521568071

namespace A134483

/-- `or(T(n-1,k), T(n-1,k-1)+1)+2` -/
def P15965750842521568071.Spec : Prop :=
  ∀ n, (P15965750842521568071.a n : ℤ) = A134483 (n + 1)

end A134483

/-! ## A134483.P15737610175761803606

`col(n)+∑[abs(T(n-1,k))]` with `a(0)=1, a(1)=2`
-/

namespace A134483.P15737610175761803606
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134483.P15737610175761803606

namespace A134483

/-- `col(n)+∑[abs(T(n-1,k))]` -/
def P15737610175761803606.Spec : Prop :=
  ∀ n, (P15737610175761803606.a n : ℤ) = A134483 (n + 1)

end A134483

/-! ## A134483.P14707253075969523824

`1+2*row(n)+col(n)`
-/

namespace A134483.P14707253075969523824
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (2 * SequenceMachineLib.triRow n + SequenceMachineLib.triCol n)

end

end A134483.P14707253075969523824

namespace A134483

/-- `1+2*row(n)+col(n)` -/
def P14707253075969523824.Spec : Prop :=
  ∀ n, (P14707253075969523824.a n : ℤ) = A134483 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P14707253075969523824.correct : P14707253075969523824.Spec := by
  intro n
  simp only [A134483, Nat.add_sub_cancel, A134483.P14707253075969523824.a, A134483.P6787010063290850942.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134483

/-! ## A134483.P18089827791630493705

`1+row(n)+col(n)+row(n)`
-/

namespace A134483.P18089827791630493705
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.triRow n + SequenceMachineLib.triCol n + SequenceMachineLib.triRow n

end

end A134483.P18089827791630493705

namespace A134483

/-- `1+row(n)+col(n)+row(n)` -/
def P18089827791630493705.Spec : Prop :=
  ∀ n, (P18089827791630493705.a n : ℤ) = A134483 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P18089827791630493705.correct : P18089827791630493705.Spec := by
  intro n
  simp only [A134483, Nat.add_sub_cancel, A134483.P18089827791630493705.a, A134483.P6787010063290850942.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A134483

/-! ## A134483.P15257969010374551612

`T(n,k-1)+(T(n-1,k-1)+2-T(n,k-1))*row(n)+1` with `a(0)=1`
-/

namespace A134483.P15257969010374551612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triLeft a n + (SequenceMachineLib.triUpLeft a n + 2 - SequenceMachineLib.triLeft a n) * (SequenceMachineLib.triRow n : ℤ) + 1

end

end A134483.P15257969010374551612

namespace A134483

/-- `T(n,k-1)+(T(n-1,k-1)+2-T(n,k-1))*row(n)+1` -/
def P15257969010374551612.Spec : Prop :=
  ∀ n, P15257969010374551612.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P2513488418465952643

`A002262(n)+∑[2*char[∑[n]]]-1`
-/

namespace A134483.P2513488418465952643
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n + (((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1)

end

end A134483.P2513488418465952643

namespace A134483

/-- `A002262(n)+∑[2*char[∑[n]]]-1` -/
def P2513488418465952643.Spec : Prop :=
  ∀ n, P2513488418465952643.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P8049008420639834823

`A131507(n)+A002262(n)`
-/

namespace A134483.P8049008420639834823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131507 n + A002262 n

end

end A134483.P8049008420639834823

namespace A134483

/-- `A131507(n)+A002262(n)` -/
def P8049008420639834823.Spec : Prop :=
  ∀ n, P8049008420639834823.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P10951175894366191028

`A131413(n)-A114327(n)`
-/

namespace A134483.P10951175894366191028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131413 n - A114327 n

end

end A134483.P10951175894366191028

namespace A134483

/-- `A131413(n)-A114327(n)` -/
def P10951175894366191028.Spec : Prop :=
  ∀ n, P10951175894366191028.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P7591153603119042757

`A131507(n)+log2(A059268(n))`
-/

namespace A134483.P7591153603119042757
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A131507 n : ℝ) + Real.logb 2 (A059268 n : ℝ)

end

end A134483.P7591153603119042757

namespace A134483

/-- `A131507(n)+log2(A059268(n))` -/
def P7591153603119042757.Spec : Prop :=
  ∀ n, P7591153603119042757.a n = (A134483 (n + 1) : ℝ)

end A134483

/-! ## A134483.P18049900459007784519

`A051162(n)+∑[A010054(n)]`
-/

namespace A134483.P18049900459007784519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A134483.P18049900459007784519

namespace A134483

/-- `A051162(n)+∑[A010054(n)]` -/
def P18049900459007784519.Spec : Prop :=
  ∀ n, P18049900459007784519.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P14178456617117546206

`A051162(n)+A002024(n+1)`
-/

namespace A134483.P14178456617117546206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051162 n + A002024 (n + 1)

end

end A134483.P14178456617117546206

namespace A134483

/-- `A051162(n)+A002024(n+1)` -/
def P14178456617117546206.Spec : Prop :=
  ∀ n, P14178456617117546206.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P15579057156489907107

`A003056(n)+A051162(n)+1`
-/

namespace A134483.P15579057156489907107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 n + (A051162 n + 1)

end

end A134483.P15579057156489907107

namespace A134483

/-- `A003056(n)+A051162(n)+1` -/
def P15579057156489907107.Spec : Prop :=
  ∀ n, P15579057156489907107.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P3244540787078521543

`A094727(n+1)+A003056(n)`
-/

namespace A134483.P3244540787078521543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094727 (n + 1) + A003056 n

end

end A134483.P3244540787078521543

namespace A134483

/-- `A094727(n+1)+A003056(n)` -/
def P3244540787078521543.Spec : Prop :=
  ∀ n, P3244540787078521543.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P1161438547884173680

`A134482(n+1)+A123578(n)`
-/

namespace A134483.P1161438547884173680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134482 (n + 1) + A123578 n

end

end A134483.P1161438547884173680

namespace A134483

/-- `A134482(n+1)+A123578(n)` -/
def P1161438547884173680.Spec : Prop :=
  ∀ n, P1161438547884173680.a n = A134483 (n + 1)

end A134483

/-! ## A134483.P15799742178173868683

`A279891(n)+A002260(n+1)`
-/

namespace A134483.P15799742178173868683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279891 n + A002260 (n + 1)

end

end A134483.P15799742178173868683

namespace A134483

/-- `A279891(n)+A002260(n+1)` -/
def P15799742178173868683.Spec : Prop :=
  ∀ n, P15799742178173868683.a n = A134483 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P15799742178173868683.correct : P15799742178173868683.Spec := by
  intro n
  simp only [A134483, Nat.add_sub_cancel, A134483.P15799742178173868683.a, A134483.P6787010063290850942.a, A002260, A002260.P9170571874073898642.a, A279891, A279891.P11915647867805557395.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134483

/-! ## A134483.P4794329147408259563

`A131421(n+1)-A002262(n)`
-/

namespace A134483.P4794329147408259563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131421 (n + 1) - A002262 n

end

end A134483.P4794329147408259563

namespace A134483

/-- `A131421(n+1)-A002262(n)` -/
def P4794329147408259563.Spec : Prop :=
  ∀ n, P4794329147408259563.a n = A134483 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4794329147408259563.correct : P4794329147408259563.Spec := by
  intro n
  simp only [A134483, Nat.add_sub_cancel, A134483.P4794329147408259563.a, A134483.P6787010063290850942.a, A002262, A002262.P17823619022233514403.a, A131421, A131421.P16745487656165401881.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134483

/-! ## A134483.P8101683218843553076

`A127948(n)+A131413(n)-1`
-/

namespace A134483.P8101683218843553076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127948 n + (A131413 n - 1)

end

end A134483.P8101683218843553076

namespace A134483

/-- `A127948(n)+A131413(n)-1` -/
def P8101683218843553076.Spec : Prop :=
  ∀ n, P8101683218843553076.a n = A134483 (n + 1)

end A134483

/-!
# A134484: Triangle, read by rows, where T(n,k) = 2^[n*(n-1) - k*(k-1)] * binomial(n,k) for n>=k>=0.

The programs for A134484, the canonical program `A134484.P8320645619748826199` is in `Seq.B000.C023`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134484 has offset 0).

The definition of A134484 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134484.P8320645619748826199

`2^(row(n)*(row(n)-1)-col(n)*(col(n)-1))*C(row(n), col(n))`

The canonical program, it is in `Seq.B000.C023`.
-/

namespace A134484

/-- `2^(row(n)*(row(n)-1)-col(n)*(col(n)-1))*C(row(n), col(n))` -/
def P8320645619748826199.Spec : Prop :=
  ∀ n, P8320645619748826199.a n = (A134484 n : ℚ)

end A134484

/-! ## A134484.P6452088185883151699

`A277219(n)²/A007318(n)`
-/

namespace A134484.P6452088185883151699
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277219 n ^ 2 : ℚ) / (A007318 n : ℚ)

end

end A134484.P6452088185883151699

namespace A134484

/-- `A277219(n)²/A007318(n)` -/
def P6452088185883151699.Spec : Prop :=
  ∀ n, P6452088185883151699.a n = (A134484 n : ℚ)

end A134484

/-! ## A134484.P9391214089587763512

`abs(A277219(n)²/A130595(n))`
-/

namespace A134484.P9391214089587763512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A277219 n ^ 2 : ℚ) / (A130595 n : ℚ)|

end

end A134484.P9391214089587763512

namespace A134484

/-- `abs(A277219(n)²/A130595(n))` -/
def P9391214089587763512.Spec : Prop :=
  ∀ n, P9391214089587763512.a n = (A134484 n : ℚ)

end A134484

/-! ## A134484.P11434000533648173287

`A011782(A329854(n))*A277219(n)`
-/

namespace A134484.P11434000533648173287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A329854 n).toNat * A277219 n

end

end A134484.P11434000533648173287

namespace A134484

/-- `A011782(A329854(n))*A277219(n)` -/
def P11434000533648173287.Spec : Prop :=
  ∀ n, P11434000533648173287.a n = A134484 n

end A134484

/-! ## A134484.P5349206259711963594

`A011782(A329854(n))²*A007318(n)`
-/

namespace A134484.P5349206259711963594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A329854 n).toNat ^ 2 * A007318 n

end

end A134484.P5349206259711963594

namespace A134484

/-- `A011782(A329854(n))²*A007318(n)` -/
def P5349206259711963594.Spec : Prop :=
  ∀ n, P5349206259711963594.a n = A134484 n

end A134484

/-! ## A134484.P4150927753806722691

`abs(A130595(n))*A011782(A329854(n))²`
-/

namespace A134484.P4150927753806722691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A130595 n| * A011782 (A329854 n).toNat ^ 2

end

end A134484.P4150927753806722691

namespace A134484

/-- `abs(A130595(n))*A011782(A329854(n))²` -/
def P4150927753806722691.Spec : Prop :=
  ∀ n, P4150927753806722691.a n = A134484 n

end A134484

/-! ## A134484.P7281605589561749389

`A011782(A329854(n))²*A004526(A028326(n))`
-/

namespace A134484.P7281605589561749389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 (A329854 n).toNat ^ 2 * A004526 (A028326 n).toNat

end

end A134484.P7281605589561749389

namespace A134484

/-- `A011782(A329854(n))²*A004526(A028326(n))` -/
def P7281605589561749389.Spec : Prop :=
  ∀ n, P7281605589561749389.a n = A134484 n

end A134484

/-!
# A134485: Row sums of triangle A134484(n,k) = 2^[n(n-1) - k(k-1)] * C(n,k).

The programs for A134485, there is no canonical definition to state claims against.
-/

/-! ## A134485.P6955007599920287563

`A258851(A001417(n))+1`
-/

namespace A134485.P6955007599920287563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258851 (A001417 n).toNat + 1

end

end A134485.P6955007599920287563

/-!
# A134486: a(0)=1; for n>=1, a(n) = the largest prime dividing n*a(n-1) + 1.

The programs for A134486, there is no canonical definition to state claims against.
-/

/-! ## A134486.P10394619972550876722

`A006530(1+a(n-1)*n)` with `a(0)=1`
-/

namespace A134486.P10394619972550876722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (1 + a (n - 1) * (n : ℤ)).toNat

end

end A134486.P10394619972550876722

/-! ## A134486.P8015081954847084003

`A088387(1+n*a(n-1))` with `a(0)=1`
-/

namespace A134486.P8015081954847084003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A088387 (1 + (n : ℤ) * a (n - 1)).toNat

end

end A134486.P8015081954847084003

/-! ## A134486.P15039845374995147926

`A327667(n*a(n-1))` with `a(0)=1`
-/

namespace A134486.P15039845374995147926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A327667 ((n : ℤ) * a (n - 1)).toNat

end

end A134486.P15039845374995147926

/-!
# A134487: a(1)=1; for n>=2, a(n) = the largest prime dividing n*a(n-1) + 1.

The programs for A134487, there is no canonical definition to state claims against.
-/

/-! ## A134487.P12353183619377412918

`A006530(1+(n+1)*a(n-1))` with `a(0)=1`
-/

namespace A134487.P12353183619377412918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A006530 (1 + (n + 1 : ℤ) * a (n - 1)).toNat

end

end A134487.P12353183619377412918

/-! ## A134487.P7714921342709330601

`A076566((n+1)*a(n-1))` with `a(0)=1`
-/

namespace A134487.P7714921342709330601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A076566 ((n + 1 : ℤ) * a (n - 1)).toNat

end

end A134487.P7714921342709330601

/-!
# A134488: a(0)=1. a(n) = n + d(a(n-1)), where d(m) is the number of positive divisors of m.

The programs for A134488, the canonical program `A134488.P1572113780692596198` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134488 has offset 0).

The definition of A134488 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A134488.P1572113780692596198

`n+A000005(a(n-1))` with `a(0)=1`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A134488

/-- `n+A000005(a(n-1))` -/
def P1572113780692596198.Spec : Prop :=
  ∀ n, P1572113780692596198.a n = A134488 n

theorem P1572113780692596198.correct : P1572113780692596198.Spec := by
  intro n
  simp only [A134488]

end A134488

/-! ## A134488.P3228713357118735190

`A179941(a(n-1))+n` with `a(0)=1`
-/

namespace A134488.P3228713357118735190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A179941 (a (n - 1)).toNat + (n : ℤ)

end

end A134488.P3228713357118735190

namespace A134488

/-- `A179941(a(n-1))+n` -/
def P3228713357118735190.Spec : Prop :=
  ∀ n, P3228713357118735190.a n = A134488 n

end A134488

/-! ## A134488.P9146098994837374033

`A179942(a(n-1))+n` with `a(0)=1`
-/

namespace A134488.P9146098994837374033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A179942 (a (n - 1)).toNat + (n : ℤ)

end

end A134488.P9146098994837374033

namespace A134488

/-- `A179942(a(n-1))+n` -/
def P9146098994837374033.Spec : Prop :=
  ∀ n, P9146098994837374033.a n = A134488 n

end A134488

/-! ## A134488.P1982955250910114352

`A046951(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P1982955250910114352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A046951 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P1982955250910114352

namespace A134488

/-- `A046951(a(n-1)²)+n` -/
def P1982955250910114352.Spec : Prop :=
  ∀ n, P1982955250910114352.a n = A134488 n

end A134488

/-! ## A134488.P10978790214935844758

`A322483(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P10978790214935844758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A322483 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P10978790214935844758

namespace A134488

/-- `A322483(a(n-1)²)+n` -/
def P10978790214935844758.Spec : Prop :=
  ∀ n, P10978790214935844758.a n = A134488 n

end A134488

/-! ## A134488.P3371547425816904663

`A332712(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P3371547425816904663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A332712 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P3371547425816904663

namespace A134488

/-- `A332712(a(n-1)²)+n` -/
def P3371547425816904663.Spec : Prop :=
  ∀ n, P3371547425816904663.a n = A134488 n

end A134488

/-! ## A134488.P13475875033158532442

`A365171(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P13475875033158532442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A365171 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P13475875033158532442

namespace A134488

/-- `A365171(a(n-1)²)+n` -/
def P13475875033158532442.Spec : Prop :=
  ∀ n, P13475875033158532442.a n = A134488 n

end A134488

/-! ## A134488.P4264581674570644536

`A365552(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P4264581674570644536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A365552 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P4264581674570644536

namespace A134488

/-- `A365552(a(n-1)²)+n` -/
def P4264581674570644536.Spec : Prop :=
  ∀ n, P4264581674570644536.a n = A134488 n

end A134488

/-! ## A134488.P4764273511082752033

`A367987(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P4764273511082752033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A367987 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P4764273511082752033

namespace A134488

/-- `A367987(a(n-1)²)+n` -/
def P4764273511082752033.Spec : Prop :=
  ∀ n, P4764273511082752033.a n = A134488 n

end A134488

/-! ## A134488.P2857209806163263755

`A369308(a(n-1)²)+n` with `a(0)=1`
-/

namespace A134488.P2857209806163263755
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A369308 (a (n - 1) ^ 2).toNat + (n : ℤ)

end

end A134488.P2857209806163263755

namespace A134488

/-- `A369308(a(n-1)²)+n` -/
def P2857209806163263755.Spec : Prop :=
  ∀ n, P2857209806163263755.a n = A134488 n

end A134488

/-!
# A134489: a(n) = Fibonacci(5*n + 2).

The programs for A134489, the canonical program `A134489.P6543764356167190808` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134489 has offset 0).

The definition of A134489 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(5*n+2)` (program `A134489.P6543764356167190808`, by `A134489.P6543764356167190808.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134489.P6957723265818517313

`ogf((1+2x)/(1-11x-x^2))`
-/

namespace A134489.P6957723265818517313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -11, -1] n

end

end A134489.P6957723265818517313

namespace A134489

/-- `ogf((1+2x)/(1-11x-x^2))` -/
def P6957723265818517313.Spec : Prop :=
  ∀ n, P6957723265818517313.a n = A134489 n

end A134489

/-! ## A134489.P6543764356167190808

`A000045(5*n+2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134489

/-- `A000045(5*n+2)` -/
def P6543764356167190808.Spec : Prop :=
  ∀ n, P6543764356167190808.a n = A134489 n

theorem P6543764356167190808.correct : P6543764356167190808.Spec := by
  intro n
  simp only [A134489]

end A134489

/-! ## A134489.P1299068745026155466

`2*A049666(n)+A049666(n+1)`
-/

namespace A134489.P1299068745026155466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A049666 n + A049666 (n + 1)

end

end A134489.P1299068745026155466

namespace A134489

/-- `2*A049666(n)+A049666(n+1)` -/
def P1299068745026155466.Spec : Prop :=
  ∀ n, P1299068745026155466.a n = A134489 n

end A134489

/-! ## A134489.P1237043064204400655

`a(n-2)+11*a(n-1)` with `a(0)=1, a(1)=13`
-/

namespace A134489.P1237043064204400655
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 13] fun n a =>
  a (n - 2) + 11 * a (n - 1)

end

end A134489.P1237043064204400655

namespace A134489

/-- `a(n-2)+11*a(n-1)` -/
def P1237043064204400655.Spec : Prop :=
  ∀ n, (P1237043064204400655.a n : ℤ) = A134489 n

end A134489

/-! ## A134489.P9119168443778669245

`a(n-2)+lcm(11, a(n-1))` with `a(0)=1, a(1)=13`
-/

namespace A134489.P9119168443778669245
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 13] fun n a =>
  a (n - 2) + Nat.lcm 11 (a (n - 1))

end

end A134489.P9119168443778669245

namespace A134489

/-- `a(n-2)+lcm(11, a(n-1))` -/
def P9119168443778669245.Spec : Prop :=
  ∀ n, (P9119168443778669245.a n : ℤ) = A134489 n

end A134489

/-! ## A134489.P774961673193078120

`A373566(5*n)`
-/

namespace A134489.P774961673193078120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373566 (5 * n)

end

end A134489.P774961673193078120

namespace A134489

/-- `A373566(5*n)` -/
def P774961673193078120.Spec : Prop :=
  ∀ n, P774961673193078120.a n = A134489 n

end A134489

/-! ## A134489.P2487952245608974812

`A096748(10*n)`
-/

namespace A134489.P2487952245608974812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096748 (10 * n)

end

end A134489.P2487952245608974812

namespace A134489

/-- `A096748(10*n)` -/
def P2487952245608974812.Spec : Prop :=
  ∀ n, P2487952245608974812.a n = A134489 n

end A134489

/-! ## A134489.P12696742379697295636

`A264800(5*n+2)`
-/

namespace A134489.P12696742379697295636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264800 (5 * n + 2)

end

end A134489.P12696742379697295636

namespace A134489

/-- `A264800(5*n+2)` -/
def P12696742379697295636.Spec : Prop :=
  ∀ n, P12696742379697295636.a n = A134489 n

end A134489

/-! ## A134489.P12319682429271548226

`A212804(5*n+3)`
-/

namespace A134489.P12319682429271548226
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (5 * n + 3)

end

end A134489.P12319682429271548226

namespace A134489

/-- `A212804(5*n+3)` -/
def P12319682429271548226.Spec : Prop :=
  ∀ n, P12319682429271548226.a n = A134489 n

end A134489

/-! ## A134489.P8648954132110229982

`record[Δ[A051111(n+1)]]`
-/

namespace A134489.P8648954132110229982
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051111 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134489.P8648954132110229982

namespace A134489

/-- `record[Δ[A051111(n+1)]]` -/
def P8648954132110229982.Spec : Prop :=
  ∀ n, P8648954132110229982.a n = A134489 n

end A134489

/-!
# A134490: a(n) = Fibonacci(5n + 3).

The programs for A134490, the canonical program `A134490.P9053930390133445064` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134490 has offset 0).

The definition of A134490 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(5*n+3)` (program `A134490.P9053930390133445064`, by `A134490.P9053930390133445064.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134490.P10423148881624900630

`ogf((2-x)/(1-11x-x^2))`
-/

namespace A134490.P10423148881624900630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1] [1, -11, -1] n

end

end A134490.P10423148881624900630

namespace A134490

/-- `ogf((2-x)/(1-11x-x^2))` -/
def P10423148881624900630.Spec : Prop :=
  ∀ n, P10423148881624900630.a n = A134490 n

end A134490

/-! ## A134490.P4525670655401888910

`11*a(n-1)+a(n-2)` with `a(0)=2, a(1)=21`
-/

namespace A134490.P4525670655401888910
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 21] fun n a =>
  11 * a (n - 1) + a (n - 2)

end

end A134490.P4525670655401888910

namespace A134490

/-- `11*a(n-1)+a(n-2)` -/
def P4525670655401888910.Spec : Prop :=
  ∀ n, (P4525670655401888910.a n : ℤ) = A134490 n

end A134490

/-! ## A134490.P9053930390133445064

`A000045(5*n+3)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134490

/-- `A000045(5*n+3)` -/
def P9053930390133445064.Spec : Prop :=
  ∀ n, P9053930390133445064.a n = A134490 n

theorem P9053930390133445064.correct : P9053930390133445064.Spec := by
  intro n
  simp only [A134490]

end A134490

/-! ## A134490.P13830576806248847437

`A020695(5*n)`
-/

namespace A134490.P13830576806248847437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (5 * n)

end

end A134490.P13830576806248847437

namespace A134490

/-- `A020695(5*n)` -/
def P13830576806248847437.Spec : Prop :=
  ∀ n, P13830576806248847437.a n = A134490 n

end A134490

/-! ## A134490.P18236937330036456678

`A097594(10*n)`
-/

namespace A134490.P18236937330036456678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097594 (10 * n)

end

end A134490.P18236937330036456678

namespace A134490

/-- `A097594(10*n)` -/
def P18236937330036456678.Spec : Prop :=
  ∀ n, P18236937330036456678.a n = A134490 n

end A134490

/-! ## A134490.P950793077934502790

`A001911(5*n)+2`
-/

namespace A134490.P950793077934502790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001911 (5 * n) + 2

end

end A134490.P950793077934502790

namespace A134490

/-- `A001911(5*n)+2` -/
def P950793077934502790.Spec : Prop :=
  ∀ n, P950793077934502790.a n = A134490 n

/-- Found by the tactic `unfold_references`. -/
theorem P950793077934502790.correct : P950793077934502790.Spec := by
  intro n
  simp only [A134490, Nat.add_sub_cancel, A134490.P950793077934502790.a, A134490.P9053930390133445064.a, A000045, A000045.P11838749114346432762.a, A001911, A001911.P2299546665043418976.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134490

/-! ## A134490.P15341907655616105630

`A051111(5*n+3)`
-/

namespace A134490.P15341907655616105630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051111 (5 * n + 3)

end

end A134490.P15341907655616105630

namespace A134490

/-- `A051111(5*n+3)` -/
def P15341907655616105630.Spec : Prop :=
  ∀ n, P15341907655616105630.a n = A134490 n

end A134490

/-! ## A134490.P8776620840452845433

`record[∑[A051111(n+3)]]`
-/

namespace A134490.P8776620840452845433
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051111 (n + 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134490.P8776620840452845433

namespace A134490

/-- `record[∑[A051111(n+3)]]` -/
def P8776620840452845433.Spec : Prop :=
  ∀ n, P8776620840452845433.a n = A134490 n

end A134490

/-! ## A134490.P3204398504858671333

`A123231(5*(2*n+1))`
-/

namespace A134490.P3204398504858671333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123231 (5 * (2 * n + 1))

end

end A134490.P3204398504858671333

namespace A134490

/-- `A123231(5*(2*n+1))` -/
def P3204398504858671333.Spec : Prop :=
  ∀ n, P3204398504858671333.a n = A134490 n

end A134490

/-! ## A134490.P9071444154828949361

`A163227(5*(2*n+1))`
-/

namespace A134490.P9071444154828949361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163227 (5 * (2 * n + 1))

end

end A134490.P9071444154828949361

namespace A134490

/-- `A163227(5*(2*n+1))` -/
def P9071444154828949361.Spec : Prop :=
  ∀ n, P9071444154828949361.a n = A134490 n

end A134490

/-!
# A134491: a(n) = Fibonacci(5*n+4).

The programs for A134491, the canonical program `A134491.P8738435684546583345` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134491 has offset 0).

The definition of A134491 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(5*n+4)` (program `A134491.P8738435684546583345`, by `A134491.P8738435684546583345.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134491.P14359574040807093029

`ogf((3+x)/(1-11x-x^2))`
-/

namespace A134491.P14359574040807093029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 1] [1, -11, -1] n

end

end A134491.P14359574040807093029

namespace A134491

/-- `ogf((3+x)/(1-11x-x^2))` -/
def P14359574040807093029.Spec : Prop :=
  ∀ n, P14359574040807093029.a n = A134491 n

end A134491

/-! ## A134491.P8738435684546583345

`A000045(5*n+4)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134491

/-- `A000045(5*n+4)` -/
def P8738435684546583345.Spec : Prop :=
  ∀ n, P8738435684546583345.a n = A134491 n

theorem P8738435684546583345.correct : P8738435684546583345.Spec := by
  intro n
  simp only [A134491]

end A134491

/-! ## A134491.P7207111242212620169

`a(n-2)+11*a(n-1)` with `a(0)=3, a(1)=34`
-/

namespace A134491.P7207111242212620169
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 34] fun n a =>
  a (n - 2) + 11 * a (n - 1)

end

end A134491.P7207111242212620169

namespace A134491

/-- `a(n-2)+11*a(n-1)` -/
def P7207111242212620169.Spec : Prop :=
  ∀ n, (P7207111242212620169.a n : ℤ) = A134491 n

end A134491

/-! ## A134491.P14172421193199973050

`record[A138384(n)]`
-/

namespace A134491.P14172421193199973050
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138384 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134491.P14172421193199973050

namespace A134491

/-- `record[A138384(n)]` -/
def P14172421193199973050.Spec : Prop :=
  ∀ n, P14172421193199973050.a n = A134491 n

end A134491

/-! ## A134491.P15587365532568923817

`A020701(5*n)`
-/

namespace A134491.P15587365532568923817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020701 (5 * n)

end

end A134491.P15587365532568923817

namespace A134491

/-- `A020701(5*n)` -/
def P15587365532568923817.Spec : Prop :=
  ∀ n, P15587365532568923817.a n = A134491 n

end A134491

/-! ## A134491.P12863807378946078461

`A138384(5*n)`
-/

namespace A134491.P12863807378946078461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138384 (5 * n)

end

end A134491.P12863807378946078461

namespace A134491

/-- `A138384(5*n)` -/
def P12863807378946078461.Spec : Prop :=
  ∀ n, P12863807378946078461.a n = A134491 n

end A134491

/-! ## A134491.P2209330376287331917

`A212804(5*(n+1))`
-/

namespace A134491.P2209330376287331917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (5 * (n + 1))

end

end A134491.P2209330376287331917

namespace A134491

/-- `A212804(5*(n+1))` -/
def P2209330376287331917.Spec : Prop :=
  ∀ n, P2209330376287331917.a n = A134491 n

end A134491

/-! ## A134491.P18335783642066532757

`A324969(5*(n+1))`
-/

namespace A134491.P18335783642066532757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324969 (5 * (n + 1))

end

end A134491.P18335783642066532757

namespace A134491

/-- `A324969(5*(n+1))` -/
def P18335783642066532757.Spec : Prop :=
  ∀ n, P18335783642066532757.a n = A134491 n

end A134491

/-! ## A134491.P10521602200306471859

`A000071(5*n+4)+1`
-/

namespace A134491.P10521602200306471859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (5 * n + 4) + 1

end

end A134491.P10521602200306471859

namespace A134491

/-- `A000071(5*n+4)+1` -/
def P10521602200306471859.Spec : Prop :=
  ∀ n, P10521602200306471859.a n = A134491 n

/-- Found by the tactic `unfold_references`. -/
theorem P10521602200306471859.correct : P10521602200306471859.Spec := by
  intro n
  simp only [A134491, Nat.add_sub_cancel, A134491.P10521602200306471859.a, A134491.P8738435684546583345.a, A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134491

/-! ## A134491.P13540098369130438646

`A053602(5*(2*n+1))`
-/

namespace A134491.P13540098369130438646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (5 * (2 * n + 1))

end

end A134491.P13540098369130438646

namespace A134491

/-- `A053602(5*(2*n+1))` -/
def P13540098369130438646.Spec : Prop :=
  ∀ n, P13540098369130438646.a n = A134491 n

end A134491

/-!
# A134492: a(n) = Fibonacci(6*n).

The programs for A134492, the canonical program `A134492.P9785066329859326274` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134492 has offset 0).

The definition of A134492 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(6*n)` (program `A134492.P9785066329859326274`, by `A134492.P9785066329859326274.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134492.P948529998979121221

`ogf(8x/(1-18x+x^2))`
-/

namespace A134492.P948529998979121221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8] [1, -18, 1] n

end

end A134492.P948529998979121221

namespace A134492

/-- `ogf(8x/(1-18x+x^2))` -/
def P948529998979121221.Spec : Prop :=
  ∀ n, P948529998979121221.a n = A134492 n

end A134492

/-! ## A134492.P7105015658892908634

`18*a(n-1)-a(n-2)` with `a(0)=0, a(1)=8`
-/

namespace A134492.P7105015658892908634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 8] fun n a =>
  18 * a (n - 1) - a (n - 2)

end

end A134492.P7105015658892908634

namespace A134492

/-- `18*a(n-1)-a(n-2)` -/
def P7105015658892908634.Spec : Prop :=
  ∀ n, P7105015658892908634.a n = A134492 n

end A134492

/-! ## A134492.P9785066329859326274

`A000045(6*n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134492

/-- `A000045(6*n)` -/
def P9785066329859326274.Spec : Prop :=
  ∀ n, P9785066329859326274.a n = A134492 n

theorem P9785066329859326274.correct : P9785066329859326274.Spec := by
  intro n
  simp only [A134492]

end A134492

/-! ## A134492.P16318689252020897817

`8*A049660(n)`
-/

namespace A134492.P16318689252020897817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 * A049660 n

end

end A134492.P16318689252020897817

namespace A134492

/-- `8*A049660(n)` -/
def P16318689252020897817.Spec : Prop :=
  ∀ n, P16318689252020897817.a n = A134492 n

end A134492

/-! ## A134492.P9291968081303993364

`A014445(n)*A014448(n)`
-/

namespace A134492.P9291968081303993364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014445 n * A014448 n

end

end A134492.P9291968081303993364

namespace A134492

/-- `A014445(n)*A014448(n)` -/
def P9291968081303993364.Spec : Prop :=
  ∀ n, P9291968081303993364.a n = A134492 n

end A134492

/-! ## A134492.P15021581236375213976

`A014445(2*n)`
-/

namespace A134492.P15021581236375213976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014445 (2 * n)

end

end A134492.P15021581236375213976

namespace A134492

/-- `A014445(2*n)` -/
def P15021581236375213976.Spec : Prop :=
  ∀ n, P15021581236375213976.a n = A134492 n

/-- Found by the tactic `unfold_references`. -/
theorem P15021581236375213976.correct : P15021581236375213976.Spec := by
  intro n
  simp only [A134492, Nat.add_sub_cancel, A134492.P15021581236375213976.a, A134492.P9785066329859326274.a, A000045, A000045.P11838749114346432762.a, A014445, A014445.P8589215430509792563.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134492

/-! ## A134492.P3383982452801131221

`2*A060645(n)`
-/

namespace A134492.P3383982452801131221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A060645 n

end

end A134492.P3383982452801131221

namespace A134492

/-- `2*A060645(n)` -/
def P3383982452801131221.Spec : Prop :=
  ∀ n, P3383982452801131221.a n = A134492 n

end A134492

/-! ## A134492.P17714973999141901192

`A001906(3*n)`
-/

namespace A134492.P17714973999141901192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (3 * n)

end

end A134492.P17714973999141901192

namespace A134492

/-- `A001906(3*n)` -/
def P17714973999141901192.Spec : Prop :=
  ∀ n, P17714973999141901192.a n = A134492 n

end A134492

/-! ## A134492.P10826630326325792206

`A117647(4*n)`
-/

namespace A134492.P10826630326325792206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117647 (4 * n)

end

end A134492.P10826630326325792206

namespace A134492

/-- `A117647(4*n)` -/
def P10826630326325792206.Spec : Prop :=
  ∀ n, P10826630326325792206.a n = A134492 n

end A134492

/-! ## A134492.P8643048347419206717

`4*A207832(n)`
-/

namespace A134492.P8643048347419206717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A207832 n

end

end A134492.P8643048347419206717

namespace A134492

/-- `4*A207832(n)` -/
def P8643048347419206717.Spec : Prop :=
  ∀ n, P8643048347419206717.a n = A134492 n

end A134492

/-!
# A134493: a(n) = Fibonacci(6*n+1).

The programs for A134493, the canonical program `A134493.P12744140662788446072` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134493 has offset 0).

The definition of A134493 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(6*n+1)` (program `A134493.P12744140662788446072`, by `A134493.P12744140662788446072.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134493.P5766443081493421549

`ogf((1-5x)/(1-18x+x^2))`
-/

namespace A134493.P5766443081493421549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -18, 1] n

end

end A134493.P5766443081493421549

namespace A134493

/-- `ogf((1-5x)/(1-18x+x^2))` -/
def P5766443081493421549.Spec : Prop :=
  ∀ n, P5766443081493421549.a n = A134493 n

end A134493

/-! ## A134493.P8400874849077054690

`18*a(n-1)-a(n-2)` with `a(0)=1, a(1)=13`
-/

namespace A134493.P8400874849077054690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 13] fun n a =>
  18 * a (n - 1) - a (n - 2)

end

end A134493.P8400874849077054690

namespace A134493

/-- `18*a(n-1)-a(n-2)` -/
def P8400874849077054690.Spec : Prop :=
  ∀ n, P8400874849077054690.a n = A134493 n

end A134493

/-! ## A134493.P12744140662788446072

`A000045(6*n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134493

/-- `A000045(6*n+1)` -/
def P12744140662788446072.Spec : Prop :=
  ∀ n, P12744140662788446072.a n = A134493 n

theorem P12744140662788446072.correct : P12744140662788446072.Spec := by
  intro n
  simp only [A134493]

end A134493

/-! ## A134493.P7182630184675015782

`A060645(n)+A023039(n)`
-/

namespace A134493.P7182630184675015782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060645 n + A023039 n

end

end A134493.P7182630184675015782

namespace A134493

/-- `A060645(n)+A023039(n)` -/
def P7182630184675015782.Spec : Prop :=
  ∀ n, P7182630184675015782.a n = A134493 n

end A134493

/-! ## A134493.P8735152584934310312

`A049660(n+1)-5*A049660(n)`
-/

namespace A134493.P8735152584934310312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049660 (n + 1) - 5 * A049660 n

end

end A134493.P8735152584934310312

namespace A134493

/-- `A049660(n+1)-5*A049660(n)` -/
def P8735152584934310312.Spec : Prop :=
  ∀ n, P8735152584934310312.a n = A134493 n

end A134493

/-! ## A134493.P5906687418527008766

`A033887(2*n)`
-/

namespace A134493.P5906687418527008766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033887 (2 * n)

end

end A134493.P5906687418527008766

namespace A134493

/-- `A033887(2*n)` -/
def P5906687418527008766.Spec : Prop :=
  ∀ n, P5906687418527008766.a n = A134493 n

/-- Found by the tactic `unfold_references`. -/
theorem P5906687418527008766.correct : P5906687418527008766.Spec := by
  intro n
  simp only [A134493, Nat.add_sub_cancel, A134493.P5906687418527008766.a, A134493.P12744140662788446072.a, A000045, A000045.P11838749114346432762.a, A033887, A033887.P8258866833648781459.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134493

/-! ## A134493.P6058611418329973396

`A122367(3*n)`
-/

namespace A134493.P6058611418329973396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122367 (3 * n)

end

end A134493.P6058611418329973396

namespace A134493

/-- `A122367(3*n)` -/
def P6058611418329973396.Spec : Prop :=
  ∀ n, P6058611418329973396.a n = A134493 n

end A134493

/-! ## A134493.P10380691813424655956

`A179134(3*n)`
-/

namespace A134493.P10380691813424655956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179134 (3 * n)

end

end A134493.P10380691813424655956

namespace A134493

/-- `A179134(3*n)` -/
def P10380691813424655956.Spec : Prop :=
  ∀ n, P10380691813424655956.a n = A134493 n

end A134493

/-! ## A134493.P17286359886395779526

`A014437(4*n)`
-/

namespace A134493.P17286359886395779526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014437 (4 * n)

end

end A134493.P17286359886395779526

namespace A134493

/-- `A014437(4*n)` -/
def P17286359886395779526.Spec : Prop :=
  ∀ n, P17286359886395779526.a n = A134493 n

end A134493

/-! ## A134493.P6874767255069557400

`A094967(6*n)`
-/

namespace A134493.P6874767255069557400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094967 (6 * n)

end

end A134493.P6874767255069557400

namespace A134493

/-- `A094967(6*n)` -/
def P6874767255069557400.Spec : Prop :=
  ∀ n, P6874767255069557400.a n = A134493 n

end A134493

/-!
# A134494: a(n) = Fibonacci(6n+2).

The programs for A134494, the canonical program `A134494.P8699922159910272992` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134494 has offset 0).

The definition of A134494 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(6*n+2)` (program `A134494.P8699922159910272992`, by `A134494.P8699922159910272992.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134494.P9448643265308391395

`ogf((1+3x)/(1-18x+x^2))`
-/

namespace A134494.P9448643265308391395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -18, 1] n

end

end A134494.P9448643265308391395

namespace A134494

/-- `ogf((1+3x)/(1-18x+x^2))` -/
def P9448643265308391395.Spec : Prop :=
  ∀ n, P9448643265308391395.a n = A134494 n

end A134494

/-! ## A134494.P8699922159910272992

`A000045(6*n+2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134494

/-- `A000045(6*n+2)` -/
def P8699922159910272992.Spec : Prop :=
  ∀ n, P8699922159910272992.a n = A134494 n

theorem P8699922159910272992.correct : P8699922159910272992.Spec := by
  intro n
  simp only [A134494]

end A134494

/-! ## A134494.P10193979830447480544

`3*A049660(n)+A049660(n+1)`
-/

namespace A134494.P10193979830447480544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A049660 n + A049660 (n + 1)

end

end A134494.P10193979830447480544

namespace A134494

/-- `3*A049660(n)+A049660(n+1)` -/
def P10193979830447480544.Spec : Prop :=
  ∀ n, P10193979830447480544.a n = A134494 n

end A134494

/-! ## A134494.P4498316334586242910

`record[floor(-(ϕ^3*a(n-1)))]` with `a(0)=1`
-/

namespace A134494.P4498316334586242910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊-(Real.goldenRatio ^ 3 * (f1 (n - 1) : ℝ))⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134494.P4498316334586242910

namespace A134494

/-- `record[floor(-(ϕ^3*a(n-1)))]` -/
def P4498316334586242910.Spec : Prop :=
  ∀ n, P4498316334586242910.a n = A134494 n

end A134494

/-! ## A134494.P15655109028399819071

`18*a(n-1)-a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A134494.P15655109028399819071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 21] fun n a =>
  18 * a (n - 1) - a (n - 2)

end

end A134494.P15655109028399819071

namespace A134494

/-- `18*a(n-1)-a(n-2)` -/
def P15655109028399819071.Spec : Prop :=
  ∀ n, P15655109028399819071.a n = A134494 n

end A134494

/-! ## A134494.P16759521911500356926

`record[A099843(n)]`
-/

namespace A134494.P16759521911500356926
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134494.P16759521911500356926

namespace A134494

/-- `record[A099843(n)]` -/
def P16759521911500356926.Spec : Prop :=
  ∀ n, P16759521911500356926.a n = A134494 n

end A134494

/-! ## A134494.P1924366162808558134

`A099843(2*n)`
-/

namespace A134494.P1924366162808558134
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099843 (2 * n)

end

end A134494.P1924366162808558134

namespace A134494

/-- `A099843(2*n)` -/
def P1924366162808558134.Spec : Prop :=
  ∀ n, P1924366162808558134.a n = A134494 n

end A134494

/-! ## A134494.P15006027610118820884

`A052952(6*n)`
-/

namespace A134494.P15006027610118820884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052952 (6 * n)

end

end A134494.P15006027610118820884

namespace A134494

/-- `A052952(6*n)` -/
def P15006027610118820884.Spec : Prop :=
  ∀ n, P15006027610118820884.a n = A134494 n

end A134494

/-! ## A134494.P5178919164455106380

`A109794(6*n)`
-/

namespace A134494.P5178919164455106380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109794 (6 * n)

end

end A134494.P5178919164455106380

namespace A134494

/-- `A109794(6*n)` -/
def P5178919164455106380.Spec : Prop :=
  ∀ n, P5178919164455106380.a n = A134494 n

end A134494

/-! ## A134494.P16654404650098265202

`A147600(6*n)`
-/

namespace A134494.P16654404650098265202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147600 (6 * n)

end

end A134494.P16654404650098265202

namespace A134494

/-- `A147600(6*n)` -/
def P16654404650098265202.Spec : Prop :=
  ∀ n, P16654404650098265202.a n = A134494 n

end A134494

/-!
# A134495: a(n) = Fibonacci(6n + 3).

The programs for A134495, the canonical program `A134495.P3055831655208613531` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134495 has offset 0).

The definition of A134495 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(6*n+3)` (program `A134495.P3055831655208613531`, by `A134495.P3055831655208613531.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134495.P13636183869174097630

`ogf((2-2x)/(1-18x+x^2))`
-/

namespace A134495.P13636183869174097630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -2] [1, -18, 1] n

end

end A134495.P13636183869174097630

namespace A134495

/-- `ogf((2-2x)/(1-18x+x^2))` -/
def P13636183869174097630.Spec : Prop :=
  ∀ n, P13636183869174097630.a n = A134495 n

end A134495

/-! ## A134495.P18293174624368307397

`2*A007805(n)`
-/

namespace A134495.P18293174624368307397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007805 n

end

end A134495.P18293174624368307397

namespace A134495

/-- `2*A007805(n)` -/
def P18293174624368307397.Spec : Prop :=
  ∀ n, P18293174624368307397.a n = A134495 n

end A134495

/-! ## A134495.P3055831655208613531

`A000045(6*n+3)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134495

/-- `A000045(6*n+3)` -/
def P3055831655208613531.Spec : Prop :=
  ∀ n, P3055831655208613531.a n = A134495 n

theorem P3055831655208613531.correct : P3055831655208613531.Spec := by
  intro n
  simp only [A134495]

end A134495

/-! ## A134495.P13169488294941805085

`record[T(n-2,k)-2*2*T(n-1,k)]` with `a(0)=2`
-/

namespace A134495.P13169488294941805085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  SequenceMachineLib.triUp2 f1 n - 2 * (2 * SequenceMachineLib.triUp f1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A134495.P13169488294941805085

namespace A134495

/-- `record[T(n-2,k)-2*2*T(n-1,k)]` -/
def P13169488294941805085.Spec : Prop :=
  ∀ n, P13169488294941805085.a n = A134495 n

end A134495

/-! ## A134495.P13545181850086636954

`18*a(n-1)-a(n-2)` with `a(0)=2, a(1)=34`
-/

namespace A134495.P13545181850086636954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 34] fun n a =>
  18 * a (n - 1) - a (n - 2)

end

end A134495.P13545181850086636954

namespace A134495

/-- `18*a(n-1)-a(n-2)` -/
def P13545181850086636954.Spec : Prop :=
  ∀ n, P13545181850086636954.a n = A134495 n

end A134495

/-! ## A134495.P2025717745040209796

`Δ[A207832(n)]`
-/

namespace A134495.P2025717745040209796
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207832 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134495.P2025717745040209796

namespace A134495

/-- `Δ[A207832(n)]` -/
def P2025717745040209796.Spec : Prop :=
  ∀ n, P2025717745040209796.a n = A134495 n

end A134495

/-! ## A134495.P13294257341219660496

`A076684(n)+1`
-/

namespace A134495.P13294257341219660496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076684 n + 1

end

end A134495.P13294257341219660496

namespace A134495

/-- `A076684(n)+1` -/
def P13294257341219660496.Spec : Prop :=
  ∀ n, P13294257341219660496.a n = A134495 n

/-- Found by the tactic `unfold_references`. -/
theorem P13294257341219660496.correct : P13294257341219660496.Spec := by
  intro n
  simp only [A134495, Nat.add_sub_cancel, A134495.P13294257341219660496.a, A134495.P3055831655208613531.a, A000045, A000045.P11838749114346432762.a, A076684, A076684.P7035979636447743545.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134495

/-! ## A134495.P812167833166477124

`A048575(3*n)`
-/

namespace A134495.P812167833166477124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048575 (3 * n)

end

end A134495.P812167833166477124

namespace A134495

/-- `A048575(3*n)` -/
def P812167833166477124.Spec : Prop :=
  ∀ n, P812167833166477124.a n = A134495 n

end A134495

/-! ## A134495.P6071182503006109659

`A020695(6*n)`
-/

namespace A134495.P6071182503006109659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020695 (6 * n)

end

end A134495.P6071182503006109659

namespace A134495

/-- `A020695(6*n)` -/
def P6071182503006109659.Spec : Prop :=
  ∀ n, P6071182503006109659.a n = A134495 n

end A134495

/-! ## A134495.P2717778114600457042

`A014445(Δ[n²])`
-/

namespace A134495.P2717778114600457042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014445 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A134495.P2717778114600457042

namespace A134495

/-- `A014445(Δ[n²])` -/
def P2717778114600457042.Spec : Prop :=
  ∀ n, P2717778114600457042.a n = A134495 n

end A134495

/-!
# A134496: Numbers that are not lunar pseudoprimes.

The programs for A134496, there is no canonical definition to state claims against.
-/

/-! ## A134496.P3357666576001394681

`1+a(n-1)` with `a(0)=100, a(1)=110`
-/

namespace A134496.P3357666576001394681
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [100, 110] fun n a =>
  1 + a (n - 1)

end

end A134496.P3357666576001394681

/-!
# A134497: a(n) = Fibonacci(6n+5).

The programs for A134497, the canonical program `A134497.P7493723232084121863` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134497 has offset 0).

The definition of A134497 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(6*n+5)` (program `A134497.P7493723232084121863`, by `A134497.P7493723232084121863.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134497.P218010035577979898

`ogf((5-x)/(1-18x+x^2))`
-/

namespace A134497.P218010035577979898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -1] [1, -18, 1] n

end

end A134497.P218010035577979898

namespace A134497

/-- `ogf((5-x)/(1-18x+x^2))` -/
def P218010035577979898.Spec : Prop :=
  ∀ n, P218010035577979898.a n = A134497 n

end A134497

/-! ## A134497.P7493723232084121863

`A000045(6*n+5)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134497

/-- `A000045(6*n+5)` -/
def P7493723232084121863.Spec : Prop :=
  ∀ n, P7493723232084121863.a n = A134497 n

theorem P7493723232084121863.correct : P7493723232084121863.Spec := by
  intro n
  simp only [A134497]

end A134497

/-! ## A134497.P9434961225481244365

`5*A049660(n+1)-A049660(n)`
-/

namespace A134497.P9434961225481244365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A049660 (n + 1) - A049660 n

end

end A134497.P9434961225481244365

namespace A134497

/-- `5*A049660(n+1)-A049660(n)` -/
def P9434961225481244365.Spec : Prop :=
  ∀ n, P9434961225481244365.a n = A134497 n

end A134497

/-! ## A134497.P12050988021369208723

`floor(ϕ^6*a(n-1))` with `a(0)=5`
-/

namespace A134497.P12050988021369208723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  ⌊Real.goldenRatio ^ 6 * (a (n - 1) : ℝ)⌋

end

end A134497.P12050988021369208723

namespace A134497

/-- `floor(ϕ^6*a(n-1))` -/
def P12050988021369208723.Spec : Prop :=
  ∀ n, P12050988021369208723.a n = A134497 n

end A134497

/-! ## A134497.P16588240400510441857

`18*a(n-1)-a(n-2)` with `a(0)=5, a(1)=89`
-/

namespace A134497.P16588240400510441857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5, 89] fun n a =>
  18 * a (n - 1) - a (n - 2)

end

end A134497.P16588240400510441857

namespace A134497

/-- `18*a(n-1)-a(n-2)` -/
def P16588240400510441857.Spec : Prop :=
  ∀ n, P16588240400510441857.a n = A134497 n

end A134497

/-! ## A134497.P4427090196104899390

`Δ[A049662(n)]`
-/

namespace A134497.P4427090196104899390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049662 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134497.P4427090196104899390

namespace A134497

/-- `Δ[A049662(n)]` -/
def P4427090196104899390.Spec : Prop :=
  ∀ n, P4427090196104899390.a n = A134497 n

end A134497

/-! ## A134497.P11269775756251319954

`A020712(6*n)`
-/

namespace A134497.P11269775756251319954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020712 (6 * n)

end

end A134497.P11269775756251319954

namespace A134497

/-- `A020712(6*n)` -/
def P11269775756251319954.Spec : Prop :=
  ∀ n, P11269775756251319954.a n = A134497 n

end A134497

/-! ## A134497.P17567202796234714917

`Δ[A049652(2*n)]`
-/

namespace A134497.P17567202796234714917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049652 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134497.P17567202796234714917

namespace A134497

/-- `Δ[A049652(2*n)]` -/
def P17567202796234714917.Spec : Prop :=
  ∀ n, P17567202796234714917.a n = A134497 n

end A134497

/-! ## A134497.P14993719268788328969

`Δ[A182890(3*n)]`
-/

namespace A134497.P14993719268788328969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182890 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A134497.P14993719268788328969

namespace A134497

/-- `Δ[A182890(3*n)]` -/
def P14993719268788328969.Spec : Prop :=
  ∀ n, P14993719268788328969.a n = A134497 n

end A134497

/-! ## A134497.P9701922400866344476

`A015448(2*(n+1))`
-/

namespace A134497.P9701922400866344476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015448 (2 * (n + 1))

end

end A134497.P9701922400866344476

namespace A134497

/-- `A015448(2*(n+1))` -/
def P9701922400866344476.Spec : Prop :=
  ∀ n, P9701922400866344476.a n = A134497 n

end A134497

/-!
# A134498: a(n) = Fibonacci(7n).

The programs for A134498, the canonical program `A134498.P6615920524067471255` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134498 has offset 0).

The definition of A134498 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(7*n)` (program `A134498.P6615920524067471255`, by `A134498.P6615920524067471255.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134498.P8896112813646254478

`ogf(13x/(1-29x-x^2))`
-/

namespace A134498.P8896112813646254478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 13] [1, -29, -1] n

end

end A134498.P8896112813646254478

namespace A134498

/-- `ogf(13x/(1-29x-x^2))` -/
def P8896112813646254478.Spec : Prop :=
  ∀ n, P8896112813646254478.a n = A134498 n

end A134498

/-! ## A134498.P6615920524067471255

`A000045(7*n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134498

/-- `A000045(7*n)` -/
def P6615920524067471255.Spec : Prop :=
  ∀ n, P6615920524067471255.a n = A134498 n

theorem P6615920524067471255.correct : P6615920524067471255.Spec := by
  intro n
  simp only [A134498]

end A134498

/-! ## A134498.P7666158850166276348

`13*A049667(n)`
-/

namespace A134498.P7666158850166276348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  13 * A049667 n

end

end A134498.P7666158850166276348

namespace A134498

/-- `13*A049667(n)` -/
def P7666158850166276348.Spec : Prop :=
  ∀ n, P7666158850166276348.a n = A134498 n

end A134498

/-! ## A134498.P30845625957343726

`a(n-2)+29*a(n-1)` with `a(0)=0, a(1)=13`
-/

namespace A134498.P30845625957343726
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 13] fun n a =>
  a (n - 2) + 29 * a (n - 1)

end

end A134498.P30845625957343726

namespace A134498

/-- `a(n-2)+29*a(n-1)` -/
def P30845625957343726.Spec : Prop :=
  ∀ n, (P30845625957343726.a n : ℤ) = A134498 n

end A134498

/-! ## A134498.P8646053170476265828

`A053602(14*n)`
-/

namespace A134498.P8646053170476265828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053602 (14 * n)

end

end A134498.P8646053170476265828

namespace A134498

/-- `A053602(14*n)` -/
def P8646053170476265828.Spec : Prop :=
  ∀ n, P8646053170476265828.a n = A134498 n

end A134498

/-! ## A134498.P1205560862943801573

`A103609(14*n)`
-/

namespace A134498.P1205560862943801573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (14 * n)

end

end A134498.P1205560862943801573

namespace A134498

/-- `A103609(14*n)` -/
def P1205560862943801573.Spec : Prop :=
  ∀ n, P1205560862943801573.a n = A134498 n

end A134498

/-! ## A134498.P10931605611853134021

`A302126(14*n)`
-/

namespace A134498.P10931605611853134021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302126 (14 * n)

end

end A134498.P10931605611853134021

namespace A134498

/-- `A302126(14*n)` -/
def P10931605611853134021.Spec : Prop :=
  ∀ n, P10931605611853134021.a n = A134498 n

end A134498

/-! ## A134498.P6235481896032411092

`A212804(7*n+1)`
-/

namespace A134498.P6235481896032411092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (7 * n + 1)

end

end A134498.P6235481896032411092

namespace A134498

/-- `A212804(7*n+1)` -/
def P6235481896032411092.Spec : Prop :=
  ∀ n, P6235481896032411092.a n = A134498 n

end A134498

/-! ## A134498.P14133800251608553277

`A001611(7*n)-1`
-/

namespace A134498.P14133800251608553277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (7 * n) - 1

end

end A134498.P14133800251608553277

namespace A134498

/-- `A001611(7*n)-1` -/
def P14133800251608553277.Spec : Prop :=
  ∀ n, P14133800251608553277.a n = A134498 n

/-- Found by the tactic `unfold_references`. -/
theorem P14133800251608553277.correct : P14133800251608553277.Spec := by
  intro n
  simp only [A134498, Nat.add_sub_cancel, A134498.P14133800251608553277.a, A134498.P6615920524067471255.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134498

/-! ## A134498.P5569836751833199031

`A157727(7*n)-4`
-/

namespace A134498.P5569836751833199031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157727 (7 * n) - 4

end

end A134498.P5569836751833199031

namespace A134498

/-- `A157727(7*n)-4` -/
def P5569836751833199031.Spec : Prop :=
  ∀ n, P5569836751833199031.a n = A134498 n

/-- Found by the tactic `unfold_references`. -/
theorem P5569836751833199031.correct : P5569836751833199031.Spec := by
  intro n
  simp only [A134498, Nat.add_sub_cancel, A134498.P5569836751833199031.a, A134498.P6615920524067471255.a, A000045, A000045.P11838749114346432762.a, A157727, A157727.P751779701380853510.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134498

/-!
# A134499: a(n) = Fibonacci(7*n+1).

The programs for A134499, the canonical program `A134499.P5927508404716790329` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A134499 has offset 0).

The definition of A134499 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000045(7*n+1)` (program `A134499.P5927508404716790329`, by `A134499.P5927508404716790329.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A134499.P4595222869612845771

`ogf((1-8x)/(1-29x-x^2))`
-/

namespace A134499.P4595222869612845771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -8] [1, -29, -1] n

end

end A134499.P4595222869612845771

namespace A134499

/-- `ogf((1-8x)/(1-29x-x^2))` -/
def P4595222869612845771.Spec : Prop :=
  ∀ n, P4595222869612845771.a n = A134499 n

end A134499

/-! ## A134499.P5927508404716790329

`A000045(7*n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A134499

/-- `A000045(7*n+1)` -/
def P5927508404716790329.Spec : Prop :=
  ∀ n, P5927508404716790329.a n = A134499 n

theorem P5927508404716790329.correct : P5927508404716790329.Spec := by
  intro n
  simp only [A134499]

end A134499

/-! ## A134499.P7736505321831046791

`29*a(n-1)+a(n-2)` with `a(0)=1, a(1)=21`
-/

namespace A134499.P7736505321831046791
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 21] fun n a =>
  29 * a (n - 1) + a (n - 2)

end

end A134499.P7736505321831046791

namespace A134499

/-- `29*a(n-1)+a(n-2)` -/
def P7736505321831046791.Spec : Prop :=
  ∀ n, (P7736505321831046791.a n : ℤ) = A134499 n

end A134499

/-! ## A134499.P13690250928472242547

`A079977(14*n)`
-/

namespace A134499.P13690250928472242547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079977 (14 * n)

end

end A134499.P13690250928472242547

namespace A134499

/-- `A079977(14*n)` -/
def P13690250928472242547.Spec : Prop :=
  ∀ n, P13690250928472242547.a n = A134499 n

end A134499

/-! ## A134499.P11094335431856130083

`A212804(2+7*n)`
-/

namespace A134499.P11094335431856130083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 (2 + 7 * n)

end

end A134499.P11094335431856130083

namespace A134499

/-- `A212804(2+7*n)` -/
def P11094335431856130083.Spec : Prop :=
  ∀ n, P11094335431856130083.a n = A134499 n

end A134499

/-! ## A134499.P16626384569798971756

`A001611(7*n+1)-1`
-/

namespace A134499.P16626384569798971756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (7 * n + 1) - 1

end

end A134499.P16626384569798971756

namespace A134499

/-- `A001611(7*n+1)-1` -/
def P16626384569798971756.Spec : Prop :=
  ∀ n, P16626384569798971756.a n = A134499 n

/-- Found by the tactic `unfold_references`. -/
theorem P16626384569798971756.correct : P16626384569798971756.Spec := by
  intro n
  simp only [A134499, Nat.add_sub_cancel, A134499.P16626384569798971756.a, A134499.P5927508404716790329.a, A000045, A000045.P11838749114346432762.a, A001611, A001611.P16593652898942925329.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A134499

/-! ## A134499.P2780389692692843660

`A000071(6*n+1+n)+1`
-/

namespace A134499.P2780389692692843660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (6 * n + 1 + n) + 1

end

end A134499.P2780389692692843660

namespace A134499

/-- `A000071(6*n+1+n)+1` -/
def P2780389692692843660.Spec : Prop :=
  ∀ n, P2780389692692843660.a n = A134499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2780389692692843660.correct : P2780389692692843660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A134499] [A134499.P2780389692692843660.a, A134499.P5927508404716790329.a] [A000045, A000045.P11838749114346432762.a, A000071, A000071.P17543778731970887199.a]

end A134499

/-! ## A134499.P3041129684759253930

`A097575(A135628(n))`
-/

namespace A134499.P3041129684759253930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097575 (A135628 n).toNat

end

end A134499.P3041129684759253930

namespace A134499

/-- `A097575(A135628(n))` -/
def P3041129684759253930.Spec : Prop :=
  ∀ n, P3041129684759253930.a n = A134499 n

end A134499

/-! ## A134499.P8696588924838464451

`A123231(A131877(n))`
-/

namespace A134499.P8696588924838464451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123231 (A131877 n).toNat

end

end A134499.P8696588924838464451

namespace A134499

/-- `A123231(A131877(n))` -/
def P8696588924838464451.Spec : Prop :=
  ∀ n, P8696588924838464451.a n = A134499 n

end A134499

