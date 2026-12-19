import SequenceMachineLib.Basic
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C004
import Seq.B000.C005
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C020
import Seq.B000.C032
import Seq.B000.C038
import Seq.B000.C045
import Seq.B001.C000
import Seq.B001.C007
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B003.C001
import Seq.B003.C003
import Seq.B005.C000
import Seq.B007.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C009
import Seq.Opaque.C013
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C023
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A042601: Denominators of continued fraction convergents to sqrt(829).

The programs for A042601, there is no canonical definition to state claims against.
-/

/-! ## A042601.P5127671634528279790

`A376589(round(2^(n-1)))+A237420(n)`
-/

namespace A042601.P5127671634528279790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376589 (SequenceMachineLib.roundAway ((2 : ℚ) ^ ((n : ℤ) - 1 : ℤ))).toNat + A237420 n

end

end A042601.P5127671634528279790

/-!
# A042603: Denominators of continued fraction convergents to sqrt(830).

The programs for A042603, there is no canonical definition to state claims against.
-/

/-! ## A042603.P9842741170376486749

`1+A022333(A163632(n+1))*n`
-/

namespace A042603.P9842741170376486749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A022333 (A163632 (n + 1)).toNat * (n : ℤ)

end

end A042603.P9842741170376486749

/-!
# A042609: Denominators of continued fraction convergents to sqrt(833).

The programs for A042609, there is no canonical definition to state claims against.
-/

/-! ## A042609.P7553720188615185183

`A253553(∑{p}[A086690(n+1), #])`
-/

namespace A042609.P7553720188615185183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253553 (∑ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A042609.P7553720188615185183

/-!
# A042621: Denominators of continued fraction convergents to sqrt(839).

The programs for A042621, there is no canonical definition to state claims against.
-/

/-! ## A042621.P14314135435847424947

`A140106(A042623(n))+1`
-/

namespace A042621.P14314135435847424947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A042623 n).toNat + 1

end

end A042621.P14314135435847424947

/-!
# A042622: Numerators of continued fraction convergents to sqrt(840).

The programs for A042622, the canonical program `A042622.P2926675233705836400` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042622 has offset 0).

The definition of A042622 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042622.P2926675233705836400

`ogf((28+29x+28x^2-x^3)/(1-58x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042622

/-- `ogf((28+29x+28x^2-x^3)/(1-58x^2+x^4))` -/
def P2926675233705836400.Spec : Prop :=
  ∀ n, P2926675233705836400.a n = A042622 n

theorem P2926675233705836400.correct : P2926675233705836400.Spec := by
  intro n
  simp only [A042622]

end A042622

/-! ## A042622.P13867179030365094053

`gcd(2, n)*A041390(n)`
-/

namespace A042622.P13867179030365094053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A041390 n

end

end A042622.P13867179030365094053

namespace A042622

/-- `gcd(2, n)*A041390(n)` -/
def P13867179030365094053.Spec : Prop :=
  ∀ n, P13867179030365094053.a n = A042622 n

end A042622

/-! ## A042622.P13010571582255248538

`A000034(1+n)*A041390(n)`
-/

namespace A042622.P13010571582255248538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041390 n

end

end A042622.P13010571582255248538

namespace A042622

/-- `A000034(1+n)*A041390(n)` -/
def P13010571582255248538.Spec : Prop :=
  ∀ n, P13010571582255248538.a n = A042622 n

end A042622

/-! ## A042622.P13031991701407253892

`A040001(n+2)*A041390(n)`
-/

namespace A042622.P13031991701407253892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 2) * A041390 n

end

end A042622.P13031991701407253892

namespace A042622

/-- `A040001(n+2)*A041390(n)` -/
def P13031991701407253892.Spec : Prop :=
  ∀ n, P13031991701407253892.a n = A042622 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13031991701407253892.correct : P13031991701407253892.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042622] [A042622.P13031991701407253892.a, A042622.P2926675233705836400.a] [A040001, A040001.P3736219326973752799.a, A041390, A041390.P14597309652807190251.a]

end A042622

/-! ## A042622.P6458679527964403208

`A041390(n)*A134451(n+2)`
-/

namespace A042622.P6458679527964403208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041390 n * A134451 (n + 2)

end

end A042622.P6458679527964403208

namespace A042622

/-- `A041390(n)*A134451(n+2)` -/
def P6458679527964403208.Spec : Prop :=
  ∀ n, P6458679527964403208.a n = A042622 n

end A042622

/-! ## A042622.P13796774895277980954

`2/A000034(n)*A041390(n)`
-/

namespace A042622.P13796774895277980954
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041390 n : ℚ)

end

end A042622.P13796774895277980954

namespace A042622

/-- `2/A000034(n)*A041390(n)` -/
def P13796774895277980954.Spec : Prop :=
  ∀ n, P13796774895277980954.a n = (A042622 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13796774895277980954.correct : P13796774895277980954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042622] [A042622.P13796774895277980954.a, A042622.P2926675233705836400.a] [A000034, A000034.P10773112074177680709.a, A041390, A041390.P14597309652807190251.a]

end A042622

/-!
# A042623: Denominators of continued fraction convergents to sqrt(840).

The programs for A042623, the canonical program `A042623.P13242127576270006831` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042623 has offset 0).

The definition of A042623 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042623.P13242127576270006831

`ogf((1+x-x^2)/(1-58x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042623

/-- `ogf((1+x-x^2)/(1-58x^2+x^4))` -/
def P13242127576270006831.Spec : Prop :=
  ∀ n, P13242127576270006831.a n = A042623 n

theorem P13242127576270006831.correct : P13242127576270006831.Spec := by
  intro n
  simp only [A042623]

end A042623

/-! ## A042623.P2908136322028648864

`A041391(n)/(n%2+1)`
-/

namespace A042623.P2908136322028648864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041391 n : ℚ) / ((n % 2 + 1 : ℕ) : ℚ)

end

end A042623.P2908136322028648864

namespace A042623

/-- `A041391(n)/(n%2+1)` -/
def P2908136322028648864.Spec : Prop :=
  ∀ n, P2908136322028648864.a n = (A042623 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2908136322028648864.correct : P2908136322028648864.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042623] [A042623.P2908136322028648864.a, A042623.P13242127576270006831.a] [A041391, A041391.P10586969447159010185.a]

end A042623

/-! ## A042623.P824600218856737031

`A041391(n)/A000034(n)`
-/

namespace A042623.P824600218856737031
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041391 n : ℚ) / (A000034 n : ℚ)

end

end A042623.P824600218856737031

namespace A042623

/-- `A041391(n)/A000034(n)` -/
def P824600218856737031.Spec : Prop :=
  ∀ n, P824600218856737031.a n = (A042623 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P824600218856737031.correct : P824600218856737031.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042623] [A042623.P824600218856737031.a, A042623.P13242127576270006831.a] [A000034, A000034.P10773112074177680709.a, A041391, A041391.P10586969447159010185.a]

end A042623

/-! ## A042623.P17202901212011598224

`A041391(n)/A134451(n+1)`
-/

namespace A042623.P17202901212011598224
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041391 n : ℚ) / (A134451 (n + 1) : ℚ)

end

end A042623.P17202901212011598224

namespace A042623

/-- `A041391(n)/A134451(n+1)` -/
def P17202901212011598224.Spec : Prop :=
  ∀ n, P17202901212011598224.a n = (A042623 n : ℚ)

end A042623

/-! ## A042623.P2211290699908574164

`A041391(n)/Δ[A001651(n+1)]`
-/

namespace A042623.P2211290699908574164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001651 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041391 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042623.P2211290699908574164

namespace A042623

/-- `A041391(n)/Δ[A001651(n+1)]` -/
def P2211290699908574164.Spec : Prop :=
  ∀ n, P2211290699908574164.a n = (A042623 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P2211290699908574164.correct : P2211290699908574164.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042623] [A042623.P2211290699908574164.f1, A042623.P2211290699908574164.a, A042623.P13242127576270006831.a] [A001651, A001651.P13723075172717705446.a, A041391, A041391.P10586969447159010185.a]

end A042623

/-! ## A042623.P7780810029620963134

`A041391(n)/A003324(A189834(n))`
-/

namespace A042623.P7780810029620963134
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041391 n : ℚ) / (A003324 (A189834 n).toNat : ℚ)

end

end A042623.P7780810029620963134

namespace A042623

/-- `A041391(n)/A003324(A189834(n))` -/
def P7780810029620963134.Spec : Prop :=
  ∀ n, P7780810029620963134.a n = (A042623 n : ℚ)

end A042623

/-!
# A042624: Numerators of continued fraction convergents to sqrt(842).

The programs for A042624, the canonical program `A042624.P10837211363243708127` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042624 has offset 0).

The definition of A042624 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042624.P10837211363243708127

`ogf((29+x)/(1-58x-x^2))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042624

/-- `ogf((29+x)/(1-58x-x^2))` -/
def P10837211363243708127.Spec : Prop :=
  ∀ n, P10837211363243708127.a n = A042624 n

theorem P10837211363243708127.correct : P10837211363243708127.Spec := by
  intro n
  simp only [A042624]

end A042624

/-!
# A042625: Denominators of continued fraction convergents to sqrt(842).

The programs for A042625, the canonical program `A042625.P5308660141614182645` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042625 has offset 0).

The definition of A042625 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042625.P7962533711746480650

`ogf(1/(1-58x-x^2))`
-/

namespace A042625.P7962533711746480650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -58, -1] n

end

end A042625.P7962533711746480650

namespace A042625

/-- `ogf(1/(1-58x-x^2))` -/
def P7962533711746480650.Spec : Prop :=
  ∀ n, P7962533711746480650.a n = A042625 n

/-- Found by the tactic `generating_function`. -/
theorem P7962533711746480650.correct : P7962533711746480650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042625, Nat.add_sub_cancel, A042625.P7962533711746480650.a, A042625.P5308660141614182645.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042625

/-! ## A042625.P5308660141614182645

`58*a(n-1)+a(n-2)` with `a(0)=1, a(1)=58`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042625

/-- `58*a(n-1)+a(n-2)` -/
def P5308660141614182645.Spec : Prop :=
  ∀ n, (P5308660141614182645.a n : ℤ) = A042625 n

theorem P5308660141614182645.correct : P5308660141614182645.Spec := by
  intro n
  simp only [A042625]

end A042625

/-! ## A042625.P5593777586641703087

`xor(1, a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=58`
-/

namespace A042625.P5593777586641703087
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 58] fun n a =>
  (Int.xor 1 (SequenceMachineLib.roundAway (a (n - 1) ^ 2)) : ℚ) / a (n - 2)

end

end A042625.P5593777586641703087

namespace A042625

/-- `xor(1, a(n-1)²)/a(n-2)` -/
def P5593777586641703087.Spec : Prop :=
  ∀ n, P5593777586641703087.a n = (A042625 n : ℚ)

end A042625

/-! ## A042625.P3791637483139092902

`floor((a(n-1)²+1)/a(n-2))` with `a(0)=1, a(1)=58`
-/

namespace A042625.P3791637483139092902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 58] fun n a =>
  ⌊(a (n - 1) ^ 2 + 1 : ℚ) / (a (n - 2) : ℚ)⌋

end

end A042625.P3791637483139092902

namespace A042625

/-- `floor((a(n-1)²+1)/a(n-2))` -/
def P3791637483139092902.Spec : Prop :=
  ∀ n, P3791637483139092902.a n = A042625 n

end A042625

/-!
# A042633: Denominators of continued fraction convergents to sqrt(846).

The programs for A042633, there is no canonical definition to state claims against.
-/

/-! ## A042633.P2885423762543079861

`∩[A022101(n), A337138(n+1)]`
-/

namespace A042633.P2885423762543079861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337138 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A042633.P2885423762543079861

/-! ## A042633.P6753795442337555329

`A022101(record[n-A308109(n+1)])`
-/

namespace A042633.P6753795442337555329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A308109 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022101 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A042633.P6753795442337555329

/-! ## A042633.P4790108201133229853

`record[A022101(n)/A147320(n+1)]`
-/

namespace A042633.P4790108201133229853
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022101 n : ℚ) / (A147320 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A042633.P4790108201133229853

/-! ## A042633.P5372044855860319798

`record[gcd(A022101(n), A308109(n+1))]`
-/

namespace A042633.P5372044855860319798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A022101 n) (A308109 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A042633.P5372044855860319798

/-!
# A042639: Denominators of continued fraction convergents to sqrt(849).

The programs for A042639, there is no canonical definition to state claims against.
-/

/-! ## A042639.P14408402485238166451

`or(A051250(3*n+1)-n, A160410(n))`
-/

namespace A042639.P14408402485238166451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A051250 (3 * n + 1) - (n : ℤ)) (A160410 n)

end

end A042639.P14408402485238166451

/-!
# A042653: Denominators of continued fraction convergents to sqrt(856).

The programs for A042653, there is no canonical definition to state claims against.
-/

/-! ## A042653.P8786548746439311600

`A141206(A042265(n+1))`
-/

namespace A042653.P8786548746439311600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141206 (A042265 (n + 1)).toNat

end

end A042653.P8786548746439311600

/-!
# A042659: Denominators of continued fraction convergents to sqrt(859).

The programs for A042659, there is no canonical definition to state claims against.
-/

/-! ## A042659.P10346894120169008390

`a(n-2)+a(n-1)*A133232(A053156(n+1))` with `a(0)=1, a(1)=3`
-/

namespace A042659.P10346894120169008390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + a (n - 1) * A133232 (A053156 (n + 1)).toNat

end

end A042659.P10346894120169008390

/-!
# A042665: Denominators of continued fraction convergents to sqrt(862).

The programs for A042665, there is no canonical definition to state claims against.
-/

/-! ## A042665.P11747901409544597603

`A114231(3*n+4)+A114209(A114217(n+1))`
-/

namespace A042665.P11747901409544597603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114231 (3 * n + 4) + A114209 (A114217 (n + 1)).toNat

end

end A042665.P11747901409544597603

/-!
# A042667: Denominators of continued fraction convergents to sqrt(863).

The programs for A042667, there is no canonical definition to state claims against.
-/

/-! ## A042667.P4277151083443293173

`a(n-2)+a(n-1)*A040833(n)` with `a(0)=1, a(1)=2`
-/

namespace A042667.P4277151083443293173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 2) + a (n - 1) * A040833 n

end

end A042667.P4277151083443293173

/-!
# A042673: Denominators of continued fraction convergents to sqrt(866).

The programs for A042673, there is no canonical definition to state claims against.
-/

/-! ## A042673.P11483876116713303257

`∑[A045864(A007580(n*gcd(2, n)))]`
-/

namespace A042673.P11483876116713303257
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045864 (A007580 (n * Nat.gcd 2 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A042673.P11483876116713303257

/-!
# A042680: Numerators of continued fraction convergents to sqrt(870).

The programs for A042680, the canonical program `A042680.P16184604511840155403` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042680 has offset 0).

The definition of A042680 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042680.P16184604511840155403

`ogf((29+59x+29x^2-x^3)/(1-118x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042680

/-- `ogf((29+59x+29x^2-x^3)/(1-118x^2+x^4))` -/
def P16184604511840155403.Spec : Prop :=
  ∀ n, P16184604511840155403.a n = A042680 n

theorem P16184604511840155403.correct : P16184604511840155403.Spec := by
  intro n
  simp only [A042680]

end A042680

/-!
# A042681: Denominators of continued fraction convergents to sqrt(870).

The programs for A042681, the canonical program `A042681.P17189706849187608597` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042681 has offset 0).

The definition of A042681 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042681.P16855313978332756781

`ogf((1+2x-x^2)/(1-118x^2+x^4))`
-/

namespace A042681.P16855313978332756781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, -1] [1, 0, -118, 0, 1] n

end

end A042681.P16855313978332756781

namespace A042681

/-- `ogf((1+2x-x^2)/(1-118x^2+x^4))` -/
def P16855313978332756781.Spec : Prop :=
  ∀ n, P16855313978332756781.a n = A042681 n

/-- Found by the tactic `generating_function`. -/
theorem P16855313978332756781.correct : P16855313978332756781.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042681, Nat.add_sub_cancel, A042681.P16855313978332756781.a, A042681.P17189706849187608597.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042681

/-! ## A042681.P17189706849187608597

`118*a(n-2)-a(n-4)` with `a(0)=1, a(1)=2, a(2)=117, a(3)=236`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042681

/-- `118*a(n-2)-a(n-4)` -/
def P17189706849187608597.Spec : Prop :=
  ∀ n, P17189706849187608597.a n = A042681 n

theorem P17189706849187608597.correct : P17189706849187608597.Spec := by
  intro n
  simp only [A042681]

end A042681

/-!
# A042685: Denominators of continued fraction convergents to sqrt(872).

The programs for A042685, there is no canonical definition to state claims against.
-/

/-! ## A042685.P14127876232167338405

`A054429(∑[A066305(n+1)])`
-/

namespace A042685.P14127876232167338405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066305 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054429 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A042685.P14127876232167338405

/-!
# A042690: Numerators of continued fraction convergents to sqrt(875).

The programs for A042690, there is no canonical definition to state claims against.
-/

/-! ## A042690.P6399466079498593234

`A188435(A041974(n))`
-/

namespace A042690.P6399466079498593234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188435 (A041974 n).toNat

end

end A042690.P6399466079498593234

/-!
# A042693: Denominators of continued fraction convergents to sqrt(876).

The programs for A042693, there is no canonical definition to state claims against.
-/

/-! ## A042693.P4964906496940419662

`A232353(A232193(n+1)+5)`
-/

namespace A042693.P4964906496940419662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232353 (A232193 (n + 1) + 5).toNat

end

end A042693.P4964906496940419662

/-!
# A042694: Numerators of continued fraction convergents to sqrt(877).

The programs for A042694, there is no canonical definition to state claims against.
-/

/-! ## A042694.P3780631811113601111

`A022399(comp[a(n-2)+6^(n%2)])` with `a(0)=8, a(1)=0`
-/

namespace A042694.P3780631811113601111
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [8, 0] fun n f1 =>
  f1 (n - 2) + 6 ^ (n % 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022399 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A042694.P3780631811113601111

/-!
# A042697: Denominators of continued fraction convergents to sqrt(878).

The programs for A042697, there is no canonical definition to state claims against.
-/

/-! ## A042697.P5076603093915650532

`A325620(A054272(n+1)-A137305(n))`
-/

namespace A042697.P5076603093915650532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325620 (A054272 (n + 1) - A137305 n).toNat

end

end A042697.P5076603093915650532

/-! ## A042697.P7706341480419515204

`A131339(n)%A020695(A239091(n+1))`
-/

namespace A042697.P7706341480419515204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A131339 (n + 10)) (A020695 (A239091 (n + 1)).toNat)

end

end A042697.P7706341480419515204

/-! ## A042697.P8231316710970523158

`A238616(A001405(n))%A161982(n+1)`
-/

namespace A042697.P8231316710970523158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A238616 (A001405 n).toNat) (A161982 (n + 1))

end

end A042697.P8231316710970523158

