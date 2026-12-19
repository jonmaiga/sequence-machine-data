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
import Seq.B000.C034
import Seq.B000.C037
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C051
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
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B001.C015
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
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
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
import Seq.B007.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A087601: Primes occurring as lesser side of Heronian triangle (sides are consecutive integers, area and inradius are integers).

The programs for A087601, there is no canonical definition to state claims against.
-/

/-! ## A087601.P2102720074063505311

`A016064(A010066(n))`
-/

namespace A087601.P2102720074063505311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016064 (A010066 n).toNat

end

end A087601.P2102720074063505311

/-!
# A087603: a(n) = (1/8)*Sum_{k=0..n} binomial(n,k)*Fibonacci(k)*8^k.

The programs for A087603, the canonical program `A087603.P557372244604951768` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087603 has offset 0).

The definition of A087603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087603.P6256821326134569269

`ogf(1/(1-10x-55x^2))`
-/

namespace A087603.P6256821326134569269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -10, -55] n

end

end A087603.P6256821326134569269

namespace A087603

/-- `ogf(1/(1-10x-55x^2))` -/
def P6256821326134569269.Spec : Prop :=
  ∀ n, P6256821326134569269.a n = A087603 n

/-- Found by the tactic `generating_function`. -/
theorem P6256821326134569269.correct : P6256821326134569269.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087603, Nat.add_sub_cancel, A087603.P6256821326134569269.a, A087603.P557372244604951768.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087603

/-! ## A087603.P557372244604951768

`10*a(n-1)+55*a(n-2)` with `a(0)=1, a(1)=10`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087603

/-- `10*a(n-1)+55*a(n-2)` -/
def P557372244604951768.Spec : Prop :=
  ∀ n, (P557372244604951768.a n : ℤ) = A087603 n

theorem P557372244604951768.correct : P557372244604951768.Spec := by
  intro n
  simp only [A087603]

end A087603

/-!
# A087604: Smallest k such that n times concatenation of k with itself followed by a 3 is a prime, or 0 if no such number exists.

The programs for A087604, there is no canonical definition to state claims against.
-/

/-! ## A087604.P7656697510944118197

`dr(Δ[A271299(a(n-3))])²%7` with `a(0)=0, a(1)=1, a(2)=0, a(3)=0`
-/

namespace A087604.P7656697510944118197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 0, 0] fun n f1 =>
  A271299 (f1 (n - 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (f1 (n + 1) - f1 n) ^ 2 % 7

end

end A087604.P7656697510944118197

/-! ## A087604.P2744235672268382574

`A122606(A154117(n))`
-/

namespace A087604.P2744235672268382574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122606 (A154117 n).toNat

end

end A087604.P2744235672268382574

/-! ## A087604.P8492331858535469596

`A204693(A154117(n)+7)`
-/

namespace A087604.P8492331858535469596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204693 (A154117 n + 7).toNat

end

end A087604.P8492331858535469596

/-! ## A087604.P15919340114039812567

`A007814(A302279(n+2)+3)`
-/

namespace A087604.P15919340114039812567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A302279 (n + 2) + 3).toNat

end

end A087604.P15919340114039812567

/-! ## A087604.P14556663692630023773

`val(A195812(A006991(n+1)²), 2)`
-/

namespace A087604.P14556663692630023773
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A195812 (A006991 (n + 1) ^ 2).toNat).toNat 2

end

end A087604.P14556663692630023773

/-!
# A087610: Number of (-1,0,1) polynomials of degree-n irreducible over the integers.

The programs for A087610, there is no canonical definition to state claims against.
-/

/-! ## A087610.P4496814266236575259

`or(A135530(n), A324842(A055417(n)))`
-/

namespace A087610.P4496814266236575259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A135530 n) (A324842 (A055417 n).toNat)

end

end A087610.P4496814266236575259

/-! ## A087610.P476989944565840136

`A018361(n+1)+A000040(A305750(n))`
-/

namespace A087610.P476989944565840136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018361 (n + 1) + A000040 (A305750 n).toNat

end

end A087610.P476989944565840136

/-!
# A087611: a(n) = (prime(n) - 1) mod n.

The programs for A087611, the canonical program `A087611.P7825849239568394327` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087611 has offset 1).

The definition of A087611 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(A000040(n+1)-1)%(n+1)` (program `A087611.P7825849239568394327`, by `A087611.P7825849239568394327.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087611.P7825849239568394327

`(A000040(n+1)-1)%(n+1)`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087611

/-- `(A000040(n+1)-1)%(n+1)` -/
def P7825849239568394327.Spec : Prop :=
  ∀ n, P7825849239568394327.a n = A087611 (n + 1)

theorem P7825849239568394327.correct : P7825849239568394327.Spec := by
  intro n
  simp only [A087611, Nat.add_sub_cancel]

end A087611

/-! ## A087611.P9271394462391736923

`n-A068901(1+n)`
-/

namespace A087611.P9271394462391736923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A068901 (1 + n)

end

end A087611.P9271394462391736923

namespace A087611

/-- `n-A068901(1+n)` -/
def P9271394462391736923.Spec : Prop :=
  ∀ n, P9271394462391736923.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P6161522588855136500

`∑[A075526(n)]%(1+n)`
-/

namespace A087611.P6161522588855136500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075526 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ j ∈ Finset.range (n + 1), f1 j) (1 + n : ℤ)

end

end A087611.P6161522588855136500

namespace A087611

/-- `∑[A075526(n)]%(1+n)` -/
def P6161522588855136500.Spec : Prop :=
  ∀ n, P6161522588855136500.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P4929154116438731118

`row(C(A004648(1+n), 2))`
-/

namespace A087611.P4929154116438731118
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (Nat.choose (A004648 (1 + n)).toNat 2)

end

end A087611.P4929154116438731118

namespace A087611

/-- `row(C(A004648(1+n), 2))` -/
def P4929154116438731118.Spec : Prop :=
  ∀ n, (P4929154116438731118.a n : ℤ) = A087611 (n + 1)

end A087611

/-! ## A087611.P38628968316115066

`A006093(1+n)%(1+n)`
-/

namespace A087611.P38628968316115066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A006093 (1 + n)) (1 + n : ℤ)

end

end A087611.P38628968316115066

namespace A087611

/-- `A006093(1+n)%(1+n)` -/
def P38628968316115066.Spec : Prop :=
  ∀ n, P38628968316115066.a n = A087611 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P38628968316115066.correct : P38628968316115066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087611] [A087611.P38628968316115066.a, A087611.P7825849239568394327.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a]

end A087611

/-! ## A087611.P14471653462989033894

`A039915(n+1)%(n+1)`
-/

namespace A087611.P14471653462989033894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A039915 (n + 1)) (n + 1 : ℤ)

end

end A087611.P14471653462989033894

namespace A087611

/-- `A039915(n+1)%(n+1)` -/
def P14471653462989033894.Spec : Prop :=
  ∀ n, P14471653462989033894.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P8782772893742963757

`A060822(n+1)%(n+1)`
-/

namespace A087611.P8782772893742963757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060822 (n + 1)) (n + 1 : ℤ)

end

end A087611.P8782772893742963757

namespace A087611

/-- `A060822(n+1)%(n+1)` -/
def P8782772893742963757.Spec : Prop :=
  ∀ n, P8782772893742963757.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P10949113786577173320

`A065890(n+1)%(n+1)`
-/

namespace A087611.P10949113786577173320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065890 (n + 1)) (n + 1 : ℤ)

end

end A087611.P10949113786577173320

namespace A087611

/-- `A065890(n+1)%(n+1)` -/
def P10949113786577173320.Spec : Prop :=
  ∀ n, P10949113786577173320.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P9367408432986202281

`A095116(n+1)%(n+1)`
-/

namespace A087611.P9367408432986202281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A095116 (n + 1)) (n + 1 : ℤ)

end

end A087611.P9367408432986202281

namespace A087611

/-- `A095116(n+1)%(n+1)` -/
def P9367408432986202281.Spec : Prop :=
  ∀ n, P9367408432986202281.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P17448433211883623155

`A057428(n)+A004648(n+1)`
-/

namespace A087611.P17448433211883623155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n + A004648 (n + 1)

end

end A087611.P17448433211883623155

namespace A087611

/-- `A057428(n)+A004648(n+1)` -/
def P17448433211883623155.Spec : Prop :=
  ∀ n, P17448433211883623155.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P6985688389664915635

`A004648(A054977(n)+n)-1`
-/

namespace A087611.P6985688389664915635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004648 (A054977 n + (n : ℤ)).toNat - 1

end

end A087611.P6985688389664915635

namespace A087611

/-- `A004648(A054977(n)+n)-1` -/
def P6985688389664915635.Spec : Prop :=
  ∀ n, P6985688389664915635.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P11701187760933425244

`A004648(n+1)-A057427(n)`
-/

namespace A087611.P11701187760933425244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004648 (n + 1) - A057427 n

end

end A087611.P11701187760933425244

namespace A087611

/-- `A004648(n+1)-A057427(n)` -/
def P11701187760933425244.Spec : Prop :=
  ∀ n, P11701187760933425244.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P4704605994728640979

`A006093(n+1)-A076079(n+1)`
-/

namespace A087611.P4704605994728640979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) - A076079 (n + 1)

end

end A087611.P4704605994728640979

namespace A087611

/-- `A006093(n+1)-A076079(n+1)` -/
def P4704605994728640979.Spec : Prop :=
  ∀ n, P4704605994728640979.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P10587285230717631041

`A095116(n+1)-A068902(n+1)`
-/

namespace A087611.P10587285230717631041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095116 (n + 1) - A068902 (n + 1)

end

end A087611.P10587285230717631041

namespace A087611

/-- `A095116(n+1)-A068902(n+1)` -/
def P10587285230717631041.Spec : Prop :=
  ∀ n, P10587285230717631041.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P470065608643300607

`A075765(n+1)-A090973(n+1)`
-/

namespace A087611.P470065608643300607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075765 (n + 1) - A090973 (n + 1)

end

end A087611.P470065608643300607

namespace A087611

/-- `A075765(n+1)-A090973(n+1)` -/
def P470065608643300607.Spec : Prop :=
  ∀ n, P470065608643300607.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P12192606267930366807

`A000040(n+1)-(A076079(n+1)+1)`
-/

namespace A087611.P12192606267930366807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - (A076079 (n + 1) + 1)

end

end A087611.P12192606267930366807

namespace A087611

/-- `A000040(n+1)-(A076079(n+1)+1)` -/
def P12192606267930366807.Spec : Prop :=
  ∀ n, P12192606267930366807.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P4828281130470213448

`A004648(n+1)-and(1, A006686(n+1))`
-/

namespace A087611.P4828281130470213448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004648 (n + 1) - Int.land 1 (A006686 (n + 1))

end

end A087611.P4828281130470213448

namespace A087611

/-- `A004648(n+1)-and(1, A006686(n+1))` -/
def P4828281130470213448.Spec : Prop :=
  ∀ n, P4828281130470213448.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P13698574266395365503

`A000040(n+1)-A068902(n+1)+n`
-/

namespace A087611.P13698574266395365503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - A068902 (n + 1) + (n : ℤ)

end

end A087611.P13698574266395365503

namespace A087611

/-- `A000040(n+1)-A068902(n+1)+n` -/
def P13698574266395365503.Spec : Prop :=
  ∀ n, P13698574266395365503.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P5584801697126450052

`A014689(n+1)-A076079(n+1)+n`
-/

namespace A087611.P5584801697126450052
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014689 (n + 1) - A076079 (n + 1) + (n : ℤ)

end

end A087611.P5584801697126450052

namespace A087611

/-- `A014689(n+1)-A076079(n+1)+n` -/
def P5584801697126450052.Spec : Prop :=
  ∀ n, P5584801697126450052.a n = A087611 (n + 1)

end A087611

/-! ## A087611.P14206325402474569248

`A004648(n+1)-A087156(n+1)+n`
-/

namespace A087611.P14206325402474569248
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004648 (n + 1) - A087156 (n + 1) + (n : ℤ)

end

end A087611.P14206325402474569248

namespace A087611

/-- `A004648(n+1)-A087156(n+1)+n` -/
def P14206325402474569248.Spec : Prop :=
  ∀ n, P14206325402474569248.a n = A087611 (n + 1)

end A087611

/-!
# A087612: A divisibility sequence derived from Lehmer's polynomial x^10+x^9-x^7-x^6-x^5-x^4-x^3+x+1. Square root of the terms in A059928.

The programs for A087612, there is no canonical definition to state claims against.
-/

/-! ## A087612.P18123956411153128935

`sqrt(A059928(n+1))`
-/

namespace A087612.P18123956411153128935
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A059928 (n + 1) : ℝ)

end

end A087612.P18123956411153128935

/-! ## A087612.P14534375672673947646

`root(A059928(2*n-n+1), 2)`
-/

namespace A087612.P14534375672673947646
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A059928 ((2 * n : ℤ) - (n : ℤ) + 1).toNat : ℝ) ^ (1 / (2 : ℝ))

end

end A087612.P14534375672673947646

/-! ## A087612.P3159604237319418685

`A059928(A000027(n+1))^(1/2)`
-/

namespace A087612.P3159604237319418685
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A059928 (A000027 (n + 1)).toNat : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A087612.P3159604237319418685

/-!
# A087613: Number of labeled acyclic preferences/voting outcomes, indifference and undecidedness/incompleteness permitted (Social Choice Theory).

The programs for A087613, there is no canonical definition to state claims against.
-/

/-! ## A087613.P9647916749522263542

`A000302(∑[n])-A087615(n+1)`
-/

namespace A087613.P9647916749522263542
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000302 (∑ j ∈ Finset.range (n + 1), f1 j) - A087615 (n + 1)

end

end A087613.P9647916749522263542

/-!
# A087614: Number of unlabeled acyclic preferences/voting outcomes, indifference and undecidedness/incompleteness permitted (Social Choice Theory).

The programs for A087614, there is no canonical definition to state claims against.
-/

/-! ## A087614.P10671173069219207203

`A324400(∏[A119104(n+1)])`
-/

namespace A087614.P10671173069219207203
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119104 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324400 (∏ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A087614.P10671173069219207203

/-!
# A087615: Number of labeled cyclic preferences/voting outcomes, indifference and undecidedness/incompleteness permitted (Social Choice Theory).

The programs for A087615, there is no canonical definition to state claims against.
-/

/-! ## A087615.P13073193177752860036

`A053763(n+1)-A087613(n+1)`
-/

namespace A087615.P13073193177752860036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053763 (n + 1) - A087613 (n + 1)

end

end A087615.P13073193177752860036

/-!
# A087616: Number of unlabeled cyclic preferences/voting outcomes, indifference and undecidedness/incompleteness permitted (Social Choice Theory).

The programs for A087616, there is no canonical definition to state claims against.
-/

/-! ## A087616.P884349505963327457

`∑[(Δ[n²]^4)%((n*gcd(2, n))^n)]`
-/

namespace A087616.P884349505963327457
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 4) ((n * Nat.gcd 2 n) ^ n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087616.P884349505963327457

/-!
# A087618: a(n) is the number of pair of consecutive numbers (k,k+1) with k<=10^n such that k and k+1 are both squarefree.

The programs for A087618, there is no canonical definition to state claims against.
-/

/-! ## A087618.P4985423138936059241

`A022414(A057932(n))-(n+1)`
-/

namespace A087618.P4985423138936059241
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022414 (A057932 n).toNat - (n + 1 : ℤ)

end

end A087618.P4985423138936059241

/-!
# A087619: a(n) = 137*a(n-1) + a(n-2), with a(0) = 2 and a(1) = 137.

The programs for A087619, the canonical program `A087619.P17832602803568902393` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087619 has offset 0).

The definition of A087619 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `137*a(n-1)+a(n-2)` (program `A087619.P17832602803568902393`, by `A087619.P17832602803568902393.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087619.P6468792088283682416

`ogf((2-137x)/(1-137x-x^2))`
-/

namespace A087619.P6468792088283682416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -137] [1, -137, -1] n

end

end A087619.P6468792088283682416

namespace A087619

/-- `ogf((2-137x)/(1-137x-x^2))` -/
def P6468792088283682416.Spec : Prop :=
  ∀ n, P6468792088283682416.a n = A087619 n

/-- Found by the tactic `generating_function`. -/
theorem P6468792088283682416.correct : P6468792088283682416.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087619, Nat.add_sub_cancel, A087619.P6468792088283682416.a, A087619.P17832602803568902393.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087619

/-! ## A087619.P17832602803568902393

`137*a(n-1)+a(n-2)` with `a(0)=2, a(1)=137`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087619

/-- `137*a(n-1)+a(n-2)` -/
def P17832602803568902393.Spec : Prop :=
  ∀ n, (P17832602803568902393.a n : ℤ) = A087619 n

theorem P17832602803568902393.correct : P17832602803568902393.Spec := by
  intro n
  simp only [A087619]

end A087619

/-!
# A087620: #{0<=k<=n: k*n is divisible by 4}.

The programs for A087620, the canonical program `A087620.P11068015822046441659` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087620 has offset 0).

The definition of A087620 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087620.P15097243426221703286

`ogf((1+x+2x^2+x^3+3x^4)/(1-2x^4+x^8))`
-/

namespace A087620.P15097243426221703286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2, 1, 3] [1, 0, 0, 0, -2, 0, 0, 0, 1] n

end

end A087620.P15097243426221703286

namespace A087620

/-- `ogf((1+x+2x^2+x^3+3x^4)/(1-2x^4+x^8))` -/
def P15097243426221703286.Spec : Prop :=
  ∀ n, P15097243426221703286.a n = A087620 n

/-- Found by the tactic `generating_function`. -/
theorem P15097243426221703286.correct : P15097243426221703286.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087620, Nat.add_sub_cancel, A087620.P15097243426221703286.a, A087620.P11068015822046441659.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 8 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 8) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 8) _ _ (by simp)]
        simp only [show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 8 = m by omega, show m < m + 8 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A087620

/-! ## A087620.P11068015822046441659

`2*a(n-4)-a(n-8)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=1, a(4)=5, a(5)=2, a(6)=4, a(7)=2`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087620

/-- `2*a(n-4)-a(n-8)` -/
def P11068015822046441659.Spec : Prop :=
  ∀ n, P11068015822046441659.a n = A087620 n

theorem P11068015822046441659.correct : P11068015822046441659.Spec := by
  intro n
  simp only [A087620]

end A087620

/-! ## A087620.P14155129322972872600

`1+floor(gcd(4, n)*n/4)`
-/

namespace A087620.P14155129322972872600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ⌊(Nat.gcd 4 n * n : ℚ) / 4⌋

end

end A087620.P14155129322972872600

namespace A087620

/-- `1+floor(gcd(4, n)*n/4)` -/
def P14155129322972872600.Spec : Prop :=
  ∀ n, P14155129322972872600.a n = A087620 n

end A087620

/-! ## A087620.P13786887820790168417

`ceil(gcd(∑[n+2], ∑[n])/2)`
-/

namespace A087620.P13786887820790168417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Nat.gcd (∑ j ∈ Finset.range (n + 1), f1 j) (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ) / 2⌉

end

end A087620.P13786887820790168417

namespace A087620

/-- `ceil(gcd(∑[n+2], ∑[n])/2)` -/
def P13786887820790168417.Spec : Prop :=
  ∀ n, P13786887820790168417.a n = A087620 n

end A087620

/-! ## A087620.P15773431717063484045

`floor(n/A176895(n))+1`
-/

namespace A087620.P15773431717063484045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / (A176895 n : ℚ)⌋ + 1

end

end A087620.P15773431717063484045

namespace A087620

/-- `floor(n/A176895(n))+1` -/
def P15773431717063484045.Spec : Prop :=
  ∀ n, P15773431717063484045.a n = A087620 n

end A087620

/-! ## A087620.P14587272746290974996

`ceil((n+1)/sqrt(A177499(n)))`
-/

namespace A087620.P14587272746290974996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.sqrt (A177499 n : ℝ)⌉

end

end A087620.P14587272746290974996

namespace A087620

/-- `ceil((n+1)/sqrt(A177499(n)))` -/
def P14587272746290974996.Spec : Prop :=
  ∀ n, P14587272746290974996.a n = A087620 n

end A087620

/-! ## A087620.P10094597812630261777

`A127932(n)/A176895(n)`
-/

namespace A087620.P10094597812630261777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127932 n : ℚ) / (A176895 n : ℚ)

end

end A087620.P10094597812630261777

namespace A087620

/-- `A127932(n)/A176895(n)` -/
def P10094597812630261777.Spec : Prop :=
  ∀ n, P10094597812630261777.a n = (A087620 n : ℚ)

end A087620

/-! ## A087620.P14127279472452697033

`gcd(A127932(n), A151974(n))`
-/

namespace A087620.P14127279472452697033
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A127932 n) (A151974 n)

end

end A087620.P14127279472452697033

namespace A087620

/-- `gcd(A127932(n), A151974(n))` -/
def P14127279472452697033.Spec : Prop :=
  ∀ n, (P14127279472452697033.a n : ℤ) = A087620 n

end A087620

/-! ## A087620.P15600917679629376005

`A026741(n+1)-A077814(n)`
-/

namespace A087620.P15600917679629376005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (n + 1) - A077814 n

end

end A087620.P15600917679629376005

namespace A087620

/-- `A026741(n+1)-A077814(n)` -/
def P15600917679629376005.Spec : Prop :=
  ∀ n, P15600917679629376005.a n = A087620 n

end A087620

/-! ## A087620.P6623676340953977712

`ceil(A060819(n+1)/A014695(n))`
-/

namespace A087620.P6623676340953977712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A060819 (n + 1) : ℚ) / (A014695 n : ℚ)⌉

end

end A087620.P6623676340953977712

namespace A087620

/-- `ceil(A060819(n+1)/A014695(n))` -/
def P6623676340953977712.Spec : Prop :=
  ∀ n, P6623676340953977712.a n = A087620 n

end A087620

/-! ## A087620.P725278597267962670

`round(A000027(n+1)/A176895(n))`
-/

namespace A087620.P725278597267962670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A000027 (n + 1) : ℚ) / (A176895 n : ℚ))

end

end A087620.P725278597267962670

namespace A087620

/-- `round(A000027(n+1)/A176895(n))` -/
def P725278597267962670.Spec : Prop :=
  ∀ n, P725278597267962670.a n = A087620 n

end A087620

/-! ## A087620.P8544047293460505130

`round(A109613(n+1)/A176895(n))`
-/

namespace A087620.P8544047293460505130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A109613 (n + 1) : ℚ) / (A176895 n : ℚ))

end

end A087620.P8544047293460505130

namespace A087620

/-- `round(A109613(n+1)/A176895(n))` -/
def P8544047293460505130.Spec : Prop :=
  ∀ n, P8544047293460505130.a n = A087620 n

end A087620

/-! ## A087620.P16097345308281294834

`A026741(A026741(n+1)+∑[n]%2)`
-/

namespace A087620.P16097345308281294834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A026741 (n + 1) + (((∑ j ∈ Finset.range (n + 1), f1 j) % 2 : ℕ) : ℤ)).toNat

end

end A087620.P16097345308281294834

namespace A087620

/-- `A026741(A026741(n+1)+∑[n]%2)` -/
def P16097345308281294834.Spec : Prop :=
  ∀ n, P16097345308281294834.a n = A087620 n

end A087620

/-! ## A087620.P5668206391661336335

`A001318(n+1)-(A077814(n)+A001318(n))`
-/

namespace A087620.P5668206391661336335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001318 (n + 1) - (A077814 n + A001318 n)

end

end A087620.P5668206391661336335

namespace A087620

/-- `A001318(n+1)-(A077814(n)+A001318(n))` -/
def P5668206391661336335.Spec : Prop :=
  ∀ n, P5668206391661336335.a n = A087620 n

end A087620

/-! ## A087620.P3354924337751055067

`A008621(n*gcd(4, n))`
-/

namespace A087620.P3354924337751055067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (n * Nat.gcd 4 n)

end

end A087620.P3354924337751055067

namespace A087620

/-- `A008621(n*gcd(4, n))` -/
def P3354924337751055067.Spec : Prop :=
  ∀ n, P3354924337751055067.a n = A087620 n

end A087620

/-!
# A087621: (1,1) entry of powers of the orthogonal design shown below.

The programs for A087621, the canonical program `A087621.P16612640617517211432` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087621 has offset 1).

The definition of A087621 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087621.P16612640617517211432

`4*a(n-2)-64*a(n-4)` with `a(0)=-1, a(1)=2, a(2)=4, a(3)=-56`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087621

/-- `4*a(n-2)-64*a(n-4)` -/
def P16612640617517211432.Spec : Prop :=
  ∀ n, P16612640617517211432.a n = A087621 (n + 1)

theorem P16612640617517211432.correct : P16612640617517211432.Spec := by
  intro n
  simp only [A087621, Nat.add_sub_cancel]

end A087621

/-! ## A087621.P12464280127730701738

`ogf((-1+2x+8x^2-64x^3)/(1-4x^2+64x^4))`
-/

namespace A087621.P12464280127730701738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-1, 2, 8, -64] [1, 0, -4, 0, 64] n

end

end A087621.P12464280127730701738

namespace A087621

/-- `ogf((-1+2x+8x^2-64x^3)/(1-4x^2+64x^4))` -/
def P12464280127730701738.Spec : Prop :=
  ∀ n, P12464280127730701738.a n = A087621 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12464280127730701738.correct : P12464280127730701738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087621, Nat.add_sub_cancel, A087621.P12464280127730701738.a, A087621.P16612640617517211432.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087621

/-!
# A087622: Order of letters on Dvorak typewriter (or computer) keyboard.

The programs for A087622, there is no canonical definition to state claims against.
-/

/-! ## A087622.P2327449540367377691

`fo[A323593(n+1)-1]+1`
-/

namespace A087622.P2327449540367377691
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323593 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A087622.P2327449540367377691

/-!
# A087623: Square array A(n,k) = the cardinality of the set {x in [1,k-1] : gcd(x,k)=n}, read by rising antidiagonals.

The programs for A087623, there is no canonical definition to state claims against.
-/

/-! ## A087623.P17206505420825692130

`A130207(A286156(n+1))%(A049581(n)+1)`
-/

namespace A087623.P17206505420825692130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A130207 (A286156 (n + 1)).toNat) (A049581 n + 1)

end

end A087623.P17206505420825692130

/-! ## A087623.P16697995114543512478

`A130207(A286156(n+1))-A000007(A049581(n))`
-/

namespace A087623.P16697995114543512478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130207 (A286156 (n + 1)).toNat - A000007 (A049581 n).toNat

end

end A087623.P16697995114543512478

/-! ## A087623.P5481721988099905769

`A130207(A286156(n+1))-A010052(Δ[n²])`
-/

namespace A087623.P5481721988099905769
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130207 (A286156 (n + 1)).toNat - A010052 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A087623.P5481721988099905769

/-! ## A087623.P8492733241779301734

`∑{e}[round(n*(A186114(n+1)/2)^n/3)+1, #]`
-/

namespace A087623.P8492733241779301734
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n : ℚ) * (((A186114 (n + 1) : ℚ) / 2) ^ n / 3)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A087623.P8492733241779301734

/-! ## A087623.P12001197229568900285

`A355541(n+1)%A334215(n+1)`
-/

namespace A087623.P12001197229568900285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A355541 (n + 1)) (A334215 (n + 1))

end

end A087623.P12001197229568900285

/-!
# A087624: a(n)=0 if n is prime, A001221(n) otherwise.

The programs for A087624, the canonical program `A087624.P6510087448774720234` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087624 has offset 1).

The definition of A087624 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087624.P6510087448774720234

`A001221(n+1)*A005171(n+1)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087624

/-- `A001221(n+1)*A005171(n+1)` -/
def P6510087448774720234.Spec : Prop :=
  ∀ n, P6510087448774720234.a n = A087624 (n + 1)

theorem P6510087448774720234.correct : P6510087448774720234.Spec := by
  intro n
  simp only [A087624, Nat.add_sub_cancel]

end A087624

/-! ## A087624.P1305084393845666144

`∑{p}[n+1, C(#%n, #)]`
-/

namespace A087624.P1305084393845666144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose (p % n) p

end

end A087624.P1305084393845666144

namespace A087624

/-- `∑{p}[n+1, C(#%n, #)]` -/
def P1305084393845666144.Spec : Prop :=
  ∀ n, (P1305084393845666144.a n : ℤ) = A087624 (n + 1)

end A087624

/-! ## A087624.P3257154559747226841

`∑{p}[n+1, C(n, C(#, n))]`
-/

namespace A087624.P3257154559747226841
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), Nat.choose n (Nat.choose p n)

end

end A087624.P3257154559747226841

namespace A087624

/-- `∑{p}[n+1, C(n, C(#, n))]` -/
def P3257154559747226841.Spec : Prop :=
  ∀ n, (P3257154559747226841.a n : ℤ) = A087624 (n + 1)

end A087624

/-! ## A087624.P3652723947798716318

`∑{p}[n+1, 2-ceil(#/n)]`
-/

namespace A087624.P3652723947798716318
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), (2 - ⌈(p : ℚ) / (n : ℚ)⌉)

end

end A087624.P3652723947798716318

namespace A087624

/-- `∑{p}[n+1, 2-ceil(#/n)]` -/
def P3652723947798716318.Spec : Prop :=
  ∀ n, P3652723947798716318.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P13486464238287318785

`-∑{p}[n+1, val(#, n+1)-1]`
-/

namespace A087624.P13486464238287318785
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ p ∈ Nat.primeFactors (f1 n), ((SequenceMachineLib.valuation p (n + 1) : ℤ) - 1))

end

end A087624.P13486464238287318785

namespace A087624

/-- `-∑{p}[n+1, val(#, n+1)-1]` -/
def P13486464238287318785.Spec : Prop :=
  ∀ n, P13486464238287318785.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P16384951079495727215

`round(∑{p}[n+1, 1-#/(2*n)])`
-/

namespace A087624.P16384951079495727215
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (∑ p ∈ Nat.primeFactors (f1 n), (1 - (p : ℚ) / (2 * n : ℚ)))

end

end A087624.P16384951079495727215

namespace A087624

/-- `round(∑{p}[n+1, 1-#/(2*n)])` -/
def P16384951079495727215.Spec : Prop :=
  ∀ n, P16384951079495727215.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P12323023683853609385

`ceil(sqrt(A345354(n+1)))`
-/

namespace A087624.P12323023683853609385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A345354 (n + 1) : ℝ)⌉

end

end A087624.P12323023683853609385

namespace A087624

/-- `ceil(sqrt(A345354(n+1)))` -/
def P12323023683853609385.Spec : Prop :=
  ∀ n, P12323023683853609385.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P16753838678661443018

`∑{e}[A334085(n+1), #]`
-/

namespace A087624.P16753838678661443018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334085 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A087624.P16753838678661443018

namespace A087624

/-- `∑{e}[A334085(n+1), #]` -/
def P16753838678661443018.Spec : Prop :=
  ∀ n, (P16753838678661443018.a n : ℤ) = A087624 (n + 1)

end A087624

/-! ## A087624.P16334156608352324700

`ceil(sqrt(∑{p}[n+1, A001221(ceil(n/#))]))`
-/

namespace A087624.P16334156608352324700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ p ∈ Nat.primeFactors (f1 n), A001221 ⌈(n : ℚ) / (p : ℚ)⌉.toNat : ℤ) : ℝ)⌉

end

end A087624.P16334156608352324700

namespace A087624

/-- `ceil(sqrt(∑{p}[n+1, A001221(ceil(n/#))]))` -/
def P16334156608352324700.Spec : Prop :=
  ∀ n, P16334156608352324700.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P3917797265232269979

`A001221(A005451(n+1))`
-/

namespace A087624.P3917797265232269979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A005451 (n + 1)).toNat

end

end A087624.P3917797265232269979

namespace A087624

/-- `A001221(A005451(n+1))` -/
def P3917797265232269979.Spec : Prop :=
  ∀ n, P3917797265232269979.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P5422153487279171077

`A002262(A289621(n+1))`
-/

namespace A087624.P5422153487279171077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 (A289621 (n + 1)).toNat

end

end A087624.P5422153487279171077

namespace A087624

/-- `A002262(A289621(n+1))` -/
def P5422153487279171077.Spec : Prop :=
  ∀ n, P5422153487279171077.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P14822034188654303713

`A001222(A334085(n+1))`
-/

namespace A087624.P14822034188654303713
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A334085 (n + 1)).toNat

end

end A087624.P14822034188654303713

namespace A087624

/-- `A001222(A334085(n+1))` -/
def P14822034188654303713.Spec : Prop :=
  ∀ n, P14822034188654303713.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P17903243558489971409

`A091092(A293227(n+1))`
-/

namespace A087624.P17903243558489971409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091092 (A293227 (n + 1)).toNat

end

end A087624.P17903243558489971409

namespace A087624

/-- `A091092(A293227(n+1))` -/
def P17903243558489971409.Spec : Prop :=
  ∀ n, P17903243558489971409.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P374565737749944526

`A230980(n)-A048865(n+1)`
-/

namespace A087624.P374565737749944526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 n - A048865 (n + 1)

end

end A087624.P374565737749944526

namespace A087624

/-- `A230980(n)-A048865(n+1)` -/
def P374565737749944526.Spec : Prop :=
  ∀ n, P374565737749944526.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P16009025940037373525

`A248577(n+1)%A325765(n)`
-/

namespace A087624.P16009025940037373525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A248577 (n + 1)) (A325765 n)

end

end A087624.P16009025940037373525

namespace A087624

/-- `A248577(n+1)%A325765(n)` -/
def P16009025940037373525.Spec : Prop :=
  ∀ n, P16009025940037373525.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P484776425372890516

`A297155(n+1)+A066247(n+1)`
-/

namespace A087624.P484776425372890516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297155 (n + 1) + A066247 (n + 1)

end

end A087624.P484776425372890516

namespace A087624

/-- `A297155(n+1)+A066247(n+1)` -/
def P484776425372890516.Spec : Prop :=
  ∀ n, P484776425372890516.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P14900363364936809406

`A001221(n+1)-A010051(n+1)`
-/

namespace A087624.P14900363364936809406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (n + 1) - A010051 (n + 1)

end

end A087624.P14900363364936809406

namespace A087624

/-- `A001221(n+1)-A010051(n+1)` -/
def P14900363364936809406.Spec : Prop :=
  ∀ n, P14900363364936809406.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P13728814570856117459

`A068323(n+1)-A068320(n+1)`
-/

namespace A087624.P13728814570856117459
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068323 (n + 1) - A068320 (n + 1)

end

end A087624.P13728814570856117459

namespace A087624

/-- `A068323(n+1)-A068320(n+1)` -/
def P13728814570856117459.Spec : Prop :=
  ∀ n, P13728814570856117459.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P17069541164071571631

`A144494(n+1)-A046660(n+1)`
-/

namespace A087624.P17069541164071571631
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144494 (n + 1) - A046660 (n + 1)

end

end A087624.P17069541164071571631

namespace A087624

/-- `A144494(n+1)-A046660(n+1)` -/
def P17069541164071571631.Spec : Prop :=
  ∀ n, P17069541164071571631.a n = A087624 (n + 1)

end A087624

/-! ## A087624.P2725810054059562164

`A229109(n+1)-A014683(n+1)`
-/

namespace A087624.P2725810054059562164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229109 (n + 1) - A014683 (n + 1)

end

end A087624.P2725810054059562164

namespace A087624

/-- `A229109(n+1)-A014683(n+1)` -/
def P2725810054059562164.Spec : Prop :=
  ∀ n, P2725810054059562164.a n = A087624 (n + 1)

end A087624

/-!
# A087625: Number of primes in the ring Z_n.

The programs for A087625, the canonical program `A087625.P17976689394819581728` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087625 has offset 1).

The definition of A087625 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087625.P5759741245549883329

`∑{d}[n+1, #*A143519((n+1)/#)]-∑{p}[n+1, val(#, n+1)]`
-/

namespace A087625.P5759741245549883329
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (d : ℤ) * A143519 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat - ((∑ p ∈ Nat.primeFactors (f2 n), SequenceMachineLib.valuation p (n + 1) : ℕ) : ℤ)

end

end A087625.P5759741245549883329

namespace A087625

/-- `∑{d}[n+1, #*A143519((n+1)/#)]-∑{p}[n+1, val(#, n+1)]` -/
def P5759741245549883329.Spec : Prop :=
  ∀ n, P5759741245549883329.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P17976689394819581728

`A117494(A005451(n+1))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087625

/-- `A117494(A005451(n+1))` -/
def P17976689394819581728.Spec : Prop :=
  ∀ n, P17976689394819581728.a n = A087625 (n + 1)

theorem P17976689394819581728.correct : P17976689394819581728.Spec := by
  intro n
  simp only [A087625, Nat.add_sub_cancel]

end A087625

/-! ## A087625.P7300884540626915678

`A117494(1+n)-A010051(n+1)`
-/

namespace A087625.P7300884540626915678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117494 (1 + n) - A010051 (n + 1)

end

end A087625.P7300884540626915678

namespace A087625

/-- `A117494(1+n)-A010051(n+1)` -/
def P7300884540626915678.Spec : Prop :=
  ∀ n, P7300884540626915678.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P15335802816313233723

`A005171(n+1)*A117494(n+1)`
-/

namespace A087625.P15335802816313233723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005171 (n + 1) * A117494 (n + 1)

end

end A087625.P15335802816313233723

namespace A087625

/-- `A005171(n+1)*A117494(n+1)` -/
def P15335802816313233723.Spec : Prop :=
  ∀ n, P15335802816313233723.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P4335635957751534792

`A066247(n+1)*A117494(n+1)`
-/

namespace A087625.P4335635957751534792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066247 (n + 1) * A117494 (n + 1)

end

end A087625.P4335635957751534792

namespace A087625

/-- `A066247(n+1)*A117494(n+1)` -/
def P4335635957751534792.Spec : Prop :=
  ∀ n, P4335635957751534792.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P2322759242345699131

`xor(A010051(n+1), A117494(n+1))`
-/

namespace A087625.P2322759242345699131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A010051 (n + 1)) (A117494 (n + 1))

end

end A087625.P2322759242345699131

namespace A087625

/-- `xor(A010051(n+1), A117494(n+1))` -/
def P2322759242345699131.Spec : Prop :=
  ∀ n, P2322759242345699131.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P11981445182276271583

`min(A117494(n+1), A369907(n+1))`
-/

namespace A087625.P11981445182276271583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A117494 (n + 1)) (A369907 (n + 1))

end

end A087625.P11981445182276271583

namespace A087625

/-- `min(A117494(n+1), A369907(n+1))` -/
def P11981445182276271583.Spec : Prop :=
  ∀ n, P11981445182276271583.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P557954275416570337

`min(A117494(n+1), A369909(n+1))`
-/

namespace A087625.P557954275416570337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A117494 (n + 1)) (A369909 (n + 1))

end

end A087625.P557954275416570337

namespace A087625

/-- `min(A117494(n+1), A369909(n+1))` -/
def P557954275416570337.Spec : Prop :=
  ∀ n, P557954275416570337.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P5150702559729724124

`A117494(n+1)-char[A006093(n+1)]`
-/

namespace A087625.P5150702559729724124
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117494 (n + 1) - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A087625.P5150702559729724124

namespace A087625

/-- `A117494(n+1)-char[A006093(n+1)]` -/
def P5150702559729724124.Spec : Prop :=
  ∀ n, P5150702559729724124.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P3260841616904277092

`(1-A080339(n+1))*A117494(n+1)`
-/

namespace A087625.P3260841616904277092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A080339 (n + 1)) * A117494 (n + 1)

end

end A087625.P3260841616904277092

namespace A087625

/-- `(1-A080339(n+1))*A117494(n+1)` -/
def P3260841616904277092.Spec : Prop :=
  ∀ n, P3260841616904277092.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P8647133681069980193

`A349338(n+1)-(A010051(n+1)+A000010(n+1))`
-/

namespace A087625.P8647133681069980193
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349338 (n + 1) - (A010051 (n + 1) + A000010 (n + 1))

end

end A087625.P8647133681069980193

namespace A087625

/-- `A349338(n+1)-(A010051(n+1)+A000010(n+1))` -/
def P8647133681069980193.Spec : Prop :=
  ∀ n, P8647133681069980193.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P9332495132302411210

`A117494(n+1)+A008683(n+1)*A010051(n+1)`
-/

namespace A087625.P9332495132302411210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117494 (n + 1) + A008683 (n + 1) * A010051 (n + 1)

end

end A087625.P9332495132302411210

namespace A087625

/-- `A117494(n+1)+A008683(n+1)*A010051(n+1)` -/
def P9332495132302411210.Spec : Prop :=
  ∀ n, P9332495132302411210.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P6181160599557025145

`A117494(n+1)+A008683(n+1)*A349394(n+1)`
-/

namespace A087625.P6181160599557025145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117494 (n + 1) + A008683 (n + 1) * A349394 (n + 1)

end

end A087625.P6181160599557025145

namespace A087625

/-- `A117494(n+1)+A008683(n+1)*A349394(n+1)` -/
def P6181160599557025145.Spec : Prop :=
  ∀ n, P6181160599557025145.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P8451190178330762861

`A117494(n+1)+A008683(n+1)*A349396(n+1)`
-/

namespace A087625.P8451190178330762861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117494 (n + 1) + A008683 (n + 1) * A349396 (n + 1)

end

end A087625.P8451190178330762861

namespace A087625

/-- `A117494(n+1)+A008683(n+1)*A349396(n+1)` -/
def P8451190178330762861.Spec : Prop :=
  ∀ n, P8451190178330762861.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P3158455167789861471

`A117494(n+1)%A007956(n+1)`
-/

namespace A087625.P3158455167789861471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A117494 (n + 1)) (A007956 (n + 1))

end

end A087625.P3158455167789861471

namespace A087625

/-- `A117494(n+1)%A007956(n+1)` -/
def P3158455167789861471.Spec : Prop :=
  ∀ n, P3158455167789861471.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P14907425028075183434

`and(A083416(n+1), A117494(n+1))`
-/

namespace A087625.P14907425028075183434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A083416 (n + 1)) (A117494 (n + 1))

end

end A087625.P14907425028075183434

namespace A087625

/-- `and(A083416(n+1), A117494(n+1))` -/
def P14907425028075183434.Spec : Prop :=
  ∀ n, P14907425028075183434.a n = A087625 (n + 1)

end A087625

/-! ## A087625.P4261641567048603181

`∑{d}[n+1, A130734(#)*A143519((n+1)/#)]`
-/

namespace A087625.P4261641567048603181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A130734 d * A143519 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A087625.P4261641567048603181

namespace A087625

/-- `∑{d}[n+1, A130734(#)*A143519((n+1)/#)]` -/
def P4261641567048603181.Spec : Prop :=
  ∀ n, P4261641567048603181.a n = A087625 (n + 1)

end A087625

/-!
# A087626: Expansion of 2/(1-2x+sqrt(1-4x+4x^3)).

The programs for A087626, the canonical program `A087626.P5524175644406150255` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087626 has offset 0).

The definition of A087626 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 181 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087626.P5524175644406150255

`∑[A056010(n)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087626

/-- `∑[A056010(n)]` -/
def P5524175644406150255.Spec : Prop :=
  ∀ n, P5524175644406150255.a n = A087626 n

theorem P5524175644406150255.correct : P5524175644406150255.Spec := by
  intro n
  simp only [A087626]

end A087626

/-! ## A087626.P9116476934160522946

`∑[A025262(2+n)]`
-/

namespace A087626.P9116476934160522946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025262 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087626.P9116476934160522946

namespace A087626

/-- `∑[A025262(2+n)]` -/
def P9116476934160522946.Spec : Prop :=
  ∀ n, P9116476934160522946.a n = A087626 n

end A087626

/-! ## A087626.P7186736865379334476

`∑[abs(Δ[A157100(n)])]`
-/

namespace A087626.P7186736865379334476
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157100 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f2 (n + 1) - f2 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087626.P7186736865379334476

namespace A087626

/-- `∑[abs(Δ[A157100(n)])]` -/
def P7186736865379334476.Spec : Prop :=
  ∀ n, P7186736865379334476.a n = A087626 n

end A087626

/-! ## A087626.P9878243404252029984

`A157100(n+1)-1`
-/

namespace A087626.P9878243404252029984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157100 (n + 1) - 1

end

end A087626.P9878243404252029984

namespace A087626

/-- `A157100(n+1)-1` -/
def P9878243404252029984.Spec : Prop :=
  ∀ n, P9878243404252029984.a n = A087626 n

end A087626

/-! ## A087626.P10227610268321048390

`∑{#}[n, C(n, #)*A171416(#)]`
-/

namespace A087626.P10227610268321048390
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A171416 k

end

end A087626.P10227610268321048390

namespace A087626

/-- `∑{#}[n, C(n, #)*A171416(#)]` -/
def P10227610268321048390.Spec : Prop :=
  ∀ n, P10227610268321048390.a n = A087626 n

end A087626

/-! ## A087626.P2420514750524682020

`∑[A157002(n+1)+A157002(n)]`
-/

namespace A087626.P2420514750524682020
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157002 (n + 1) + A157002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087626.P2420514750524682020

namespace A087626

/-- `∑[A157002(n+1)+A157002(n)]` -/
def P2420514750524682020.Spec : Prop :=
  ∀ n, P2420514750524682020.a n = A087626 n

end A087626

/-! ## A087626.P9871892594770209074

`A157003(n+1)+A157003(n)-1`
-/

namespace A087626.P9871892594770209074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157003 (n + 1) + (A157003 n - 1)

end

end A087626.P9871892594770209074

namespace A087626

/-- `A157003(n+1)+A157003(n)-1` -/
def P9871892594770209074.Spec : Prop :=
  ∀ n, P9871892594770209074.a n = A087626 n

end A087626

/-!
# A087627: Count ...n,2n,2n...

The programs for A087627, the canonical program `A087627.P7495566692068587312` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087627 has offset 0).

The definition of A087627 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087627.P7495566692068587312

`ogf((1+2x+2x^2)/(1-2x^3+x^6))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087627

/-- `ogf((1+2x+2x^2)/(1-2x^3+x^6))` -/
def P7495566692068587312.Spec : Prop :=
  ∀ n, P7495566692068587312.a n = A087627 n

theorem P7495566692068587312.correct : P7495566692068587312.Spec := by
  intro n
  simp only [A087627]

end A087627

/-! ## A087627.P7255798332296928977

`lcm(2, round(2*n/3))/2+1`
-/

namespace A087627.P7255798332296928977
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 3))) : ℚ) / 2 + 1

end

end A087627.P7255798332296928977

namespace A087627

/-- `lcm(2, round(2*n/3))/2+1` -/
def P7255798332296928977.Spec : Prop :=
  ∀ n, P7255798332296928977.a n = (A087627 n : ℚ)

end A087627

/-! ## A087627.P3649070259208377019

`a(n-3)+a(n%3)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A087627.P3649070259208377019
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 3) + a (n % 3)

end

end A087627.P3649070259208377019

namespace A087627

/-- `a(n-3)+a(n%3)` -/
def P3649070259208377019.Spec : Prop :=
  ∀ n, (P3649070259208377019.a n : ℤ) = A087627 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3649070259208377019.correct : P3649070259208377019.Spec := by
  sequence_tactic Tactics.keepers_merged [A087627] [A087627.P3649070259208377019.a, A087627.P7495566692068587312.a] []

end A087627

/-! ## A087627.P734308165516182090

`ceil((2+(lcm(3, n)+n)/2)/3)`
-/

namespace A087627.P734308165516182090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 + (Nat.lcm 3 n + n : ℚ) / 2) / 3⌉

end

end A087627.P734308165516182090

namespace A087627

/-- `ceil((2+(lcm(3, n)+n)/2)/3)` -/
def P734308165516182090.Spec : Prop :=
  ∀ n, P734308165516182090.a n = A087627 n

end A087627

/-! ## A087627.P5505414387603604345

`(n²+1)%3*∑[char[3*n]]`
-/

namespace A087627.P5505414387603604345
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1) % 3 * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087627.P5505414387603604345

namespace A087627

/-- `(n²+1)%3*∑[char[3*n]]` -/
def P5505414387603604345.Spec : Prop :=
  ∀ n, (P5505414387603604345.a n : ℤ) = A087627 n

end A087627

/-! ## A087627.P12929456983282375290

`2^(n²%3)*∑[char[3*n]]`
-/

namespace A087627.P12929456983282375290
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n ^ 2 % 3) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087627.P12929456983282375290

namespace A087627

/-- `2^(n²%3)*∑[char[3*n]]` -/
def P12929456983282375290.Spec : Prop :=
  ∀ n, (P12929456983282375290.a n : ℤ) = A087627 n

end A087627

/-! ## A087627.P1828080893765857987

`(floor(n/3)+1)*(2-char[3*n])`
-/

namespace A087627.P1828080893765857987
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌊(n : ℚ) / 3⌋ + 1) * (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A087627.P1828080893765857987

namespace A087627

/-- `(floor(n/3)+1)*(2-char[3*n])` -/
def P1828080893765857987.Spec : Prop :=
  ∀ n, P1828080893765857987.a n = A087627 n

end A087627

/-! ## A087627.P8615893134562002229

`a(n-3)+2-char[3*n]` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A087627.P8615893134562002229
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  a (n - 3) + (2 - ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A087627.P8615893134562002229

namespace A087627

/-- `a(n-3)+2-char[3*n]` -/
def P8615893134562002229.Spec : Prop :=
  ∀ n, P8615893134562002229.a n = A087627 n

end A087627

/-! ## A087627.P2212152090148258142

`n+1-a(n-2)/floor(n/a(n-1))` with `a(0)=1, a(1)=2`
-/

namespace A087627.P2212152090148258142
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n + 1 : ℚ) - a (n - 2) / (⌊(n : ℚ) / a (n - 1)⌋ : ℚ)

end

end A087627.P2212152090148258142

namespace A087627

/-- `n+1-a(n-2)/floor(n/a(n-1))` -/
def P2212152090148258142.Spec : Prop :=
  ∀ n, P2212152090148258142.a n = (A087627 n : ℚ)

end A087627

/-! ## A087627.P17222968527203373504

`n-(a(n-2)/floor(n/a(n-1))-1)` with `a(0)=1, a(1)=2`
-/

namespace A087627.P17222968527203373504
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (n : ℚ) - (a (n - 2) / (⌊(n : ℚ) / a (n - 1)⌋ : ℚ) - 1)

end

end A087627.P17222968527203373504

namespace A087627

/-- `n-(a(n-2)/floor(n/a(n-1))-1)` -/
def P17222968527203373504.Spec : Prop :=
  ∀ n, P17222968527203373504.a n = (A087627 n : ℚ)

end A087627

/-! ## A087627.P9168221896360551476

`∑[floor(a(n-3))]-(a(n-1)+a(n-2))` with `a(0)=1, a(1)=2, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A087627.P9168221896360551476
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (a (n - 1) + a (n - 2))

end

end A087627.P9168221896360551476

namespace A087627

/-- `∑[floor(a(n-3))]-(a(n-1)+a(n-2))` -/
def P9168221896360551476.Spec : Prop :=
  ∀ n, P9168221896360551476.a n = A087627 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9168221896360551476.correct : P9168221896360551476.Spec := by
  sequence_tactic Tactics.keepers_merged [A087627] [A087627.P9168221896360551476.f1, A087627.P9168221896360551476.a, A087627.P7495566692068587312.a] []

end A087627

/-! ## A087627.P7163116463221806296

`∑[floor(a(n-3))]-a(n-1)-a(n-2)` with `a(0)=1, a(1)=2, a(2)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A087627.P7163116463221806296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - a (n - 1) - a (n - 2)

end

end A087627.P7163116463221806296

namespace A087627

/-- `∑[floor(a(n-3))]-a(n-1)-a(n-2)` -/
def P7163116463221806296.Spec : Prop :=
  ∀ n, P7163116463221806296.a n = A087627 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7163116463221806296.correct : P7163116463221806296.Spec := by
  sequence_tactic Tactics.keepers_merged [A087627] [A087627.P7163116463221806296.f1, A087627.P7163116463221806296.a, A087627.P7495566692068587312.a] []

end A087627

/-! ## A087627.P8785679633393206067

`1-A186731(n)+n`
-/

namespace A087627.P8785679633393206067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A186731 n + (n : ℤ)

end

end A087627.P8785679633393206067

namespace A087627

/-- `1-A186731(n)+n` -/
def P8785679633393206067.Spec : Prop :=
  ∀ n, P8785679633393206067.a n = A087627 n

/-- Found by the tactic `common_recurrence`. -/
theorem P8785679633393206067.correct : P8785679633393206067.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087627, Nat.add_sub_cancel, A087627.P8785679633393206067.a, A087627.P7495566692068587312.a, A186731, A186731.P13978659959011894399.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 2] [1, 0, 0, -2, 0, 0, 1] [1] [1, 0, 0, -2, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087627

/-! ## A087627.P8897684365015013000

`A130196(n)+a(n-3)` with `a(0)=1, a(1)=2, a(2)=2`
-/

namespace A087627.P8897684365015013000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2] fun n a =>
  A130196 n + a (n - 3)

end

end A087627.P8897684365015013000

namespace A087627

/-- `A130196(n)+a(n-3)` -/
def P8897684365015013000.Spec : Prop :=
  ∀ n, P8897684365015013000.a n = A087627 n

end A087627

/-! ## A087627.P16805012585610147198

`A004396(n)/(char[3*n]+1)+1`
-/

namespace A087627.P16805012585610147198
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A004396 n : ℚ) / (((if ∃ j, f1 j = n then 1 else 0) + 1 : ℕ) : ℚ) + 1

end

end A087627.P16805012585610147198

namespace A087627

/-- `A004396(n)/(char[3*n]+1)+1` -/
def P16805012585610147198.Spec : Prop :=
  ∀ n, P16805012585610147198.a n = (A087627 n : ℚ)

end A087627

/-! ## A087627.P311358009249009793

`A026741(A004396(n))+1`
-/

namespace A087627.P311358009249009793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A004396 n).toNat + 1

end

end A087627.P311358009249009793

namespace A087627

/-- `A026741(A004396(n))+1` -/
def P311358009249009793.Spec : Prop :=
  ∀ n, P311358009249009793.a n = A087627 n

end A087627

/-! ## A087627.P11914438291486071702

`A029578(A004396(n)+2)`
-/

namespace A087627.P11914438291486071702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029578 (A004396 n + 2).toNat

end

end A087627.P11914438291486071702

namespace A087627

/-- `A029578(A004396(n)+2)` -/
def P11914438291486071702.Spec : Prop :=
  ∀ n, P11914438291486071702.a n = A087627 n

end A087627

/-! ## A087627.P10622622937147129965

`A087508(n)+A008620(n)`
-/

namespace A087627.P10622622937147129965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087508 n + A008620 n

end

end A087627.P10622622937147129965

namespace A087627

/-- `A087508(n)+A008620(n)` -/
def P10622622937147129965.Spec : Prop :=
  ∀ n, P10622622937147129965.a n = A087627 n

end A087627

/-! ## A087627.P8063474518000636029

`lcm(A008620(n), A138189(n))`
-/

namespace A087627.P8063474518000636029
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008620 n) (A138189 n)

end

end A087627.P8063474518000636029

namespace A087627

/-- `lcm(A008620(n), A138189(n))` -/
def P8063474518000636029.Spec : Prop :=
  ∀ n, (P8063474518000636029.a n : ℤ) = A087627 n

end A087627

/-! ## A087627.P9959491329957529890

`lcm(A099254(n), A270743(n+1))`
-/

namespace A087627.P9959491329957529890
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A099254 n) (A270743 (n + 1))

end

end A087627.P9959491329957529890

namespace A087627

/-- `lcm(A099254(n), A270743(n+1))` -/
def P9959491329957529890.Spec : Prop :=
  ∀ n, (P9959491329957529890.a n : ℤ) = A087627 n

end A087627

/-!
# A087628: Generalized Jacobsthal sequence.

The programs for A087628, the canonical program `A087628.P18035021135037374296` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087628 has offset 0).

The definition of A087628 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087628.P18035021135037374296

`ogf((1+2x+2x^2-5x^3-4x^4+8x^5)/(1-7x^3-8x^6))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087628

/-- `ogf((1+2x+2x^2-5x^3-4x^4+8x^5)/(1-7x^3-8x^6))` -/
def P18035021135037374296.Spec : Prop :=
  ∀ n, P18035021135037374296.a n = A087628 n

theorem P18035021135037374296.correct : P18035021135037374296.Spec := by
  intro n
  simp only [A087628]

end A087628

/-! ## A087628.P5452780026811073144

`A078008(∑[(2*n)%3])`
-/

namespace A087628.P5452780026811073144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078008 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087628.P5452780026811073144

namespace A087628

/-- `A078008(∑[(2*n)%3])` -/
def P5452780026811073144.Spec : Prop :=
  ∀ n, P5452780026811073144.a n = A087628 n

end A087628

/-! ## A087628.P10708850958581369816

`lcm(2-floor(acot(n)), A024493(n))`
-/

namespace A087628.P10708850958581369816
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (2 - ⌊SequenceMachineLib.acot (n : ℝ)⌋) (A024493 n)

end

end A087628.P10708850958581369816

namespace A087628

/-- `lcm(2-floor(acot(n)), A024493(n))` -/
def P10708850958581369816.Spec : Prop :=
  ∀ n, (P10708850958581369816.a n : ℤ) = A087628 n

end A087628

/-! ## A087628.P6820297298725484735

`A230096(A047258(n+1))`
-/

namespace A087628.P6820297298725484735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230096 (A047258 (n + 1)).toNat

end

end A087628.P6820297298725484735

namespace A087628

/-- `A230096(A047258(n+1))` -/
def P6820297298725484735.Spec : Prop :=
  ∀ n, P6820297298725484735.a n = A087628 n

end A087628

/-! ## A087628.P599191996122055432

`A087463(n)+A024493(n)`
-/

namespace A087628.P599191996122055432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087463 n + A024493 n

end

end A087628.P599191996122055432

namespace A087628

/-- `A087463(n)+A024493(n)` -/
def P599191996122055432.Spec : Prop :=
  ∀ n, P599191996122055432.a n = A087628 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P599191996122055432.correct : P599191996122055432.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087628] [A087628.P599191996122055432.a, A087628.P18035021135037374296.a] [A024493, A024493.P11628047555256374901.a, A087463, A087463.P9791416291682124663.a]

end A087628

/-! ## A087628.P738819374819602266

`A092220(n)+A087629(n)`
-/

namespace A087628.P738819374819602266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092220 n + A087629 n

end

end A087628.P738819374819602266

namespace A087628

/-- `A092220(n)+A087629(n)` -/
def P738819374819602266.Spec : Prop :=
  ∀ n, P738819374819602266.a n = A087628 n

/-- Found by the tactic `common_recurrence`. -/
theorem P738819374819602266.correct : P738819374819602266.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087628, Nat.add_sub_cancel, A087628.P738819374819602266.a, A087628.P18035021135037374296.a, A087629, A087629.P13171498929182699475.a, A092220, A092220.P1259677112071512461.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 2, -5, -4, 8] [1, 0, 0, -7, 0, 0, -8] [1] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -1] [1, 0, 0, 1] [1, 0, 0, -8] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 3, -5, 4] [1, 0, 0, -7, 0, 0, -8] [1] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087628

/-! ## A087628.P5079140689609491395

`A024493(n)*A130196(n)`
-/

namespace A087628.P5079140689609491395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024493 n * A130196 n

end

end A087628.P5079140689609491395

namespace A087628

/-- `A024493(n)*A130196(n)` -/
def P5079140689609491395.Spec : Prop :=
  ∀ n, P5079140689609491395.a n = A087628 n

end A087628

/-! ## A087628.P888023453870262291

`lcm(A024493(n), A040000(n))`
-/

namespace A087628.P888023453870262291
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A024493 n) (A040000 n)

end

end A087628.P888023453870262291

namespace A087628

/-- `lcm(A024493(n), A040000(n))` -/
def P888023453870262291.Spec : Prop :=
  ∀ n, (P888023453870262291.a n : ℤ) = A087628 n

end A087628

/-! ## A087628.P6041733191947307981

`xor(A087629(n), A120323(n))`
-/

namespace A087628.P6041733191947307981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A087629 n) (A120323 n)

end

end A087628.P6041733191947307981

namespace A087628

/-- `xor(A087629(n), A120323(n))` -/
def P6041733191947307981.Spec : Prop :=
  ∀ n, P6041733191947307981.a n = A087628 n

end A087628

/-! ## A087628.P16038051404921083027

`A130707(A128834(n)²+n)`
-/

namespace A087628.P16038051404921083027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130707 (A128834 n ^ 2 + (n : ℤ)).toNat

end

end A087628.P16038051404921083027

namespace A087628

/-- `A130707(A128834(n)²+n)` -/
def P16038051404921083027.Spec : Prop :=
  ∀ n, P16038051404921083027.a n = A087628 n

end A087628

/-! ## A087628.P17347835924726903795

`(A011655(n)+1)*A024493(n)`
-/

namespace A087628.P17347835924726903795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A011655 n + 1) * A024493 n

end

end A087628.P17347835924726903795

namespace A087628

/-- `(A011655(n)+1)*A024493(n)` -/
def P17347835924726903795.Spec : Prop :=
  ∀ n, P17347835924726903795.a n = A087628 n

end A087628

/-! ## A087628.P1359508383956606301

`(2-A079978(n))*A024493(n)`
-/

namespace A087628.P1359508383956606301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A079978 n) * A024493 n

end

end A087628.P1359508383956606301

namespace A087628

/-- `(2-A079978(n))*A024493(n)` -/
def P1359508383956606301.Spec : Prop :=
  ∀ n, P1359508383956606301.a n = A087628 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1359508383956606301.correct : P1359508383956606301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087628] [A087628.P1359508383956606301.a, A087628.P18035021135037374296.a] [A024493, A024493.P11628047555256374901.a, A079978, A079978.P10382542118278163374.a]

end A087628

/-! ## A087628.P6129274313488126555

`(A328881(n+1)+A328881(n))*A130196(n)`
-/

namespace A087628.P6129274313488126555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A328881 (n + 1) + A328881 n) * A130196 n

end

end A087628.P6129274313488126555

namespace A087628

/-- `(A328881(n+1)+A328881(n))*A130196(n)` -/
def P6129274313488126555.Spec : Prop :=
  ∀ n, P6129274313488126555.a n = A087628 n

end A087628

/-! ## A087628.P5354592134131953781

`A130707(n+1)/A144110(2*n+1)`
-/

namespace A087628.P5354592134131953781
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130707 (n + 1) : ℚ) / (A144110 (2 * n + 1) : ℚ)

end

end A087628.P5354592134131953781

namespace A087628

/-- `A130707(n+1)/A144110(2*n+1)` -/
def P5354592134131953781.Spec : Prop :=
  ∀ n, P5354592134131953781.a n = (A087628 n : ℚ)

end A087628

/-! ## A087628.P916718218705438974

`A130151(n+1)*A130707(n+1)/A057079(n+1)`
-/

namespace A087628.P916718218705438974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130151 (n + 1) * A130707 (n + 1) : ℚ) / (A057079 (n + 1) : ℚ)

end

end A087628.P916718218705438974

namespace A087628

/-- `A130151(n+1)*A130707(n+1)/A057079(n+1)` -/
def P916718218705438974.Spec : Prop :=
  ∀ n, P916718218705438974.a n = (A087628 n : ℚ)

end A087628

/-!
# A087629: Generalized Jacobsthal sequence.

The programs for A087629, the canonical program `A087629.P13171498929182699475` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087629 has offset 0).

The definition of A087629 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087629.P13171498929182699475

`ogf((1+x+3x^2-5x^3+4x^4)/(1-7x^3-8x^6))`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087629

/-- `ogf((1+x+3x^2-5x^3+4x^4)/(1-7x^3-8x^6))` -/
def P13171498929182699475.Spec : Prop :=
  ∀ n, P13171498929182699475.a n = A087629 n

theorem P13171498929182699475.correct : P13171498929182699475.Spec := by
  intro n
  simp only [A087629]

end A087629

/-! ## A087629.P16324435466734357047

`A133684(2*(n+1)-(1-n²%3))`
-/

namespace A087629.P16324435466734357047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133684 ((2 * (n + 1) : ℤ) - (1 - ((n ^ 2 % 3 : ℕ) : ℤ))).toNat

end

end A087629.P16324435466734357047

namespace A087629

/-- `A133684(2*(n+1)-(1-n²%3))` -/
def P16324435466734357047.Spec : Prop :=
  ∀ n, P16324435466734357047.a n = A087629 n

end A087629

/-! ## A087629.P7296063400555584856

`A087464(n)+A024493(n)`
-/

namespace A087629.P7296063400555584856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087464 n + A024493 n

end

end A087629.P7296063400555584856

namespace A087629

/-- `A087464(n)+A024493(n)` -/
def P7296063400555584856.Spec : Prop :=
  ∀ n, P7296063400555584856.a n = A087629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7296063400555584856.correct : P7296063400555584856.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087629] [A087629.P7296063400555584856.a, A087629.P13171498929182699475.a] [A024493, A024493.P11628047555256374901.a, A087464, A087464.P1843944830637965412.a]

end A087629

/-! ## A087629.P17005553266924421940

`A087463(n)+A078008(n)`
-/

namespace A087629.P17005553266924421940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087463 n + A078008 n

end

end A087629.P17005553266924421940

namespace A087629

/-- `A087463(n)+A078008(n)` -/
def P17005553266924421940.Spec : Prop :=
  ∀ n, P17005553266924421940.a n = A087629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17005553266924421940.correct : P17005553266924421940.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087629] [A087629.P17005553266924421940.a, A087629.P13171498929182699475.a] [A078008, A078008.P1209086084566211837.a, A087463, A087463.P9791416291682124663.a]

end A087629

/-! ## A087629.P262922537121190297

`A087628(n)-A092220(n)`
-/

namespace A087629.P262922537121190297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087628 n - A092220 n

end

end A087629.P262922537121190297

namespace A087629

/-- `A087628(n)-A092220(n)` -/
def P262922537121190297.Spec : Prop :=
  ∀ n, P262922537121190297.a n = A087629 n

/-- Found by the tactic `common_recurrence`. -/
theorem P262922537121190297.correct : P262922537121190297.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087629, Nat.add_sub_cancel, A087629.P262922537121190297.a, A087629.P13171498929182699475.a, A087628, A087628.P18035021135037374296.a, A092220, A092220.P1259677112071512461.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 3, -5, 4] [1, 0, 0, -7, 0, 0, -8] [1] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 1, -1] [1, 0, 0, 1] [1, 0, 0, -8] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 2, -5, -4, 8] [1, 0, 0, -7, 0, 0, -8] [1] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087629

/-! ## A087629.P1100349428021497652

`xor(A087628(n), A120323(n))`
-/

namespace A087629.P1100349428021497652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A087628 n) (A120323 n)

end

end A087629.P1100349428021497652

namespace A087629

/-- `xor(A087628(n), A120323(n))` -/
def P1100349428021497652.Spec : Prop :=
  ∀ n, P1100349428021497652.a n = A087629 n

end A087629

/-! ## A087629.P9932963222822976011

`A078008(n)+A001045(n*A092220(n)²)`
-/

namespace A087629.P9932963222822976011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078008 n + A001045 ((n : ℤ) * A092220 n ^ 2).toNat

end

end A087629.P9932963222822976011

namespace A087629

/-- `A078008(n)+A001045(n*A092220(n)²)` -/
def P9932963222822976011.Spec : Prop :=
  ∀ n, P9932963222822976011.a n = A087629 n

end A087629

/-! ## A087629.P4232623651440346020

`A131531(n+1)+A087628(n)-A131531(n+2)`
-/

namespace A087629.P4232623651440346020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131531 (n + 1) + (A087628 n - A131531 (n + 2))

end

end A087629.P4232623651440346020

namespace A087629

/-- `A131531(n+1)+A087628(n)-A131531(n+2)` -/
def P4232623651440346020.Spec : Prop :=
  ∀ n, P4232623651440346020.a n = A087629 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4232623651440346020.correct : P4232623651440346020.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087629, Nat.add_sub_cancel, A087629.P4232623651440346020.a, A087629.P13171498929182699475.a, A087628, A087628.P18035021135037374296.a, A131531, A131531.P448822105028567874.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 3, -5, 4] [1, 0, 0, -7, 0, 0, -8] [1] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 0, 1] [1, 0, 0, 1] [1, 0, 0, -8] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, 0, 1] [1, 0, 0, 1] [1, 0, 0, -8] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 2, 2, -5, -4, 8] [1, 0, 0, -7, 0, 0, -8] [1] [1, 0, 0, -7, 0, 0, -8] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087629

/-! ## A087629.P13426279617979678883

`A087463(n)+Δ[A001045(n)]`
-/

namespace A087629.P13426279617979678883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087463 n + (f1 (n + 1) - f1 n)

end

end A087629.P13426279617979678883

namespace A087629

/-- `A087463(n)+Δ[A001045(n)]` -/
def P13426279617979678883.Spec : Prop :=
  ∀ n, P13426279617979678883.a n = A087629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13426279617979678883.correct : P13426279617979678883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087629] [A087629.P13426279617979678883.f1, A087629.P13426279617979678883.a, A087629.P13171498929182699475.a] [A001045, A001045.P7867134490160464591.a, A087463, A087463.P9791416291682124663.a]

end A087629

/-! ## A087629.P15633945263189876165

`A001045(n+1)+A087463(n)-A001045(n)`
-/

namespace A087629.P15633945263189876165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) + (A087463 n - A001045 n)

end

end A087629.P15633945263189876165

namespace A087629

/-- `A001045(n+1)+A087463(n)-A001045(n)` -/
def P15633945263189876165.Spec : Prop :=
  ∀ n, P15633945263189876165.a n = A087629 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15633945263189876165.correct : P15633945263189876165.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087629] [A087629.P15633945263189876165.a, A087629.P13171498929182699475.a] [A001045, A001045.P7867134490160464591.a, A087463, A087463.P9791416291682124663.a]

end A087629

/-! ## A087629.P16263527943504150804

`A001045(n+1)-A001045(n*A079978(n))`
-/

namespace A087629.P16263527943504150804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (n + 1) - A001045 ((n : ℤ) * A079978 n).toNat

end

end A087629.P16263527943504150804

namespace A087629

/-- `A001045(n+1)-A001045(n*A079978(n))` -/
def P16263527943504150804.Spec : Prop :=
  ∀ n, P16263527943504150804.a n = A087629 n

end A087629

/-! ## A087629.P17032115131329812894

`(A131556(n+1)-A078008(n+1))/A131556(2*n+1)`
-/

namespace A087629.P17032115131329812894
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A131556 (n + 1) - A078008 (n + 1) : ℚ) / (A131556 (2 * n + 1) : ℚ)

end

end A087629.P17032115131329812894

namespace A087629

/-- `(A131556(n+1)-A078008(n+1))/A131556(2*n+1)` -/
def P17032115131329812894.Spec : Prop :=
  ∀ n, P17032115131329812894.a n = (A087629 n : ℚ)

end A087629

/-!
# A087630: Number of n-digit primes ending in 1 in base 10.

The programs for A087630, there is no canonical definition to state claims against.
-/

/-! ## A087630.P12758311322600984608

`Δ[A073505(round(sqrt(n²+1)))]`
-/

namespace A087630.P12758311322600984608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073505 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087630.P12758311322600984608

/-! ## A087630.P8582574214935754824

`record[Δ[A073505(∑[log2(gcd(2, n))])]]`
-/

namespace A087630.P8582574214935754824
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073505 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f3 j)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087630.P8582574214935754824

/-! ## A087630.P7524470162167105018

`record[Δ[A073505(∑[char[3*n]])]]`
-/

namespace A087630.P7524470162167105018
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = n then 1 else 0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073505 (∑ j ∈ Finset.range (n + 1), f3 j)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087630.P7524470162167105018

/-! ## A087630.P7964610034868239406

`A073505(n+1)-A073505(round(sqrt(n²+1)))`
-/

namespace A087630.P7964610034868239406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073505 (n + 1) - A073505 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A087630.P7964610034868239406

/-!
# A087631: Number of n-digit primes ending in 3 in base 10.

The programs for A087631, there is no canonical definition to state claims against.
-/

/-! ## A087631.P458995002411291396

`Δ[A073506(A028310(n))%A001091(n)]`
-/

namespace A087631.P458995002411291396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A073506 (A028310 n).toNat) (A001091 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087631.P458995002411291396

/-!
# A087632: Number of n-digit primes ending in 7 in base 10.

The programs for A087632, there is no canonical definition to state claims against.
-/

/-! ## A087632.P15296231138506236871

`A305502(A103295(3*n+1))+A103295(3*n+1)`
-/

namespace A087632.P15296231138506236871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305502 (A103295 (3 * n + 1)).toNat + A103295 (3 * n + 1)

end

end A087632.P15296231138506236871

/-!
# A087633: Number of n-digit primes ending in 9 in base 10.

The programs for A087633, there is no canonical definition to state claims against.
-/

/-! ## A087633.P13549871664659987665

`Δ[A073508(round(sqrt(n²+1)))]`
-/

namespace A087633.P13549871664659987665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087633.P13549871664659987665

/-! ## A087633.P2305208330393768330

`record[Δ[A073508(A005041(n))]]`
-/

namespace A087633.P2305208330393768330
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (A005041 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087633.P2305208330393768330

/-! ## A087633.P4770498414466249439

`record[Δ[A073508(A005378(n))]]`
-/

namespace A087633.P4770498414466249439
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (A005378 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087633.P4770498414466249439

/-! ## A087633.P7822581101389863089

`record[Δ[A073508(A008619(n))]]`
-/

namespace A087633.P7822581101389863089
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073508 (A008619 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087633.P7822581101389863089

/-!
# A087634: Primes p such that the equation phi(x) = 4p has a solution, where phi is the totient function.

The programs for A087634, there is no canonical definition to state claims against.
-/

/-! ## A087634.P645349190576997543

`∪[A005384(n+1), A023212(n+1)]`
-/

namespace A087634.P645349190576997543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005384 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A087634.P645349190576997543

/-! ## A087634.P14085609397876772011

`∪[A176045(n+1)-1, A023212(n+1)]`
-/

namespace A087634.P14085609397876772011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176045 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A087634.P14085609397876772011

/-! ## A087634.P15624920380700993592

`p?[A006093(n+1)+A000010(A117673(n+1))]`
-/

namespace A087634.P15624920380700993592
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + A000010 (A117673 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087634.P15624920380700993592

/-! ## A087634.P2578337927679400724

`record[A000040(n+1)/A000045(A117673(n+1))]`
-/

namespace A087634.P2578337927679400724
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000040 (n + 1) : ℚ) / (A000045 (A117673 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087634.P2578337927679400724

/-! ## A087634.P9192197529182243461

`record[A006530(A000010(or(2, n)+3))]`
-/

namespace A087634.P9192197529182243461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000010 (Nat.lor 2 n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087634.P9192197529182243461

/-! ## A087634.P15250937612370979032

`record[A006530(A000010(lcm(2, n+1)+3))]`
-/

namespace A087634.P15250937612370979032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000010 (Nat.lcm 2 (n + 1) + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087634.P15250937612370979032

/-! ## A087634.P15216059348377376229

`record[A006530(A000010(xor(2, n)+2*n+3))]`
-/

namespace A087634.P15216059348377376229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000010 (Nat.xor 2 n + 2 * n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087634.P15216059348377376229

/-! ## A087634.P1347305306086827636

`record[A006530(A000010((n+1)*(n%2+2)+3))]`
-/

namespace A087634.P1347305306086827636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000010 ((n + 1) * (n % 2 + 2) + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087634.P1347305306086827636

/-! ## A087634.P1749525736171499873

`p?[A000217(A002180(n+2))%A002180(n+2)]`
-/

namespace A087634.P1749525736171499873
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (A002180 (n + 2)).toNat) (A002180 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087634.P1749525736171499873

/-! ## A087634.P6686677535901528030

`p?[(n+2)*A000010(A016014(n+2))]`
-/

namespace A087634.P6686677535901528030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) * A000010 (A016014 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087634.P6686677535901528030

/-! ## A087634.P8408841930718511153

`p?[A000040(n+1)*A336280(A035096(n+1))]`
-/

namespace A087634.P8408841930718511153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A336280 (A035096 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087634.P8408841930718511153

/-! ## A087634.P13520497737004843140

`p?[record[A078898(A055034(n+1))]]`
-/

namespace A087634.P13520497737004843140
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078898 (A055034 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A087634.P13520497737004843140

/-!
# A087635: a(n) = S(n,3) where S(n,m) = Sum_{k=0..n} binomial(n,k)*Fibonacci(m*k).

The programs for A087635, the canonical program `A087635.P8404651295654569747` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087635 has offset 0).

The definition of A087635 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087635.P14036103365702880314

`ogf(2x/(1-6x+4x^2))`
-/

namespace A087635.P14036103365702880314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -6, 4] n

end

end A087635.P14036103365702880314

namespace A087635

/-- `ogf(2x/(1-6x+4x^2))` -/
def P14036103365702880314.Spec : Prop :=
  ∀ n, P14036103365702880314.a n = A087635 n

/-- Found by the tactic `generating_function`. -/
theorem P14036103365702880314.correct : P14036103365702880314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087635, Nat.add_sub_cancel, A087635.P14036103365702880314.a, A087635.P8404651295654569747.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087635

/-! ## A087635.P8404651295654569747

`6*a(n-1)-4*a(n-2)` with `a(0)=0, a(1)=2`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087635

/-- `6*a(n-1)-4*a(n-2)` -/
def P8404651295654569747.Spec : Prop :=
  ∀ n, P8404651295654569747.a n = A087635 n

theorem P8404651295654569747.correct : P8404651295654569747.Spec := by
  intro n
  simp only [A087635]

end A087635

/-! ## A087635.P1220098926324847216

`2*A084326(n)`
-/

namespace A087635.P1220098926324847216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A084326 n

end

end A087635.P1220098926324847216

namespace A087635

/-- `2*A084326(n)` -/
def P1220098926324847216.Spec : Prop :=
  ∀ n, P1220098926324847216.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1220098926324847216.correct : P1220098926324847216.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P1220098926324847216.a, A087635.P8404651295654569747.a] [A084326, A084326.P16392447023451147105.a]

end A087635

/-! ## A087635.P6107792788169920033

`2^n*A000045(2*n)`
-/

namespace A087635.P6107792788169920033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A000045 (2 * n)

end

end A087635.P6107792788169920033

namespace A087635

/-- `2^n*A000045(2*n)` -/
def P6107792788169920033.Spec : Prop :=
  ∀ n, P6107792788169920033.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6107792788169920033.correct : P6107792788169920033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P6107792788169920033.a, A087635.P8404651295654569747.a] [A000045, A000045.P11838749114346432762.a]

end A087635

/-! ## A087635.P954482041788503595

`round((2*(ϕ+1))^n/sqrt(5))`
-/

namespace A087635.P954482041788503595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((2 * (Real.goldenRatio + 1)) ^ n / Real.sqrt (5 : ℝ))

end

end A087635.P954482041788503595

namespace A087635

/-- `round((2*(ϕ+1))^n/sqrt(5))` -/
def P954482041788503595.Spec : Prop :=
  ∀ n, P954482041788503595.a n = A087635 n

end A087635

/-! ## A087635.P1694749379710166506

`∑[round((sqrt(5)+3)*a(n-1))]` with `a(0)=0, a(1)=2`
-/

namespace A087635.P1694749379710166506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  SequenceMachineLib.roundAway ((Real.sqrt (5 : ℝ) + 3) * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087635.P1694749379710166506

namespace A087635

/-- `∑[round((sqrt(5)+3)*a(n-1))]` -/
def P1694749379710166506.Spec : Prop :=
  ∀ n, P1694749379710166506.a n = A087635 n

end A087635

/-! ## A087635.P2412882904467125273

`2*ceil(ϕ*ϕ*a(n-1))` with `a(0)=0, a(1)=2`
-/

namespace A087635.P2412882904467125273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  2 * ⌈Real.goldenRatio * (Real.goldenRatio * (a (n - 1) : ℝ))⌉

end

end A087635.P2412882904467125273

namespace A087635

/-- `2*ceil(ϕ*ϕ*a(n-1))` -/
def P2412882904467125273.Spec : Prop :=
  ∀ n, P2412882904467125273.a n = A087635 n

end A087635

/-! ## A087635.P14836491862478185391

`∑[2*round(ϕ²*a(n-1))]` with `a(0)=0, a(1)=2`
-/

namespace A087635.P14836491862478185391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 * SequenceMachineLib.roundAway (Real.goldenRatio ^ 2 * (f1 (n - 1) : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087635.P14836491862478185391

namespace A087635

/-- `∑[2*round(ϕ²*a(n-1))]` -/
def P14836491862478185391.Spec : Prop :=
  ∀ n, P14836491862478185391.a n = A087635 n

end A087635

/-! ## A087635.P9109643392237566221

`∑[2*round(a(n-1)/(2-ϕ))]` with `a(0)=0, a(1)=2`
-/

namespace A087635.P9109643392237566221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  2 * SequenceMachineLib.roundAway ((f1 (n - 1) : ℝ) / (2 - Real.goldenRatio))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087635.P9109643392237566221

namespace A087635

/-- `∑[2*round(a(n-1)/(2-ϕ))]` -/
def P9109643392237566221.Spec : Prop :=
  ∀ n, P9109643392237566221.a n = A087635 n

end A087635

/-! ## A087635.P17537973635743526915

`2^n*A001906(n)`
-/

namespace A087635.P17537973635743526915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A001906 n

end

end A087635.P17537973635743526915

namespace A087635

/-- `2^n*A001906(n)` -/
def P17537973635743526915.Spec : Prop :=
  ∀ n, P17537973635743526915.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17537973635743526915.correct : P17537973635743526915.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P17537973635743526915.a, A087635.P8404651295654569747.a] [A001906, A001906.P15149022156944616941.a]

end A087635

/-! ## A087635.P678765458089367107

`(∑[A082761(n)]-1)/2`
-/

namespace A087635.P678765458089367107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082761 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j - 1 : ℤ) : ℚ) / 2

end

end A087635.P678765458089367107

namespace A087635

/-- `(∑[A082761(n)]-1)/2` -/
def P678765458089367107.Spec : Prop :=
  ∀ n, P678765458089367107.a n = (A087635 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P678765458089367107.correct : P678765458089367107.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P678765458089367107.f1, A087635.P678765458089367107.a, A087635.P8404651295654569747.a] [A082761, A082761.P12374787569396649815.a]

end A087635

/-! ## A087635.P1651665953088194059

`∑{#}[n, C(n, #)*A014445(#)]`
-/

namespace A087635.P1651665953088194059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A014445 k

end

end A087635.P1651665953088194059

namespace A087635

/-- `∑{#}[n, C(n, #)*A014445(#)]` -/
def P1651665953088194059.Spec : Prop :=
  ∀ n, P1651665953088194059.a n = A087635 n

end A087635

/-! ## A087635.P162222513185939517

`∑{#}[n, C(n, #)*A000045(3*#)]`
-/

namespace A087635.P162222513185939517
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A000045 (3 * k)

end

end A087635.P162222513185939517

namespace A087635

/-- `∑{#}[n, C(n, #)*A000045(3*#)]` -/
def P162222513185939517.Spec : Prop :=
  ∀ n, P162222513185939517.a n = A087635 n

end A087635

/-! ## A087635.P8393537799872194289

`A000045(Δ[n²]-1)/2^-n`
-/

namespace A087635.P8393537799872194289
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1).toNat : ℚ) / (2 : ℚ) ^ (-(n : ℤ) : ℤ)

end

end A087635.P8393537799872194289

namespace A087635

/-- `A000045(Δ[n²]-1)/2^-n` -/
def P8393537799872194289.Spec : Prop :=
  ∀ n, P8393537799872194289.a n = (A087635 n : ℚ)

end A087635

/-! ## A087635.P4234321918966177608

`A000045(n)*A087131(n)`
-/

namespace A087635.P4234321918966177608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n * A087131 n

end

end A087635.P4234321918966177608

namespace A087635

/-- `A000045(n)*A087131(n)` -/
def P4234321918966177608.Spec : Prop :=
  ∀ n, P4234321918966177608.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4234321918966177608.correct : P4234321918966177608.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P4234321918966177608.a, A087635.P8404651295654569747.a] [A000045, A000045.P11838749114346432762.a, A087131, A087131.P12842770828918022610.a, A000032, A000032.P8352177345629330861.a]

end A087635

/-! ## A087635.P6764357346665976363

`A000032(n)*A103435(n)`
-/

namespace A087635.P6764357346665976363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 n * A103435 n

end

end A087635.P6764357346665976363

namespace A087635

/-- `A000032(n)*A103435(n)` -/
def P6764357346665976363.Spec : Prop :=
  ∀ n, P6764357346665976363.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6764357346665976363.correct : P6764357346665976363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P6764357346665976363.a, A087635.P8404651295654569747.a] [A000032, A000032.P8352177345629330861.a, A103435, A103435.P5733607655013083088.a, A000045, A000045.P11838749114346432762.a]

end A087635

/-! ## A087635.P4156546592371677001

`A001906(n)*A155559(n)`
-/

namespace A087635.P4156546592371677001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n * A155559 n

end

end A087635.P4156546592371677001

namespace A087635

/-- `A001906(n)*A155559(n)` -/
def P4156546592371677001.Spec : Prop :=
  ∀ n, P4156546592371677001.a n = A087635 n

end A087635

/-! ## A087635.P8347926796441371058

`A001906(n)*A171449(n)`
-/

namespace A087635.P8347926796441371058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n * A171449 n

end

end A087635.P8347926796441371058

namespace A087635

/-- `A001906(n)*A171449(n)` -/
def P8347926796441371058.Spec : Prop :=
  ∀ n, P8347926796441371058.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8347926796441371058.correct : P8347926796441371058.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P8347926796441371058.a, A087635.P8404651295654569747.a] [A001906, A001906.P15149022156944616941.a, A171449, A171449.P7216295599149660589.a]

end A087635

/-! ## A087635.P1212900911914300859

`A001906(n)*A171559(n)`
-/

namespace A087635.P1212900911914300859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n * A171559 n

end

end A087635.P1212900911914300859

namespace A087635

/-- `A001906(n)*A171559(n)` -/
def P1212900911914300859.Spec : Prop :=
  ∀ n, P1212900911914300859.a n = A087635 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1212900911914300859.correct : P1212900911914300859.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087635] [A087635.P1212900911914300859.a, A087635.P8404651295654569747.a] [A001906, A001906.P15149022156944616941.a, A171559, A171559.P874109426277526269.a]

end A087635

/-! ## A087635.P5115989744461944386

`A088305(n)*A155559(n)`
-/

namespace A087635.P5115989744461944386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 n * A155559 n

end

end A087635.P5115989744461944386

namespace A087635

/-- `A088305(n)*A155559(n)` -/
def P5115989744461944386.Spec : Prop :=
  ∀ n, P5115989744461944386.a n = A087635 n

end A087635

/-!
# A087636: Number of n-digit lunar primes.

The programs for A087636, there is no canonical definition to state claims against.
-/

/-! ## A087636.P9849061675634959158

`Δ[A087638(floor(acot(n)+n))]`
-/

namespace A087636.P9849061675634959158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087638 ⌊SequenceMachineLib.acot (n : ℝ) + (n : ℝ)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087636.P9849061675634959158

/-! ## A087636.P16018680266454557107

`Δ[A087638(round(sqrt(n²+1)))]`
-/

namespace A087636.P16018680266454557107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087638 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087636.P16018680266454557107

/-! ## A087636.P7591960204524527318

`record[Δ[A087638(A003105(n))]]`
-/

namespace A087636.P7591960204524527318
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087638 (A003105 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087636.P7591960204524527318

/-! ## A087636.P13873268812916637415

`record[Δ[A087638(A005378(n))]]`
-/

namespace A087636.P13873268812916637415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087638 (A005378 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087636.P13873268812916637415

/-!
# A087638: Number of lunar primes with <= n digits.

The programs for A087638, there is no canonical definition to state claims against.
-/

/-! ## A087638.P10603133833644186493

`∑[A087636(1+n)]`
-/

namespace A087638.P10603133833644186493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087636 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087638.P10603133833644186493

/-! ## A087638.P2006193717197936373

`∑[record[A087636(A000119(n))]]`
-/

namespace A087638.P2006193717197936373
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087636 (A000119 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087638.P2006193717197936373

/-! ## A087638.P3047642961507572582

`∑[record[A087636(A020986(n))]]`
-/

namespace A087638.P3047642961507572582
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087636 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087638.P3047642961507572582

/-! ## A087638.P11562332345542251669

`∑[record[A087636(A028920(n))]]`
-/

namespace A087638.P11562332345542251669
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087636 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087638.P11562332345542251669

/-! ## A087638.P608944880359845115

`∑[record[A087636(A051801(n))]]`
-/

namespace A087638.P608944880359845115
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087636 (A051801 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087638.P608944880359845115

/-!
# A087639: E.g.f.: Product_{m >= 1} (1+x^(2*m)/(2*m)) (even powers only).

The programs for A087639, there is no canonical definition to state claims against.
-/

/-! ## A087639.P4051034976091303760

`A067348(2*a(n-1))/2*n/2` with `a(0)=1, a(1)=1`
-/

namespace A087639.P4051034976091303760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  (A067348 (SequenceMachineLib.roundAway (2 * a (n - 1))).toNat : ℚ) / 2 * ((n : ℚ) / 2)

end

end A087639.P4051034976091303760

/-!
# A087640: To obtain a(n+1), take the square of the n-th partial sum, minus the sum of the first n squared terms, then divide this difference by a(n); for all n>1, starting with a(0)=1, a(1)=1.

The programs for A087640, the canonical program `A087640.P1929482107389768452` is in `Seq.B000.C016`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087640 has offset 0).

The definition of A087640 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087640.P6046966645417321969

`ogf((1-2x^2+x^3)/(1-x-3x^2+x^3))`
-/

namespace A087640.P6046966645417321969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -2, 1] [1, -1, -3, 1] n

end

end A087640.P6046966645417321969

namespace A087640

/-- `ogf((1-2x^2+x^3)/(1-x-3x^2+x^3))` -/
def P6046966645417321969.Spec : Prop :=
  ∀ n, P6046966645417321969.a n = A087640 n

/-- Found by the tactic `generating_function`. -/
theorem P6046966645417321969.correct : P6046966645417321969.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087640, Nat.add_sub_cancel, A087640.P6046966645417321969.a, A087640.P1929482107389768452.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A087640

/-! ## A087640.P1929482107389768452

`a(n-1)+3*a(n-2)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`

The canonical program, it is in `Seq.B000.C016`.
-/

namespace A087640

/-- `a(n-1)+3*a(n-2)-a(n-3)` -/
def P1929482107389768452.Spec : Prop :=
  ∀ n, P1929482107389768452.a n = A087640 n

theorem P1929482107389768452.correct : P1929482107389768452.Spec := by
  intro n
  simp only [A087640]

end A087640

/-! ## A087640.P1891113353539178930

`A087955(n)-A052973(abs(A023443(n)))`
-/

namespace A087640.P1891113353539178930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 n - A052973 |A023443 n|.toNat

end

end A087640.P1891113353539178930

namespace A087640

/-- `A087955(n)-A052973(abs(A023443(n)))` -/
def P1891113353539178930.Spec : Prop :=
  ∀ n, P1891113353539178930.a n = A087640 n

end A087640

/-! ## A087640.P16316190988798216266

`A307464(A028310(n)+1)-A307464(n)`
-/

namespace A087640.P16316190988798216266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307464 (A028310 n + 1).toNat - A307464 n

end

end A087640.P16316190988798216266

namespace A087640

/-- `A307464(A028310(n)+1)-A307464(n)` -/
def P16316190988798216266.Spec : Prop :=
  ∀ n, P16316190988798216266.a n = A087640 n

end A087640

/-! ## A087640.P1379378150270072223

`A087955(n)+A087955(n)-A087956(n)`
-/

namespace A087640.P1379378150270072223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 n + (A087955 n - A087956 n)

end

end A087640.P1379378150270072223

namespace A087640

/-- `A087955(n)+A087955(n)-A087956(n)` -/
def P1379378150270072223.Spec : Prop :=
  ∀ n, P1379378150270072223.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1379378150270072223.correct : P1379378150270072223.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P1379378150270072223.a, A087640.P1929482107389768452.a] [A087955, A087955.P9460918835038591028.a, A087956, A087956.P8434398680015199315.a]

end A087640

/-! ## A087640.P11959683853722164126

`A087955(n)+A087957(n)-A087958(n)`
-/

namespace A087640.P11959683853722164126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 n + (A087957 n - A087958 n)

end

end A087640.P11959683853722164126

namespace A087640

/-- `A087955(n)+A087957(n)-A087958(n)` -/
def P11959683853722164126.Spec : Prop :=
  ∀ n, P11959683853722164126.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11959683853722164126.correct : P11959683853722164126.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P11959683853722164126.a, A087640.P1929482107389768452.a] [A087955, A087955.P9460918835038591028.a, A087957, A087957.P6064242303343854697.a, A087958, A087958.P16216986198877529809.a]

end A087640

/-! ## A087640.P5380717814695385777

`A087956(n)+A087956(n)-A087958(n)`
-/

namespace A087640.P5380717814695385777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087956 n + (A087956 n - A087958 n)

end

end A087640.P5380717814695385777

namespace A087640

/-- `A087956(n)+A087956(n)-A087958(n)` -/
def P5380717814695385777.Spec : Prop :=
  ∀ n, P5380717814695385777.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5380717814695385777.correct : P5380717814695385777.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P5380717814695385777.a, A087640.P1929482107389768452.a] [A087956, A087956.P8434398680015199315.a, A087958, A087958.P16216986198877529809.a]

end A087640

/-! ## A087640.P11578814405312201072

`A052973(n)+A087955(n)-A382683(n)`
-/

namespace A087640.P11578814405312201072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052973 n + (A087955 n - A382683 n)

end

end A087640.P11578814405312201072

namespace A087640

/-- `A052973(n)+A087955(n)-A382683(n)` -/
def P11578814405312201072.Spec : Prop :=
  ∀ n, P11578814405312201072.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11578814405312201072.correct : P11578814405312201072.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P11578814405312201072.a, A087640.P1929482107389768452.a] [A052973, A052973.P1180101383176060526.a, A087955, A087955.P9460918835038591028.a, A382683, A382683.P2330308060744285315.a]

end A087640

/-! ## A087640.P10997898061584257212

`A087955(n)-(A087957(n)-A087956(n))`
-/

namespace A087640.P10997898061584257212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087955 n - (A087957 n - A087956 n)

end

end A087640.P10997898061584257212

namespace A087640

/-- `A087955(n)-(A087957(n)-A087956(n))` -/
def P10997898061584257212.Spec : Prop :=
  ∀ n, P10997898061584257212.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10997898061584257212.correct : P10997898061584257212.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P10997898061584257212.a, A087640.P1929482107389768452.a] [A087955, A087955.P9460918835038591028.a, A087956, A087956.P8434398680015199315.a, A087957, A087957.P6064242303343854697.a]

end A087640

/-! ## A087640.P11365545786062670788

`2*A087955(n)-A087956(n)`
-/

namespace A087640.P11365545786062670788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087955 n - A087956 n

end

end A087640.P11365545786062670788

namespace A087640

/-- `2*A087955(n)-A087956(n)` -/
def P11365545786062670788.Spec : Prop :=
  ∀ n, P11365545786062670788.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11365545786062670788.correct : P11365545786062670788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P11365545786062670788.a, A087640.P1929482107389768452.a] [A087955, A087955.P9460918835038591028.a, A087956, A087956.P8434398680015199315.a]

end A087640

/-! ## A087640.P15957800116523249988

`2*A087956(n)-A087958(n)`
-/

namespace A087640.P15957800116523249988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A087956 n - A087958 n

end

end A087640.P15957800116523249988

namespace A087640

/-- `2*A087956(n)-A087958(n)` -/
def P15957800116523249988.Spec : Prop :=
  ∀ n, P15957800116523249988.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15957800116523249988.correct : P15957800116523249988.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P15957800116523249988.a, A087640.P1929482107389768452.a] [A087956, A087956.P8434398680015199315.a, A087958, A087958.P16216986198877529809.a]

end A087640

/-! ## A087640.P2994766868572788025

`Δ[A307464(n)%A307464(n+1)]`
-/

namespace A087640.P2994766868572788025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307464 n) (A307464 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087640.P2994766868572788025

namespace A087640

/-- `Δ[A307464(n)%A307464(n+1)]` -/
def P2994766868572788025.Spec : Prop :=
  ∀ n, P2994766868572788025.a n = A087640 n

end A087640

/-! ## A087640.P6385878398446496197

`A040000(n)*A087955(n)-A052973(n+1)`
-/

namespace A087640.P6385878398446496197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A087955 n - A052973 (n + 1)

end

end A087640.P6385878398446496197

namespace A087640

/-- `A040000(n)*A087955(n)-A052973(n+1)` -/
def P6385878398446496197.Spec : Prop :=
  ∀ n, P6385878398446496197.a n = A087640 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6385878398446496197.correct : P6385878398446496197.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087640] [A087640.P6385878398446496197.a, A087640.P1929482107389768452.a] [A040000, A040000.P13981935369101830614.a, A052973, A052973.P1180101383176060526.a, A087955, A087955.P9460918835038591028.a]

end A087640

/-! ## A087640.P14612886457858558863

`Δ[A307464(n)%A030186(n)]`
-/

namespace A087640.P14612886457858558863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A307464 n) (A030186 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A087640.P14612886457858558863

namespace A087640

/-- `Δ[A307464(n)%A030186(n)]` -/
def P14612886457858558863.Spec : Prop :=
  ∀ n, P14612886457858558863.a n = A087640 n

end A087640

/-!
# A087641: Start of the first sequence of exactly n consecutive pairs of twin primes.

The programs for A087641, there is no canonical definition to state claims against.
-/

/-! ## A087641.P12311318346276065198

`A069472(n+1)%A069472(A178867(3*n+5))`
-/

namespace A087641.P12311318346276065198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A069472 (n + 1)) (A069472 (A178867 (3 * n + 5)).toNat)

end

end A087641.P12311318346276065198

/-!
# A087642: Sequence of squarefree n such that Q(sqrt(n)) has no element with a fully periodical continued fraction of period 1.

The programs for A087642, there is no canonical definition to state claims against.
-/

/-! ## A087642.P7503832909428090173

`record[A007913(A206586(n+1))]`
-/

namespace A087642.P7503832909428090173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007913 (A206586 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087642.P7503832909428090173

/-! ## A087642.P15227586070097383453

`record[A007947(A206587(2+n))]`
-/

namespace A087642.P15227586070097383453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A206587 (2 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087642.P15227586070097383453

/-! ## A087642.P16218919687180775797

`filter[A206586(1+n), A000688(#)]`
-/

namespace A087642.P16218919687180775797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000688 (f1 j).toNat = 1) n)

end

end A087642.P16218919687180775797

/-! ## A087642.P2215641843814738572

`filter[A206586(1+n), A008966(#)]`
-/

namespace A087642.P2215641843814738572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A087642.P2215641843814738572

/-! ## A087642.P8315986677083617874

`filter[A206587(n+2), A008966(#)]`
-/

namespace A087642.P8315986677083617874
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206587 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A008966 (f1 j).toNat = 1) n)

end

end A087642.P8315986677083617874

/-! ## A087642.P12334226492544316141

`record[A007947(A206586(n+1)²)]`
-/

namespace A087642.P12334226492544316141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A206586 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087642.P12334226492544316141

/-! ## A087642.P389937103421051974

`∩[A005117(n+1), A206586(n+1)]`
-/

namespace A087642.P389937103421051974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005117 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087642.P389937103421051974

/-! ## A087642.P4120962622232682481

`∩[A144338(n+1), A206586(n+1)]`
-/

namespace A087642.P4120962622232682481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087642.P4120962622232682481

/-! ## A087642.P2973009229017206881

`∩[A144338(n+1), A206587(n+1)]`
-/

namespace A087642.P2973009229017206881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144338 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206587 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087642.P2973009229017206881

/-! ## A087642.P3084294446431142986

`∩[A167207(n+1), A206586(n+1)]`
-/

namespace A087642.P3084294446431142986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167207 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206586 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087642.P3084294446431142986

/-!
# A087643: Nonsquare positive integers n such that the fundamental unit of quadratic field Q(sqrt(n)) has norm 1.

The programs for A087643, there is no canonical definition to state claims against.
-/

/-! ## A087643.P16982883402187356500

`lt[A383898(n+1), 0]+1`
-/

namespace A087643.P16982883402187356500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383898 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A087643.P16982883402187356500

/-! ## A087643.P10452257398247851682

`comp[∪[A172000(1+n), n²]]`
-/

namespace A087643.P10452257398247851682
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172000 (1 + n)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = x) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A087643.P10452257398247851682

/-! ## A087643.P9305754881572229538

`comp[A245226(1+n)-1]+1`
-/

namespace A087643.P9305754881572229538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245226 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A087643.P9305754881572229538

/-! ## A087643.P4023012971280459192

`comp[∪[n*n, A172000(n+1)]]`
-/

namespace A087643.P4023012971280459192
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172000 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A087643.P4023012971280459192

/-! ## A087643.P2048744153510467690

`∪[A022544(n+1), ∑[a(n-1)+12]]` with `a(0)=11`
-/

namespace A087643.P2048744153510467690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022544 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.rec [11] fun n f3 =>
  f3 (n - 1) + 12

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A087643.P2048744153510467690

/-! ## A087643.P15280928518890442157

`comp[A069011(comp[floor((4^n+3)*(ϕ+3))])]`
-/

namespace A087643.P15280928518890442157
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(4 ^ n + 3 : ℝ) * (Real.goldenRatio + 3)⌋

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A087643.P15280928518890442157

/-! ## A087643.P14837166833608109260

`comp[A001481(comp[n*(3^n+3*(1-2^n))])]`
-/

namespace A087643.P14837166833608109260
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * ((3 ^ n : ℤ) + 3 * (1 - (2 ^ n : ℤ)))

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001481 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A087643.P14837166833608109260

/-! ## A087643.P8111913043848225213

`comp[A326922(or(n, A326922(n)))]`
-/

namespace A087643.P8111913043848225213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326922 (Int.lor (n : ℤ) (A326922 n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A087643.P8111913043848225213

/-! ## A087643.P8869539904389371985

`∪[A046425(n), comp[A048147(n)]]`
-/

namespace A087643.P8869539904389371985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046425 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048147 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A087643.P8869539904389371985

/-! ## A087643.P7365356469917443612

`∪[A046425(n), comp[A069011(n)]]`
-/

namespace A087643.P7365356469917443612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046425 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069011 n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = x) n

end

end A087643.P7365356469917443612

/-!
# A087644: Triangle T(n,k) (n >= 2, 1 <= k <= n) read by rows: (1/2) times number of linearly inducible orderings of n points in k-dimensional Euclidean space.

The programs for A087644, there is no canonical definition to state claims against.
-/

/-! ## A087644.P17316155003578722315

`(1+row(n+1))*T(n-1,k-1)+T(n-1,k)` with `a(0)=1`
-/

namespace A087644.P17316155003578722315
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + SequenceMachineLib.triRow (n + 1)) * SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n

end

end A087644.P17316155003578722315

/-! ## A087644.P6330125846992814675

`A071223(2+n)/2`
-/

namespace A087644.P6330125846992814675
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A071223 (2 + n) : ℚ) / 2

end

end A087644.P6330125846992814675

/-! ## A087644.P15615400621046564092

`A014682(A071223(n+2))`
-/

namespace A087644.P15615400621046564092
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A071223 (n + 2)).toNat

end

end A087644.P15615400621046564092

/-! ## A087644.P10334499481403722360

`A001281(A071223(n+2))`
-/

namespace A087644.P10334499481403722360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A071223 (n + 2)).toNat

end

end A087644.P10334499481403722360

/-! ## A087644.P4685214762411746985

`A387584(A366399(n+1))`
-/

namespace A087644.P4685214762411746985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A387584 (A366399 (n + 1)).toNat

end

end A087644.P4685214762411746985

/-!
# A087645: Third column of A071223.

The programs for A087645, the canonical program `A087645.P8033487295196302795` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087645 has offset 2).

The definition of A087645 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087645.P4958770834206011870

`ogf((2-4x+14x^2-8x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A087645.P4958770834206011870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -4, 14, -8, 2] [1, -5, 10, -10, 5, -1] n

end

end A087645.P4958770834206011870

namespace A087645

/-- `ogf((2-4x+14x^2-8x^3+2x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4958770834206011870.Spec : Prop :=
  ∀ n, P4958770834206011870.a n = A087645 (n + 2)

/-- Found by the tactic `common_recurrence`. -/
theorem P4958770834206011870.correct : P4958770834206011870.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A087645, Nat.add_sub_cancel, A087645.P4958770834206011870.a, A087645.P8033487295196302795.a, A052149, A052149.P2587543419330662188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [2, -4, 14, -8, 2] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A087645

/-! ## A087645.P17713053482004489716

`(3*(n+2)^4-10*(n+2)^3+9*(n+2)²-2*(n+2)+24)/12`
-/

namespace A087645.P17713053482004489716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * (n + 2) ^ 4 : ℤ) - (10 * (n + 2) ^ 3 : ℤ) + (9 * (n + 2) ^ 2 : ℤ) - (2 * (n + 2) : ℤ) + 24 : ℚ) / 12

end

end A087645.P17713053482004489716

namespace A087645

/-- `(3*(n+2)^4-10*(n+2)^3+9*(n+2)²-2*(n+2)+24)/12` -/
def P17713053482004489716.Spec : Prop :=
  ∀ n, P17713053482004489716.a n = (A087645 (n + 2) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17713053482004489716.correct : P17713053482004489716.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087645] [A087645.P17713053482004489716.a, A087645.P8033487295196302795.a] [A052149, A052149.P2587543419330662188.a]

end A087645

/-! ## A087645.P8033487295196302795

`A052149(n+1)+2`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087645

/-- `A052149(n+1)+2` -/
def P8033487295196302795.Spec : Prop :=
  ∀ n, P8033487295196302795.a n = A087645 (n + 2)

theorem P8033487295196302795.correct : P8033487295196302795.Spec := by
  intro n
  simp only [A087645, Nat.add_sub_cancel]

end A087645

/-! ## A087645.P14916754722247167856

`2+∑[lcm((n+1)², n)]`
-/

namespace A087645.P14916754722247167856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm ((n + 1) ^ 2) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087645.P14916754722247167856

namespace A087645

/-- `2+∑[lcm((n+1)², n)]` -/
def P14916754722247167856.Spec : Prop :=
  ∀ n, (P14916754722247167856.a n : ℤ) = A087645 (n + 2)

end A087645

/-! ## A087645.P4464140123467546509

`2+∑[xor(n, -1)²*n]`
-/

namespace A087645.P4464140123467546509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-1) ^ 2 * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087645.P4464140123467546509

namespace A087645

/-- `2+∑[xor(n, -1)²*n]` -/
def P4464140123467546509.Spec : Prop :=
  ∀ n, P4464140123467546509.a n = A087645 (n + 2)

end A087645

/-! ## A087645.P9995102037400922049

`∑[record[(1-n)²]*n]+2`
-/

namespace A087645.P9995102037400922049
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (n : ℤ)) ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) * (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A087645.P9995102037400922049

namespace A087645

/-- `∑[record[(1-n)²]*n]+2` -/
def P9995102037400922049.Spec : Prop :=
  ∀ n, P9995102037400922049.a n = A087645 (n + 2)

end A087645

/-! ## A087645.P6302114260022741571

`∑[record[lcm(n-2, (1-n)²)]]`
-/

namespace A087645.P6302114260022741571
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 2) ((1 - (n : ℤ)) ^ 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087645.P6302114260022741571

namespace A087645

/-- `∑[record[lcm(n-2, (1-n)²)]]` -/
def P6302114260022741571.Spec : Prop :=
  ∀ n, (P6302114260022741571.a n : ℤ) = A087645 (n + 2)

end A087645

/-! ## A087645.P1122726921126269611

`or(1, ∑[(n+1)²*n])+1`
-/

namespace A087645.P1122726921126269611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A087645.P1122726921126269611

namespace A087645

/-- `or(1, ∑[(n+1)²*n])+1` -/
def P1122726921126269611.Spec : Prop :=
  ∀ n, (P1122726921126269611.a n : ℤ) = A087645 (n + 2)

end A087645

/-! ## A087645.P17592494862396717914

`a(n-1)+n*(n+1)²` with `a(0)=2`
-/

namespace A087645.P17592494862396717914
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + n * (n + 1) ^ 2

end

end A087645.P17592494862396717914

namespace A087645

/-- `a(n-1)+n*(n+1)²` -/
def P17592494862396717914.Spec : Prop :=
  ∀ n, (P17592494862396717914.a n : ℤ) = A087645 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P17592494862396717914.correct : P17592494862396717914.Spec := by
  sequence_tactic Tactics.window7_closers_references [A087645] [A087645.P17592494862396717914.a, A087645.P8033487295196302795.a] [A052149, A052149.P2587543419330662188.a]

end A087645

/-! ## A087645.P16891082063199092213

`∑[n*∑[a(n-1)+2]]+2` with `a(0)=1`
-/

namespace A087645.P16891082063199092213
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A087645.P16891082063199092213

namespace A087645

/-- `∑[n*∑[a(n-1)+2]]+2` -/
def P16891082063199092213.Spec : Prop :=
  ∀ n, (P16891082063199092213.a n : ℤ) = A087645 (n + 2)

end A087645

/-! ## A087645.P13933214763878978366

`2*(∑[(n+1)*C(n+1, 2)]+1)`
-/

namespace A087645.P13933214763878978366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * Nat.choose (n + 1) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A087645.P13933214763878978366

namespace A087645

/-- `2*(∑[(n+1)*C(n+1, 2)]+1)` -/
def P13933214763878978366.Spec : Prop :=
  ∀ n, (P13933214763878978366.a n : ℤ) = A087645 (n + 2)

end A087645

/-! ## A087645.P12213943133460304760

`floor(a(n-1)+n/(1/(n+1))²)` with `a(0)=2`
-/

namespace A087645.P12213943133460304760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / (1 / (n + 1 : ℚ)) ^ 2⌋

end

end A087645.P12213943133460304760

namespace A087645

/-- `floor(a(n-1)+n/(1/(n+1))²)` -/
def P12213943133460304760.Spec : Prop :=
  ∀ n, P12213943133460304760.a n = A087645 (n + 2)

end A087645

/-! ## A087645.P2853461297034839705

`∑[lcm(n+1, 1-∑[2*n])+n+1]`
-/

namespace A087645.P2853461297034839705
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (1 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)) + (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087645.P2853461297034839705

namespace A087645

/-- `∑[lcm(n+1, 1-∑[2*n])+n+1]` -/
def P2853461297034839705.Spec : Prop :=
  ∀ n, (P2853461297034839705.a n : ℤ) = A087645 (n + 2)

end A087645

/-! ## A087645.P18424685677184791257

`a(n-1)+(n+2)*n*n+n` with `a(0)=2`
-/

namespace A087645.P18424685677184791257
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  a (n - 1) + (n + 2) * (n * n) + n

end

end A087645.P18424685677184791257

namespace A087645

/-- `a(n-1)+(n+2)*n*n+n` -/
def P18424685677184791257.Spec : Prop :=
  ∀ n, (P18424685677184791257.a n : ℤ) = A087645 (n + 2)

/-- Found by the tactic `window7_closers_references`. -/
theorem P18424685677184791257.correct : P18424685677184791257.Spec := by
  sequence_tactic Tactics.window7_closers_references [A087645] [A087645.P18424685677184791257.a, A087645.P8033487295196302795.a] [A052149, A052149.P2587543419330662188.a]

end A087645

/-! ## A087645.P8121842121229186274

`floor(floor(a(n-1))+n/(n+1)^(-2))` with `a(0)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A087645.P8121842121229186274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ⌊(a (n - 1) : ℚ) + (n : ℚ) / (n + 1 : ℚ) ^ (-2 : ℤ)⌋

end

end A087645.P8121842121229186274

namespace A087645

/-- `floor(floor(a(n-1))+n/(n+1)^(-2))` -/
def P8121842121229186274.Spec : Prop :=
  ∀ n, P8121842121229186274.a n = A087645 (n + 2)

end A087645

/-! ## A087645.P12435030525288613409

`(n+1)^3+a(n-1)-(n+1)²` with `a(0)=2`
-/

namespace A087645.P12435030525288613409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  ((n + 1) ^ 3 : ℤ) + (a (n - 1) - ((n + 1) ^ 2 : ℤ))

end

end A087645.P12435030525288613409

namespace A087645

/-- `(n+1)^3+a(n-1)-(n+1)²` -/
def P12435030525288613409.Spec : Prop :=
  ∀ n, P12435030525288613409.a n = A087645 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12435030525288613409.correct : P12435030525288613409.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087645] [A087645.P12435030525288613409.a, A087645.P8033487295196302795.a] [A052149, A052149.P2587543419330662188.a]

end A087645

/-! ## A087645.P2081633687514732660

`2*(∑[A006002(n)]+1)`
-/

namespace A087645.P2081633687514732660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006002 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A087645.P2081633687514732660

namespace A087645

/-- `2*(∑[A006002(n)]+1)` -/
def P2081633687514732660.Spec : Prop :=
  ∀ n, P2081633687514732660.a n = A087645 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2081633687514732660.correct : P2081633687514732660.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087645] [A087645.P2081633687514732660.f1, A087645.P2081633687514732660.a, A087645.P8033487295196302795.a] [A006002, A006002.P5274110491547706922.a, A052149, A052149.P2587543419330662188.a]

end A087645

/-! ## A087645.P13773104259477704425

`A114364(n)+a(n-1)` with `a(0)=2`
-/

namespace A087645.P13773104259477704425
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A114364 n + a (n - 1)

end

end A087645.P13773104259477704425

namespace A087645

/-- `A114364(n)+a(n-1)` -/
def P13773104259477704425.Spec : Prop :=
  ∀ n, P13773104259477704425.a n = A087645 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13773104259477704425.correct : P13773104259477704425.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087645] [A087645.P13773104259477704425.a, A087645.P8033487295196302795.a] [A052149, A052149.P2587543419330662188.a, A114364, A114364.P8709402914975353862.a]

end A087645

/-! ## A087645.P416587262632788633

`A153056(n)+A152457(n)`
-/

namespace A087645.P416587262632788633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153056 n + A152457 n

end

end A087645.P416587262632788633

namespace A087645

/-- `A153056(n)+A152457(n)` -/
def P416587262632788633.Spec : Prop :=
  ∀ n, P416587262632788633.a n = A087645 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P416587262632788633.correct : P416587262632788633.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087645] [A087645.P416587262632788633.a, A087645.P8033487295196302795.a] [A052149, A052149.P2587543419330662188.a, A152457, A152457.P6081965538509568734.a, A153056, A153056.P5703203755138358663.a]

end A087645

/-! ## A087645.P8675816303968918895

`∑[A045991(n+1)]+2`
-/

namespace A087645.P8675816303968918895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045991 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A087645.P8675816303968918895

namespace A087645

/-- `∑[A045991(n+1)]+2` -/
def P8675816303968918895.Spec : Prop :=
  ∀ n, P8675816303968918895.a n = A087645 (n + 2)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8675816303968918895.correct : P8675816303968918895.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087645] [A087645.P8675816303968918895.f1, A087645.P8675816303968918895.a, A087645.P8033487295196302795.a] [A045991, A045991.P16915764248010155243.a, A052149, A052149.P2587543419330662188.a]

end A087645

/-!
# A087646: a(n) is the first term of the first run of exactly n non-perfect-powers.

The programs for A087646, there is no canonical definition to state claims against.
-/

/-! ## A087646.P10263086280926833475

`A325616(A339594(n+4))+A023056(n+2)`
-/

namespace A087646.P10263086280926833475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325616 (A339594 (n + 4)).toNat + A023056 (n + 2)

end

end A087646.P10263086280926833475

/-!
# A087648: a(n) = (1/2)*(Bell(n+2)+Bell(n+1)-Bell(n)).

The programs for A087648, the canonical program `A087648.P884830423603442328` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087648 has offset 0).

The definition of A087648 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087648.P884830423603442328

`1/2*(A000110(n+2)+A000110(n+1)-A000110(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087648

/-- `1/2*(A000110(n+2)+A000110(n+1)-A000110(n))` -/
def P884830423603442328.Spec : Prop :=
  ∀ n, P884830423603442328.a n = (A087648 n : ℚ)

end A087648

/-! ## A087648.P16531599254768128726

`A120057(∑[1+n])`
-/

namespace A087648.P16531599254768128726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120057 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087648.P16531599254768128726

namespace A087648

/-- `A120057(∑[1+n])` -/
def P16531599254768128726.Spec : Prop :=
  ∀ n, P16531599254768128726.a n = A087648 n

end A087648

/-! ## A087648.P866538269974908989

`A346517(∑[2+n]+2)`
-/

namespace A087648.P866538269974908989
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346517 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A087648.P866538269974908989

namespace A087648

/-- `A346517(∑[2+n]+2)` -/
def P866538269974908989.Spec : Prop :=
  ∀ n, P866538269974908989.a n = A087648 n

end A087648

/-! ## A087648.P17943533483230426056

`A346520(∑[n+2]+3)`
-/

namespace A087648.P17943533483230426056
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A346520 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A087648.P17943533483230426056

namespace A087648

/-- `A346520(∑[n+2]+3)` -/
def P17943533483230426056.Spec : Prop :=
  ∀ n, P17943533483230426056.a n = A087648 n

end A087648

/-! ## A087648.P3985720592504255430

`A005493(n)-A003128(n)`
-/

namespace A087648.P3985720592504255430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005493 n - A003128 n

end

end A087648.P3985720592504255430

namespace A087648

/-- `A005493(n)-A003128(n)` -/
def P3985720592504255430.Spec : Prop :=
  ∀ n, P3985720592504255430.a n = A087648 n

end A087648

/-! ## A087648.P15713858181367746786

`A123346(∑[n])+A059606(n)`
-/

namespace A087648.P15713858181367746786
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123346 (∑ j ∈ Finset.range (n + 1), f1 j) + A059606 n

end

end A087648.P15713858181367746786

namespace A087648

/-- `A123346(∑[n])+A059606(n)` -/
def P15713858181367746786.Spec : Prop :=
  ∀ n, P15713858181367746786.a n = A087648 n

end A087648

/-! ## A087648.P401045107495137541

`∑[A011965(n)]-A003128(n)`
-/

namespace A087648.P401045107495137541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A003128 n

end

end A087648.P401045107495137541

namespace A087648

/-- `∑[A011965(n)]-A003128(n)` -/
def P401045107495137541.Spec : Prop :=
  ∀ n, P401045107495137541.a n = A087648 n

end A087648

/-! ## A087648.P8813439279609083382

`record[gcd(A124323(n), A346517(n))]`
-/

namespace A087648.P8813439279609083382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A124323 n) (A346517 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087648.P8813439279609083382

namespace A087648

/-- `record[gcd(A124323(n), A346517(n))]` -/
def P8813439279609083382.Spec : Prop :=
  ∀ n, (P8813439279609083382.a n : ℤ) = A087648 n

end A087648

/-! ## A087648.P3027327083167640772

`A059606(n)+A000110(n+1)`
-/

namespace A087648.P3027327083167640772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059606 n + A000110 (n + 1)

end

end A087648.P3027327083167640772

namespace A087648

/-- `A059606(n)+A000110(n+1)` -/
def P3027327083167640772.Spec : Prop :=
  ∀ n, P3027327083167640772.a n = A087648 n

end A087648

/-! ## A087648.P4000542366273376494

`A035098(n+2)-A000110(n)`
-/

namespace A087648.P4000542366273376494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035098 (n + 2) - A000110 n

end

end A087648.P4000542366273376494

namespace A087648

/-- `A035098(n+2)-A000110(n)` -/
def P4000542366273376494.Spec : Prop :=
  ∀ n, P4000542366273376494.a n = A087648 n

end A087648

/-!
# A087649: a(n) = (1/2)*(Bell(n+2)-Bell(n+1)+Bell(n)).

The programs for A087649, the canonical program `A087649.P13399227069028432261` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087649 has offset 0).

The definition of A087649 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087649.P13399227069028432261

`1/2*(A000110(n+2)-A000110(n+1)+A000110(n))`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087649

/-- `1/2*(A000110(n+2)-A000110(n+1)+A000110(n))` -/
def P13399227069028432261.Spec : Prop :=
  ∀ n, P13399227069028432261.a n = (A087649 n : ℚ)

end A087649

/-! ## A087649.P12199690740877984235

`A056861(1+∑[n+1])`
-/

namespace A087649.P12199690740877984235
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056861 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A087649.P12199690740877984235

namespace A087649

/-- `A056861(1+∑[n+1])` -/
def P12199690740877984235.Spec : Prop :=
  ∀ n, P12199690740877984235.a n = A087649 n

end A087649

/-! ## A087649.P7914534451677730349

`∑{#}[n, C(n, #)*A224271(#+1)]`
-/

namespace A087649.P7914534451677730349
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A224271 (k + 1)

end

end A087649.P7914534451677730349

namespace A087649

/-- `∑{#}[n, C(n, #)*A224271(#+1)]` -/
def P7914534451677730349.Spec : Prop :=
  ∀ n, P7914534451677730349.a n = A087649 n

end A087649

/-! ## A087649.P16739585930933500115

`∑{#}[floor(n/2), C(n, 2*#)*A000110(n+1-2*#)]`
-/

namespace A087649.P16739585930933500115
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k) : ℤ) * A000110 (n + 1 - 2 * k)

end

end A087649.P16739585930933500115

namespace A087649

/-- `∑{#}[floor(n/2), C(n, 2*#)*A000110(n+1-2*#)]` -/
def P16739585930933500115.Spec : Prop :=
  ∀ n, P16739585930933500115.a n = A087649 n

end A087649

/-! ## A087649.P5463791119773641693

`A059606(n)+A000110(n)`
-/

namespace A087649.P5463791119773641693
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059606 n + A000110 n

end

end A087649.P5463791119773641693

namespace A087649

/-- `A059606(n)+A000110(n)` -/
def P5463791119773641693.Spec : Prop :=
  ∀ n, P5463791119773641693.a n = A087649 n

end A087649

/-! ## A087649.P7976330640257503280

`A011965(n)-A003128(n)`
-/

namespace A087649.P7976330640257503280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011965 n - A003128 n

end

end A087649.P7976330640257503280

namespace A087649

/-- `A011965(n)-A003128(n)` -/
def P7976330640257503280.Spec : Prop :=
  ∀ n, P7976330640257503280.a n = A087649 n

end A087649

/-! ## A087649.P7899460703421045335

`A005493(n)-A059606(n)`
-/

namespace A087649.P7899460703421045335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005493 n - A059606 n

end

end A087649.P7899460703421045335

namespace A087649

/-- `A005493(n)-A059606(n)` -/
def P7899460703421045335.Spec : Prop :=
  ∀ n, P7899460703421045335.a n = A087649 n

end A087649

/-! ## A087649.P4377398474362844017

`A059606(n)+abs(A292935(n))`
-/

namespace A087649.P4377398474362844017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059606 n + |A292935 n|

end

end A087649.P4377398474362844017

namespace A087649

/-- `A059606(n)+abs(A292935(n))` -/
def P4377398474362844017.Spec : Prop :=
  ∀ n, P4377398474362844017.a n = A087649 n

end A087649

/-! ## A087649.P16558826563613668289

`A087648(n)-Δ[A000110(n)]`
-/

namespace A087649.P16558826563613668289
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000110 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087648 n - (f1 (n + 1) - f1 n)

end

end A087649.P16558826563613668289

namespace A087649

/-- `A087648(n)-Δ[A000110(n)]` -/
def P16558826563613668289.Spec : Prop :=
  ∀ n, P16558826563613668289.a n = A087649 n

end A087649

/-! ## A087649.P1864932096621359163

`A003128(n)+A000110(n+1)`
-/

namespace A087649.P1864932096621359163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003128 n + A000110 (n + 1)

end

end A087649.P1864932096621359163

namespace A087649

/-- `A003128(n)+A000110(n+1)` -/
def P1864932096621359163.Spec : Prop :=
  ∀ n, P1864932096621359163.a n = A087649 n

end A087649

/-!
# A087650: a(n) = Sum_{k=0..n} (-1)^(n-k)*Bell(k).

The programs for A087650, the canonical program `A087650.P11333570259687066976` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087650 has offset 0).

The definition of A087650 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A087650.anchor (n : ℕ) : (A087650 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (A000110 k : ℚ)` in `Proof.A087.A087650`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087650.P6636360489623873287

`A000296(n+1)+(-1)^n`
-/

namespace A087650.P6636360489623873287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000296 (n + 1) + (-1) ^ n

end

end A087650.P6636360489623873287

namespace A087650

/-- `A000296(n+1)+(-1)^n` -/
def P6636360489623873287.Spec : Prop :=
  ∀ n, P6636360489623873287.a n = A087650 n

end A087650

/-! ## A087650.P11333570259687066976

`∑{#}[n, (-1)^(n-#)*A000110(#)]`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087650

/-- `∑{#}[n, (-1)^(n-#)*A000110(#)]` -/
def P11333570259687066976.Spec : Prop :=
  ∀ n, P11333570259687066976.a n = (A087650 n : ℚ)

end A087650

/-! ## A087650.P9834432711464138382

`abs(∑[A292935(n)])`
-/

namespace A087650.P9834432711464138382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292935 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A087650.P9834432711464138382

namespace A087650

/-- `abs(∑[A292935(n)])` -/
def P9834432711464138382.Spec : Prop :=
  ∀ n, P9834432711464138382.a n = A087650 n

end A087650

/-! ## A087650.P9499742828957363308

`A000110(n)-a(n-1)` with `a(0)=1`
-/

namespace A087650.P9499742828957363308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A000110 n - a (n - 1)

end

end A087650.P9499742828957363308

namespace A087650

/-- `A000110(n)-a(n-1)` -/
def P9499742828957363308.Spec : Prop :=
  ∀ n, P9499742828957363308.a n = A087650 n

end A087650

/-! ## A087650.P13612039102284280000

`Δ[A160181(n)]+(-1)^n`
-/

namespace A087650.P13612039102284280000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160181 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (-1) ^ n

end

end A087650.P13612039102284280000

namespace A087650

/-- `Δ[A160181(n)]+(-1)^n` -/
def P13612039102284280000.Spec : Prop :=
  ∀ n, P13612039102284280000.a n = A087650 n

end A087650

/-! ## A087650.P14192411354155588990

`A011971(∑[n])-a(n-1)` with `a(0)=1`
-/

namespace A087650.P14192411354155588990
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A011971 (∑ j ∈ Finset.range (n + 1), f1 j) - a (n - 1)

end

end A087650.P14192411354155588990

namespace A087650

/-- `A011971(∑[n])-a(n-1)` -/
def P14192411354155588990.Spec : Prop :=
  ∀ n, P14192411354155588990.a n = A087650 n

end A087650

/-! ## A087650.P15126786427400417628

`A095149(∑[n])-a(n-1)` with `a(0)=1`
-/

namespace A087650.P15126786427400417628
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A095149 (∑ j ∈ Finset.range (n + 1), f1 j) - a (n - 1)

end

end A087650.P15126786427400417628

namespace A087650

/-- `A095149(∑[n])-a(n-1)` -/
def P15126786427400417628.Spec : Prop :=
  ∀ n, P15126786427400417628.a n = A087650 n

end A087650

/-! ## A087650.P12237656897796096603

`A108087(∑[n])-a(n-1)` with `a(0)=1`
-/

namespace A087650.P12237656897796096603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A108087 (∑ j ∈ Finset.range (n + 1), f1 j) - a (n - 1)

end

end A087650.P12237656897796096603

namespace A087650

/-- `A108087(∑[n])-a(n-1)` -/
def P12237656897796096603.Spec : Prop :=
  ∀ n, P12237656897796096603.a n = A087650 n

end A087650

/-! ## A087650.P7631414162968095593

`A123081(∑[n])-a(n-1)` with `a(0)=1`
-/

namespace A087650.P7631414162968095593
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A123081 (∑ j ∈ Finset.range (n + 1), f1 j) - a (n - 1)

end

end A087650.P7631414162968095593

namespace A087650

/-- `A123081(∑[n])-a(n-1)` -/
def P7631414162968095593.Spec : Prop :=
  ∀ n, P7631414162968095593.a n = A087650 n

end A087650

/-! ## A087650.P7923272874880374373

`A186020(∑[n])-a(n-1)` with `a(0)=1`
-/

namespace A087650.P7923272874880374373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A186020 (∑ j ∈ Finset.range (n + 1), f1 j) - a (n - 1)

end

end A087650.P7923272874880374373

namespace A087650

/-- `A186020(∑[n])-a(n-1)` -/
def P7923272874880374373.Spec : Prop :=
  ∀ n, P7923272874880374373.a n = A087650 n

end A087650

/-!
# A087651: Sequence of primorials P# (cf. A002110) such that j*P# has twin prime neighbors for some j with 0 < j < prime following P.

The programs for A087651, there is no canonical definition to state claims against.
-/

/-! ## A087651.P10823421531695176435

`lcm(a(n-1), A087731(n))` with `a(0)=2`
-/

namespace A087651.P10823421531695176435
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2] fun n a =>
  Int.lcm (a (n - 1) : ℤ) (A087731 n)

end

end A087651.P10823421531695176435

/-! ## A087651.P945418384493182237

`A034386(A087731(n))`
-/

namespace A087651.P945418384493182237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034386 (A087731 n).toNat

end

end A087651.P945418384493182237

/-! ## A087651.P8284929411327677523

`A331188(A087731(n)²)`
-/

namespace A087651.P8284929411327677523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331188 (A087731 n ^ 2).toNat

end

end A087651.P8284929411327677523

/-! ## A087651.P5564774579597842557

`A002110(A088676(1+n))`
-/

namespace A087651.P5564774579597842557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A088676 (1 + n)).toNat

end

end A087651.P5564774579597842557

/-! ## A087651.P5985924404220028380

`A080398(A087732(n+1))`
-/

namespace A087651.P5985924404220028380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080398 (A087732 (n + 1)).toNat

end

end A087651.P5985924404220028380

/-!
# A087652: Product of the nonprime divisors of n.

The programs for A087652, the canonical program `A087652.P15006884797631348990` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087652 has offset 1).

The definition of A087652 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087652.P15006884797631348990

`A007955(n+1)/A007947(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A087652

/-- `A007955(n+1)/A007947(n+1)` -/
def P15006884797631348990.Spec : Prop :=
  ∀ n, P15006884797631348990.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P1875183398568656902

`∏{d}[n+1, #]/∏{p}[n+1, #]`
-/

namespace A087652.P1875183398568656902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ d ∈ Nat.divisors (f1 n), d : ℕ) : ℚ) / ((∏ p ∈ Nat.primeFactors (f2 n), p : ℕ) : ℚ)

end

end A087652.P1875183398568656902

namespace A087652

/-- `∏{d}[n+1, #]/∏{p}[n+1, #]` -/
def P1875183398568656902.Spec : Prop :=
  ∀ n, P1875183398568656902.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P3669438449945753190

`∏{d}[1+n, A005451(#)]`
-/

namespace A087652.P3669438449945753190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n), A005451 d

end

end A087652.P3669438449945753190

namespace A087652

/-- `∏{d}[1+n, A005451(#)]` -/
def P3669438449945753190.Spec : Prop :=
  ∀ n, P3669438449945753190.a n = A087652 (n + 1)

end A087652

/-! ## A087652.P13582560194808094735

`(n+1)/∏{p}[n+1, #]*A007956(n+1)`
-/

namespace A087652.P13582560194808094735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * (A007956 (n + 1) : ℚ)

end

end A087652.P13582560194808094735

namespace A087652

/-- `(n+1)/∏{p}[n+1, #]*A007956(n+1)` -/
def P13582560194808094735.Spec : Prop :=
  ∀ n, P13582560194808094735.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P3920699459303752857

`A157721(n+1)+A080339(n+1)`
-/

namespace A087652.P3920699459303752857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157721 (n + 1) + A080339 (n + 1)

end

end A087652.P3920699459303752857

namespace A087652

/-- `A157721(n+1)+A080339(n+1)` -/
def P3920699459303752857.Spec : Prop :=
  ∀ n, P3920699459303752857.a n = A087652 (n + 1)

end A087652

/-! ## A087652.P1408234028867669296

`A003557(n+1)*A007956(n+1)`
-/

namespace A087652.P1408234028867669296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003557 (n + 1) * A007956 (n + 1)

end

end A087652.P1408234028867669296

namespace A087652

/-- `A003557(n+1)*A007956(n+1)` -/
def P1408234028867669296.Spec : Prop :=
  ∀ n, P1408234028867669296.a n = A087652 (n + 1)

end A087652

/-! ## A087652.P2785033996512577558

`A178649(n+1)*A290479(n+1)`
-/

namespace A087652.P2785033996512577558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178649 (n + 1) * A290479 (n + 1)

end

end A087652.P2785033996512577558

namespace A087652

/-- `A178649(n+1)*A290479(n+1)` -/
def P2785033996512577558.Spec : Prop :=
  ∀ n, P2785033996512577558.a n = A087652 (n + 1)

end A087652

/-! ## A087652.P2709183180067212343

`A338576(n+1)/A064549(n+1)`
-/

namespace A087652.P2709183180067212343
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A338576 (n + 1) : ℚ) / (A064549 (n + 1) : ℚ)

end

end A087652.P2709183180067212343

namespace A087652

/-- `A338576(n+1)/A064549(n+1)` -/
def P2709183180067212343.Spec : Prop :=
  ∀ n, P2709183180067212343.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P364868396965936284

`A394346(n+1)/A304409(n+1)`
-/

namespace A087652.P364868396965936284
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A394346 (n + 1) : ℚ) / (A304409 (n + 1) : ℚ)

end

end A087652.P364868396965936284

namespace A087652

/-- `A394346(n+1)/A304409(n+1)` -/
def P364868396965936284.Spec : Prop :=
  ∀ n, P364868396965936284.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P16976421604528604473

`gcd(A157721(n+1), A267133(n+1))`
-/

namespace A087652.P16976421604528604473
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A157721 (n + 1)) (A267133 (n + 1))

end

end A087652.P16976421604528604473

namespace A087652

/-- `gcd(A157721(n+1), A267133(n+1))` -/
def P16976421604528604473.Spec : Prop :=
  ∀ n, (P16976421604528604473.a n : ℤ) = A087652 (n + 1)

end A087652

/-! ## A087652.P11163414787418839927

`A003557(n+1)*A007955(n+1)/(n+1)`
-/

namespace A087652.P11163414787418839927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003557 (n + 1) * A007955 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A087652.P11163414787418839927

namespace A087652

/-- `A003557(n+1)*A007955(n+1)/(n+1)` -/
def P11163414787418839927.Spec : Prop :=
  ∀ n, P11163414787418839927.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P2330448969868965901

`A178649(n+1)*A290480(A007947(n+1))`
-/

namespace A087652.P2330448969868965901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178649 (n + 1) * A290480 (A007947 (n + 1)).toNat

end

end A087652.P2330448969868965901

namespace A087652

/-- `A178649(n+1)*A290480(A007947(n+1))` -/
def P2330448969868965901.Spec : Prop :=
  ∀ n, P2330448969868965901.a n = A087652 (n + 1)

end A087652

/-! ## A087652.P9063348424318429539

`A007955(n+1)/A015052(A015052(n+1))`
-/

namespace A087652.P9063348424318429539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A015052 (A015052 (n + 1)).toNat : ℚ)

end

end A087652.P9063348424318429539

namespace A087652

/-- `A007955(n+1)/A015052(A015052(n+1))` -/
def P9063348424318429539.Spec : Prop :=
  ∀ n, P9063348424318429539.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P6778472175585209971

`A007955(n+1)/A015053(A015053(n+1))`
-/

namespace A087652.P6778472175585209971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A015053 (A015053 (n + 1)).toNat : ℚ)

end

end A087652.P6778472175585209971

namespace A087652

/-- `A007955(n+1)/A015053(A015053(n+1))` -/
def P6778472175585209971.Spec : Prop :=
  ∀ n, P6778472175585209971.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P8000124468281621166

`A007955(n+1)/A053166(A053166(n+1))`
-/

namespace A087652.P8000124468281621166
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A053166 (A053166 (n + 1)).toNat : ℚ)

end

end A087652.P8000124468281621166

namespace A087652

/-- `A007955(n+1)/A053166(A053166(n+1))` -/
def P8000124468281621166.Spec : Prop :=
  ∀ n, P8000124468281621166.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P357731486338140587

`A007955(n+1)/(A000203(n+1)-A326142(n+1))`
-/

namespace A087652.P357731486338140587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A000203 (n + 1) - A326142 (n + 1) : ℚ)

end

end A087652.P357731486338140587

namespace A087652

/-- `A007955(n+1)/(A000203(n+1)-A326142(n+1))` -/
def P357731486338140587.Spec : Prop :=
  ∀ n, P357731486338140587.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P4150896836508901441

`A078599(n+1)/A007947(n+1)*A178649(n+1)`
-/

namespace A087652.P4150896836508901441
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A078599 (n + 1) : ℚ) / (A007947 (n + 1) : ℚ) * (A178649 (n + 1) : ℚ)

end

end A087652.P4150896836508901441

namespace A087652

/-- `A078599(n+1)/A007947(n+1)*A178649(n+1)` -/
def P4150896836508901441.Spec : Prop :=
  ∀ n, P4150896836508901441.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P9839695278937315295

`A007955(n+1)/A078599(n+1)*A290479(n+1)`
-/

namespace A087652.P9839695278937315295
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A078599 (n + 1) : ℚ) * (A290479 (n + 1) : ℚ)

end

end A087652.P9839695278937315295

namespace A087652

/-- `A007955(n+1)/A078599(n+1)*A290479(n+1)` -/
def P9839695278937315295.Spec : Prop :=
  ∀ n, P9839695278937315295.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P12809947591329167739

`A007955(n+1)*A064549(n+1)/A064549(A064549(n+1))`
-/

namespace A087652.P12809947591329167739
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) * A064549 (n + 1) : ℚ) / (A064549 (A064549 (n + 1)).toNat : ℚ)

end

end A087652.P12809947591329167739

namespace A087652

/-- `A007955(n+1)*A064549(n+1)/A064549(A064549(n+1))` -/
def P12809947591329167739.Spec : Prop :=
  ∀ n, P12809947591329167739.a n = (A087652 (n + 1) : ℚ)

end A087652

/-! ## A087652.P2432436133021510758

`A007955(n+1)/A003557(A064549(n+1)/A003557(n+1))`
-/

namespace A087652.P2432436133021510758
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A003557 (SequenceMachineLib.roundAway ((A064549 (n + 1) : ℚ) / (A003557 (n + 1) : ℚ))).toNat : ℚ)

end

end A087652.P2432436133021510758

namespace A087652

/-- `A007955(n+1)/A003557(A064549(n+1)/A003557(n+1))` -/
def P2432436133021510758.Spec : Prop :=
  ∀ n, P2432436133021510758.a n = (A087652 (n + 1) : ℚ)

end A087652

/-!
# A087653: Maximum difference between exponents in n-th cyclotomic polynomial.

The programs for A087653, the canonical program `A087653.P13584867209953477708` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087653 has offset 1).

The definition of A087653 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087653.P9892022810933464329

`A000010(n+1)/A070777(A326578(n+1))`
-/

namespace A087653.P9892022810933464329
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A070777 (A326578 (n + 1)).toNat : ℚ)

end

end A087653.P9892022810933464329

namespace A087653

/-- `A000010(n+1)/A070777(A326578(n+1))` -/
def P9892022810933464329.Spec : Prop :=
  ∀ n, P9892022810933464329.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P13584867209953477708

`(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]/A070777((n+1)*∏{p}[n+1, #])`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087653

/-- `(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]/A070777((n+1)*∏{p}[n+1, #])` -/
def P13584867209953477708.Spec : Prop :=
  ∀ n, P13584867209953477708.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P2574396869968997879

`A000010(n+1)/A070777((n+1)*∏{p}[n+1, #])`
-/

namespace A087653.P2574396869968997879
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A070777 ((n + 1) * (∏ p ∈ Nat.primeFactors (f1 n), p)) : ℚ)

end

end A087653.P2574396869968997879

namespace A087653

/-- `A000010(n+1)/A070777((n+1)*∏{p}[n+1, #])` -/
def P2574396869968997879.Spec : Prop :=
  ∀ n, P2574396869968997879.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P11119624629390714759

`A000010(n+1)/A070777(A064549(n+1))`
-/

namespace A087653.P11119624629390714759
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A070777 (A064549 (n + 1)).toNat : ℚ)

end

end A087653.P11119624629390714759

namespace A087653

/-- `A000010(n+1)/A070777(A064549(n+1))` -/
def P11119624629390714759.Spec : Prop :=
  ∀ n, P11119624629390714759.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P12297422745539066764

`A000010(n+1)/A070777(A065642(n+1))`
-/

namespace A087653.P12297422745539066764
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A070777 (A065642 (n + 1)).toNat : ℚ)

end

end A087653.P12297422745539066764

namespace A087653

/-- `A000010(n+1)/A070777(A065642(n+1))` -/
def P12297422745539066764.Spec : Prop :=
  ∀ n, P12297422745539066764.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P8215328552010393474

`A000010(n+1)/A070777(A066048(n+1))`
-/

namespace A087653.P8215328552010393474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A070777 (A066048 (n + 1)).toNat : ℚ)

end

end A087653.P8215328552010393474

namespace A087653

/-- `A000010(n+1)/A070777(A066048(n+1))` -/
def P8215328552010393474.Spec : Prop :=
  ∀ n, P8215328552010393474.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P16571267793453280197

`A002618(n+1)/A171462(A129598(n+1))`
-/

namespace A087653.P16571267793453280197
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002618 (n + 1) : ℚ) / (A171462 (A129598 (n + 1)).toNat : ℚ)

end

end A087653.P16571267793453280197

namespace A087653

/-- `A002618(n+1)/A171462(A129598(n+1))` -/
def P16571267793453280197.Spec : Prop :=
  ∀ n, P16571267793453280197.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P7522389427340956512

`A000010(n+1)/A049559(A006530(n+1)²)`
-/

namespace A087653.P7522389427340956512
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A049559 (A006530 (n + 1) ^ 2).toNat : ℚ)

end

end A087653.P7522389427340956512

namespace A087653

/-- `A000010(n+1)/A049559(A006530(n+1)²)` -/
def P7522389427340956512.Spec : Prop :=
  ∀ n, P7522389427340956512.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P3817947498268998192

`A000010(n+1)/A070777(A006530(n+1)²)`
-/

namespace A087653.P3817947498268998192
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A070777 (A006530 (n + 1) ^ 2).toNat : ℚ)

end

end A087653.P3817947498268998192

namespace A087653

/-- `A000010(n+1)/A070777(A006530(n+1)²)` -/
def P3817947498268998192.Spec : Prop :=
  ∀ n, P3817947498268998192.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P10737685545085728544

`A000010(n+1)/A000010(A085392((n+1)²))`
-/

namespace A087653.P10737685545085728544
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A000010 (A085392 ((n + 1) ^ 2)).toNat : ℚ)

end

end A087653.P10737685545085728544

namespace A087653

/-- `A000010(n+1)/A000010(A085392((n+1)²))` -/
def P10737685545085728544.Spec : Prop :=
  ∀ n, P10737685545085728544.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P6903320602406906469

`A000010(n+1)/A000010(A087039((n+1)²))`
-/

namespace A087653.P6903320602406906469
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A000010 (A087039 ((n + 1) ^ 2)).toNat : ℚ)

end

end A087653.P6903320602406906469

namespace A087653

/-- `A000010(n+1)/A000010(A087039((n+1)²))` -/
def P6903320602406906469.Spec : Prop :=
  ∀ n, P6903320602406906469.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P6276689361298667750

`A057828((n+1)²)/A340368(A006530(n+1))`
-/

namespace A087653.P6276689361298667750
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A057828 ((n + 1) ^ 2) : ℚ) / (A340368 (A006530 (n + 1)).toNat : ℚ)

end

end A087653.P6276689361298667750

namespace A087653

/-- `A057828((n+1)²)/A340368(A006530(n+1))` -/
def P6276689361298667750.Spec : Prop :=
  ∀ n, P6276689361298667750.a n = (A087653 (n + 1) : ℚ)

end A087653

/-! ## A087653.P16920586628193385922

`A000010(A293810(n+1))*A062378(A064549(n+1))`
-/

namespace A087653.P16920586628193385922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A293810 (n + 1)).toNat * A062378 (A064549 (n + 1)).toNat

end

end A087653.P16920586628193385922

namespace A087653

/-- `A000010(A293810(n+1))*A062378(A064549(n+1))` -/
def P16920586628193385922.Spec : Prop :=
  ∀ n, P16920586628193385922.a n = A087653 (n + 1)

end A087653

/-! ## A087653.P540643914288531615

`A000010(n+1)/A000010(A230775(A006530(n+1)²))`
-/

namespace A087653.P540643914288531615
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A000010 (A230775 (A006530 (n + 1) ^ 2).toNat).toNat : ℚ)

end

end A087653.P540643914288531615

namespace A087653

/-- `A000010(n+1)/A000010(A230775(A006530(n+1)²))` -/
def P540643914288531615.Spec : Prop :=
  ∀ n, P540643914288531615.a n = (A087653 (n + 1) : ℚ)

end A087653

/-!
# A087656: Let f be defined on the rationals by f(p/q) =(p+1)/(q+1)=p_{1}/q_{1} where (p_{1},q_{1})=1. Let f^k(p/q)=p_{k}/q_{k} where (p_{k},q_{k})=1. Sequence gives least k such that p_{k}-q_{k} = 1 starting at n.

The programs for A087656, the canonical program `A087656.P14326649490418475968` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087656 has offset 3).

The definition of A087656 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087656.P14326649490418475968

`A059975(2+n)`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087656

/-- `A059975(2+n)` -/
def P14326649490418475968.Spec : Prop :=
  ∀ n, P14326649490418475968.a n = A087656 (n + 3)

theorem P14326649490418475968.correct : P14326649490418475968.Spec := by
  intro n
  simp only [A087656, Nat.add_sub_cancel]

end A087656

/-! ## A087656.P10718583197438321656

`A001414(n+2)-A001222(n+2)`
-/

namespace A087656.P10718583197438321656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 2) - A001222 (n + 2)

end

end A087656.P10718583197438321656

namespace A087656

/-- `A001414(n+2)-A001222(n+2)` -/
def P10718583197438321656.Spec : Prop :=
  ∀ n, P10718583197438321656.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P5690910393442481225

`A275314(2+n)-1`
-/

namespace A087656.P5690910393442481225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275314 (2 + n) - 1

end

end A087656.P5690910393442481225

namespace A087656

/-- `A275314(2+n)-1` -/
def P5690910393442481225.Spec : Prop :=
  ∀ n, P5690910393442481225.a n = A087656 (n + 3)

/-- Found by the tactic `unfold_references`. -/
theorem P5690910393442481225.correct : P5690910393442481225.Spec := by
  intro n
  simp only [A087656, Nat.add_sub_cancel, A087656.P5690910393442481225.a, A087656.P14326649490418475968.a, A059975, A059975.P3594971538098503590.a, A275314, A275314.P16603517016269577307.a, A001222, A001222.P667907507343207792.f1, A001222.P667907507343207792.a, A001414, A001414.P8293929508439252105.f1, A001414.P8293929508439252105.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087656

/-! ## A087656.P12908954193530280652

`n+2-A341865(n+2)`
-/

namespace A087656.P12908954193530280652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A341865 (n + 2)

end

end A087656.P12908954193530280652

namespace A087656

/-- `n+2-A341865(n+2)` -/
def P12908954193530280652.Spec : Prop :=
  ∀ n, P12908954193530280652.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P266312125882851216

`A397106(n+2)-(n+3)`
-/

namespace A087656.P266312125882851216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397106 (n + 2) - (n + 3 : ℤ)

end

end A087656.P266312125882851216

namespace A087656

/-- `A397106(n+2)-(n+3)` -/
def P266312125882851216.Spec : Prop :=
  ∀ n, P266312125882851216.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P18413109835775717612

`∑{d}[n+2, A014963(#)-1]`
-/

namespace A087656.P18413109835775717612
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (A014963 d - 1)

end

end A087656.P18413109835775717612

namespace A087656

/-- `∑{d}[n+2, A014963(#)-1]` -/
def P18413109835775717612.Spec : Prop :=
  ∀ n, P18413109835775717612.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P8222103830683126567

`A023443(A275314(n+2))`
-/

namespace A087656.P8222103830683126567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A275314 (n + 2)).toNat

end

end A087656.P8222103830683126567

namespace A087656

/-- `A023443(A275314(n+2))` -/
def P8222103830683126567.Spec : Prop :=
  ∀ n, P8222103830683126567.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P9314035931826775362

`A331415(n+2)+A318995(n+2)`
-/

namespace A087656.P9314035931826775362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331415 (n + 2) + A318995 (n + 2)

end

end A087656.P9314035931826775362

namespace A087656

/-- `A331415(n+2)+A318995(n+2)` -/
def P9314035931826775362.Spec : Prop :=
  ∀ n, P9314035931826775362.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P18125793054925778595

`A003963(n+2)-(A380344(n+2)+A001222(n+2))`
-/

namespace A087656.P18125793054925778595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (n + 2) - (A380344 (n + 2) + A001222 (n + 2))

end

end A087656.P18125793054925778595

namespace A087656

/-- `A003963(n+2)-(A380344(n+2)+A001222(n+2))` -/
def P18125793054925778595.Spec : Prop :=
  ∀ n, P18125793054925778595.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P1225449094868171807

`A001414(n+2)-(A373976(n+2)+A342956(n+2))`
-/

namespace A087656.P1225449094868171807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001414 (n + 2) - (A373976 (n + 2) + A342956 (n + 2))

end

end A087656.P1225449094868171807

namespace A087656

/-- `A001414(n+2)-(A373976(n+2)+A342956(n+2))` -/
def P1225449094868171807.Spec : Prop :=
  ∀ n, P1225449094868171807.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P870370858696974325

`A056239(A290641(n+2))`
-/

namespace A087656.P870370858696974325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056239 (A290641 (n + 2)).toNat

end

end A087656.P870370858696974325

namespace A087656

/-- `A056239(A290641(n+2))` -/
def P870370858696974325.Spec : Prop :=
  ∀ n, P870370858696974325.a n = A087656 (n + 3)

end A087656

/-! ## A087656.P4566902530423951978

`A318995(A064988(n+2))`
-/

namespace A087656.P4566902530423951978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318995 (A064988 (n + 2)).toNat

end

end A087656.P4566902530423951978

namespace A087656

/-- `A318995(A064988(n+2))` -/
def P4566902530423951978.Spec : Prop :=
  ∀ n, P4566902530423951978.a n = A087656 (n + 3)

end A087656

/-!
# A087657: a(n) = abs(prime(n)-a(n-1)) + abs(prime(n)-a(n-2)) + abs(prime(n)-a(n-3)).

The programs for A087657, the canonical program `A087657.P3201389802889994748` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087657 has offset 1).

The definition of A087657 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `abs(A000040(n+1)-a(n-1))+abs(A000040(n+1)-a(n-2))+abs(A000040(n+1)-a(n-3))` (program `A087657.P3201389802889994748`, by `A087657.P3201389802889994748.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A087657.P3201389802889994748

`abs(A000040(n+1)-a(n-1))+abs(A000040(n+1)-a(n-2))+abs(A000040(n+1)-a(n-3))` with `a(0)=1, a(1)=1, a(2)=12`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087657

/-- `abs(A000040(n+1)-a(n-1))+abs(A000040(n+1)-a(n-2))+abs(A000040(n+1)-a(n-3))` -/
def P3201389802889994748.Spec : Prop :=
  ∀ n, P3201389802889994748.a n = A087657 (n + 1)

theorem P3201389802889994748.correct : P3201389802889994748.Spec := by
  intro n
  simp only [A087657, Nat.add_sub_cancel]

end A087657

/-! ## A087657.P15233680095088159106

`A000040(n+1)-a(n-1)+abs(A000040(n+1)-a(n-2))+abs(A000040(n+1)-a(n-3))` with `a(0)=1, a(1)=1, a(2)=12, a(3)=17, a(4)=17, a(5)=9`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A087657.P15233680095088159106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 12, 17, 17, 9] fun n a =>
  A000040 (n + 1) - a (n - 1) + |A000040 (n + 1) - a (n - 2)| + |A000040 (n + 1) - a (n - 3)|

end

end A087657.P15233680095088159106

namespace A087657

/-- `A000040(n+1)-a(n-1)+abs(A000040(n+1)-a(n-2))+abs(A000040(n+1)-a(n-3))` -/
def P15233680095088159106.Spec : Prop :=
  ∀ n, P15233680095088159106.a n = A087657 (n + 1)

end A087657

/-! ## A087657.P9089452696714495508

`A000040(n+1)-a(n-1)+A000040(n+1)-a(n-2)+A000040(n+1)-a(n-3)` with `a(0)=1, a(1)=1, a(2)=12, a(3)=17, a(4)=17, a(5)=9`
-/

namespace A087657.P9089452696714495508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 12, 17, 17, 9] fun n a =>
  A000040 (n + 1) - a (n - 1) + (A000040 (n + 1) - a (n - 2)) + (A000040 (n + 1) - a (n - 3))

end

end A087657.P9089452696714495508

namespace A087657

/-- `A000040(n+1)-a(n-1)+A000040(n+1)-a(n-2)+A000040(n+1)-a(n-3)` -/
def P9089452696714495508.Spec : Prop :=
  ∀ n, P9089452696714495508.a n = A087657 (n + 1)

end A087657

/-!
# A087658: Repeated terms in A087657 (a(n) = |prime(n)-a(n-1)| + |prime(n)-a(n-2)| + |prime(n)-a(n-3)| ).

The programs for A087658, there is no canonical definition to state claims against.
-/

/-! ## A087658.P652693999348699280

`A393024(A038522(n+1))`
-/

namespace A087658.P652693999348699280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393024 (A038522 (n + 1)).toNat

end

end A087658.P652693999348699280

/-! ## A087658.P8680140414049841311

`A002034(C(A003627(3*n+1), 2))`
-/

namespace A087658.P8680140414049841311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (Nat.choose (A003627 (3 * n + 1)).toNat 2)

end

end A087658.P8680140414049841311

/-!
# A087663: Indices of records in A087666.

The programs for A087663, there is no canonical definition to state claims against.
-/

/-! ## A087663.P3797674107172600739

`A087710(A086336(n+1))`
-/

namespace A087663.P3797674107172600739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087710 (A086336 (n + 1)).toNat

end

end A087663.P3797674107172600739

/-!
# A087668: Indices of records in A087664.

The programs for A087668, there is no canonical definition to state claims against.
-/

/-! ## A087668.P14255166137982370340

`A112656(∑[A111241(3*n+4)])`
-/

namespace A087668.P14255166137982370340
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111241 (3 * n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112656 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A087668.P14255166137982370340

/-! ## A087668.P17191044437892491799

`abs(C(A246028(A389941(n+5)), n)-n)+7+n`
-/

namespace A087668.P17191044437892491799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (A246028 (A389941 (n + 5)).toNat).toNat n : ℤ) - (n : ℤ)| + 7 + (n : ℤ)

end

end A087668.P17191044437892491799

/-!
# A087674: Value of the n-th Eulerian polynomial (cf. A008292) evaluated at x=-2.

The programs for A087674, there is no canonical definition to state claims against.
-/

/-! ## A087674.P15733012528438229202

`(-1)^n*A212846(n)`
-/

namespace A087674.P15733012528438229202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A212846 n

end

end A087674.P15733012528438229202

/-! ## A087674.P4055313599390265390

`A212846(n)*A033999(n)`
-/

namespace A087674.P4055313599390265390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212846 n * A033999 n

end

end A087674.P4055313599390265390

/-! ## A087674.P15005282718644425704

`A212846(n)/A062157(n+1)`
-/

namespace A087674.P15005282718644425704
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212846 n : ℚ) / (A062157 (n + 1) : ℚ)

end

end A087674.P15005282718644425704

/-! ## A087674.P15019490683789983372

`A212846(n)/A165326(n+1)`
-/

namespace A087674.P15019490683789983372
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212846 n : ℚ) / (A165326 (n + 1) : ℚ)

end

end A087674.P15019490683789983372

/-! ## A087674.P4483869658886233988

`A212846(n)/A033999(n+2)`
-/

namespace A087674.P4483869658886233988
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212846 n : ℚ) / (A033999 (n + 2) : ℚ)

end

end A087674.P4483869658886233988

/-! ## A087674.P12039748760753569898

`A212846(n)/(2-A010684(n))`
-/

namespace A087674.P12039748760753569898
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212846 n : ℚ) / (2 - A010684 n : ℚ)

end

end A087674.P12039748760753569898

/-! ## A087674.P10137132583784557270

`-(A165326(n+2)*A212846(n))`
-/

namespace A087674.P10137132583784557270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A165326 (n + 2) * A212846 n)

end

end A087674.P10137132583784557270

/-! ## A087674.P14272404689752318886

`xor(A033999(n+4), A212846(n))+1`
-/

namespace A087674.P14272404689752318886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A033999 (n + 4)) (A212846 n) + 1

end

end A087674.P14272404689752318886

/-! ## A087674.P1123629159525513795

`A212846(n)/A165326(2*n)^n`
-/

namespace A087674.P1123629159525513795
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212846 n : ℚ) / (A165326 (2 * n) ^ n : ℚ)

end

end A087674.P1123629159525513795

/-! ## A087674.P16047888523335568405

`A212846(n)/A056594(A016957(n))`
-/

namespace A087674.P16047888523335568405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212846 n : ℚ) / (A056594 (A016957 n).toNat : ℚ)

end

end A087674.P16047888523335568405

/-!
# A087678: Numbers n such that n + 9 and n - 9 are both prime.

The programs for A087678, there is no canonical definition to state claims against.
-/

/-! ## A087678.P7891883196208013309

`2*A088769(1+n)`
-/

namespace A087678.P7891883196208013309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088769 (1 + n)

end

end A087678.P7891883196208013309

/-! ## A087678.P5413426672377531759

`A153418(1+n)+9`
-/

namespace A087678.P5413426672377531759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153418 (1 + n) + 9

end

end A087678.P5413426672377531759

/-! ## A087678.P8000225040591339084

`A088769(n+1)+A088769(n+1)`
-/

namespace A087678.P8000225040591339084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088769 (n + 1) + A088769 (n + 1)

end

end A087678.P8000225040591339084

/-! ## A087678.P12673672690195266761

`2*∩[A097069(n+1), A155722(n+1)]`
-/

namespace A087678.P12673672690195266761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097069 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155722 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087678.P12673672690195266761

/-! ## A087678.P13958087097792033818

`p?[A000040(n+1)-18]+9`
-/

namespace A087678.P13958087097792033818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 18

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 9

end

end A087678.P13958087097792033818

/-! ## A087678.P3350827824858122746

`∩[A088967(n+1), A140353(n+1)]`
-/

namespace A087678.P3350827824858122746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088967 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140353 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087678.P3350827824858122746

/-! ## A087678.P6536152957877738892

`A005408(A088769(n+1)-1)+1`
-/

namespace A087678.P6536152957877738892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A088769 (n + 1) - 1).toNat + 1

end

end A087678.P6536152957877738892

/-! ## A087678.P2011700168992246983

`A004277(A088769(n+1))`
-/

namespace A087678.P2011700168992246983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A088769 (n + 1)).toNat

end

end A087678.P2011700168992246983

/-! ## A087678.P10815273183981098629

`A156328(2*n+1)+9`
-/

namespace A087678.P10815273183981098629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156328 (2 * n + 1) + 9

end

end A087678.P10815273183981098629

/-! ## A087678.P17931572278067712517

`A020723(A153418(n+1))`
-/

namespace A087678.P17931572278067712517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020723 (A153418 (n + 1)).toNat

end

end A087678.P17931572278067712517

/-!
# A087679: Numbers k such that both k+2 and k-2 are prime.

The programs for A087679, there is no canonical definition to state claims against.
-/

/-! ## A087679.P6244915206431670406

`A046132(n+1)-2`
-/

namespace A087679.P6244915206431670406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046132 (n + 1) - 2

end

end A087679.P6244915206431670406

/-! ## A087679.P7665535751622122470

`A088762(n+1)*2+1`
-/

namespace A087679.P7665535751622122470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088762 (n + 1) * 2 + 1

end

end A087679.P7665535751622122470

/-! ## A087679.P5462713808228874718

`A015913(1+n)+2`
-/

namespace A087679.P5462713808228874718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015913 (1 + n) + 2

end

end A087679.P5462713808228874718

/-! ## A087679.P1021783783351607027

`ceil(sqrt(A143206(n+1)))`
-/

namespace A087679.P1021783783351607027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A143206 (n + 1) : ℝ)⌉

end

end A087679.P1021783783351607027

/-! ## A087679.P2932408517352593510

`2*A047847(n+1)+3`
-/

namespace A087679.P2932408517352593510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A047847 (n + 1) + 3

end

end A087679.P2932408517352593510

/-! ## A087679.P8851612143700219732

`A165986(n+1)/2+2`
-/

namespace A087679.P8851612143700219732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A165986 (n + 1) : ℚ) / 2 + 2

end

end A087679.P8851612143700219732

/-! ## A087679.P11850115347930355677

`A053320(n)+a(n-1)` with `a(0)=5`
-/

namespace A087679.P11850115347930355677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  A053320 n + a (n - 1)

end

end A087679.P11850115347930355677

/-! ## A087679.P2773618629854881188

`A029708(n+1)-A053320(n+1)`
-/

namespace A087679.P2773618629854881188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029708 (n + 1) - A053320 (n + 1)

end

end A087679.P2773618629854881188

/-! ## A087679.P7655152213936790049

`2+A172238(2+n)`
-/

namespace A087679.P7655152213936790049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 + A172238 (2 + n)

end

end A087679.P7655152213936790049

/-! ## A087679.P1672248989421815212

`A067830(2+n)-2`
-/

namespace A087679.P1672248989421815212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067830 (2 + n) - 2

end

end A087679.P1672248989421815212

/-! ## A087679.P3947838200677442217

`p?[A056772(n+1)]+2`
-/

namespace A087679.P3947838200677442217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056772 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A087679.P3947838200677442217

/-! ## A087679.P4183602052230136101

`A111980(A004277(n))-2`
-/

namespace A087679.P4183602052230136101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111980 (A004277 n).toNat - 2

end

end A087679.P4183602052230136101

/-! ## A087679.P15285332321054505898

`A111980(A004275(n+1))-2`
-/

namespace A087679.P15285332321054505898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111980 (A004275 (n + 1)).toNat - 2

end

end A087679.P15285332321054505898

/-! ## A087679.P11699722834329438649

`A072541(Δ[n²])+1`
-/

namespace A087679.P11699722834329438649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072541 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 1

end

end A087679.P11699722834329438649

/-! ## A087679.P13917326932314679532

`A094343(Δ[n²])+2`
-/

namespace A087679.P13917326932314679532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094343 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 2

end

end A087679.P13917326932314679532

/-! ## A087679.P11459394372170922853

`∑{p}[A165986(n+1), #]`
-/

namespace A087679.P11459394372170922853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165986 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, p

end

end A087679.P11459394372170922853

/-! ## A087679.P9232893382349514945

`p?[A172367(n+1)]+2`
-/

namespace A087679.P9232893382349514945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A087679.P9232893382349514945

/-! ## A087679.P2148148440534820075

`p?[A175221(n+1)]-2`
-/

namespace A087679.P2148148440534820075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 2

end

end A087679.P2148148440534820075

/-! ## A087679.P15810700040833256657

`p?[A086304(n+1)+2]+2`
-/

namespace A087679.P15810700040833256657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2

end

end A087679.P15810700040833256657

/-! ## A087679.P13676637097454262832

`∩[A040976(n+1), A048974(n+1)]`
-/

namespace A087679.P13676637097454262832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048974 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087679.P13676637097454262832

/-!
# A087680: Numbers n such that n + 4 and n - 4 are both prime.

The programs for A087680, the canonical program `A087680.P10355844668314196368` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087680 has offset 1).

The definition of A087680 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A023202, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A087680.P10355844668314196368

`A023202(n+1)+4`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087680

/-- `A023202(n+1)+4` -/
def P10355844668314196368.Spec : Prop :=
  ∀ n, P10355844668314196368.a n = A087680 (n + 1)

theorem P10355844668314196368.correct : P10355844668314196368.Spec := by
  intro n
  simp only [A087680, Nat.add_sub_cancel]

end A087680

/-! ## A087680.P16075256229154523332

`1+2*A088764(n+1)`
-/

namespace A087680.P16075256229154523332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A088764 (n + 1)

end

end A087680.P16075256229154523332

namespace A087680

/-- `1+2*A088764(n+1)` -/
def P16075256229154523332.Spec : Prop :=
  ∀ n, P16075256229154523332.a n = A087680 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16075256229154523332.correct : P16075256229154523332.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087680] [A087680.P16075256229154523332.a, A087680.P10355844668314196368.a] [A023202, A023202.P11096894219968463901.f1, A023202.P11096894219968463901.a, A088764, A088764.P2162115539768196027.a, A015915, A015915.P7648696316371349775.f1, A015915.P7648696316371349775.f2, A015915.P7648696316371349775.a, A005408, A005408.P17437947328870227736.a, A054024, A054024.P118057642486655144.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a]

end A087680

/-! ## A087680.P17564003575507641975

`∪[A164385(n+1), A362152(n+1)]`
-/

namespace A087680.P17564003575507641975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362152 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A087680.P17564003575507641975

namespace A087680

/-- `∪[A164385(n+1), A362152(n+1)]` -/
def P17564003575507641975.Spec : Prop :=
  ∀ n, (P17564003575507641975.a n : ℤ) = A087680 (n + 1)

end A087680

/-! ## A087680.P6070531700967285621

`∪[A164385(n+1), A371303(n+1)]`
-/

namespace A087680.P6070531700967285621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164385 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371303 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A087680.P6070531700967285621

namespace A087680

/-- `∪[A164385(n+1), A371303(n+1)]` -/
def P6070531700967285621.Spec : Prop :=
  ∀ n, (P6070531700967285621.a n : ℤ) = A087680 (n + 1)

end A087680

/-! ## A087680.P1477439689803528094

`p?[A262085(n+1)]+4`
-/

namespace A087680.P1477439689803528094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262085 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 4

end

end A087680.P1477439689803528094

namespace A087680

/-- `p?[A262085(n+1)]+4` -/
def P1477439689803528094.Spec : Prop :=
  ∀ n, P1477439689803528094.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P11405125225030438381

`p?[A175224(n+1)]-4`
-/

namespace A087680.P11405125225030438381
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 4

end

end A087680.P11405125225030438381

namespace A087680

/-- `p?[A175224(n+1)]-4` -/
def P11405125225030438381.Spec : Prop :=
  ∀ n, P11405125225030438381.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P3741020325455033678

`p?[A000040(n+1)+8]-4`
-/

namespace A087680.P3741020325455033678
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 4

end

end A087680.P3741020325455033678

namespace A087680

/-- `p?[A000040(n+1)+8]-4` -/
def P3741020325455033678.Spec : Prop :=
  ∀ n, P3741020325455033678.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P8050249493126607692

`∩[A172367(n+1), A175221(n+1)]`
-/

namespace A087680.P8050249493126607692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175221 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087680.P8050249493126607692

namespace A087680

/-- `∩[A172367(n+1), A175221(n+1)]` -/
def P8050249493126607692.Spec : Prop :=
  ∀ n, (P8050249493126607692.a n : ℤ) = A087680 (n + 1)

end A087680

/-! ## A087680.P16614378557490914918

`A092402(n+1)-4`
-/

namespace A087680.P16614378557490914918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092402 (n + 1) - 4

end

end A087680.P16614378557490914918

namespace A087680

/-- `A092402(n+1)-4` -/
def P16614378557490914918.Spec : Prop :=
  ∀ n, P16614378557490914918.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P15909021011807173181

`(A092402(n+1)+p?[A015915(n+1)])/2`
-/

namespace A087680.P15909021011807173181
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015915 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A092402 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 2

end

end A087680.P15909021011807173181

namespace A087680

/-- `(A092402(n+1)+p?[A015915(n+1)])/2` -/
def P15909021011807173181.Spec : Prop :=
  ∀ n, P15909021011807173181.a n = (A087680 (n + 1) : ℚ)

end A087680

/-! ## A087680.P8854836066048985059

`A156320(2*n+1)+4`
-/

namespace A087680.P8854836066048985059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156320 (2 * n + 1) + 4

end

end A087680.P8854836066048985059

namespace A087680

/-- `A156320(2*n+1)+4` -/
def P8854836066048985059.Spec : Prop :=
  ∀ n, P8854836066048985059.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P11679652759081953848

`∩[A172367(n+1), A258153(n+1)]`
-/

namespace A087680.P11679652759081953848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258153 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087680.P11679652759081953848

namespace A087680

/-- `∩[A172367(n+1), A258153(n+1)]` -/
def P11679652759081953848.Spec : Prop :=
  ∀ n, (P11679652759081953848.a n : ℤ) = A087680 (n + 1)

end A087680

/-! ## A087680.P3275223846567640496

`A005408(A088764(n+1))`
-/

namespace A087680.P3275223846567640496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A088764 (n + 1)).toNat

end

end A087680.P3275223846567640496

namespace A087680

/-- `A005408(A088764(n+1))` -/
def P3275223846567640496.Spec : Prop :=
  ∀ n, P3275223846567640496.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P15597999675153142748

`A004274(A088764(n+1)+2)`
-/

namespace A087680.P15597999675153142748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (A088764 (n + 1) + 2).toNat

end

end A087680.P15597999675153142748

namespace A087680

/-- `A004274(A088764(n+1)+2)` -/
def P15597999675153142748.Spec : Prop :=
  ∀ n, P15597999675153142748.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P807054815805962535

`A004280(A088764(n+1)+2)`
-/

namespace A087680.P807054815805962535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (A088764 (n + 1) + 2).toNat

end

end A087680.P807054815805962535

namespace A087680

/-- `A004280(A088764(n+1)+2)` -/
def P807054815805962535.Spec : Prop :=
  ∀ n, P807054815805962535.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P16098030423056330205

`A004277(A088764(n+1)+1)-1`
-/

namespace A087680.P16098030423056330205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A088764 (n + 1) + 1).toNat - 1

end

end A087680.P16098030423056330205

namespace A087680

/-- `A004277(A088764(n+1)+1)-1` -/
def P16098030423056330205.Spec : Prop :=
  ∀ n, P16098030423056330205.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P18326963274248704371

`A005843(A088764(n+1)+1)-1`
-/

namespace A087680.P18326963274248704371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A088764 (n + 1) + 1).toNat - 1

end

end A087680.P18326963274248704371

namespace A087680

/-- `A005843(A088764(n+1)+1)-1` -/
def P18326963274248704371.Spec : Prop :=
  ∀ n, P18326963274248704371.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P9571790839154230273

`A130773(A088764(n+1)+1)-2`
-/

namespace A087680.P9571790839154230273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (A088764 (n + 1) + 1).toNat - 2

end

end A087680.P9571790839154230273

namespace A087680

/-- `A130773(A088764(n+1)+1)-2` -/
def P9571790839154230273.Spec : Prop :=
  ∀ n, P9571790839154230273.a n = A087680 (n + 1)

end A087680

/-! ## A087680.P5627267492784042235

`A111284(A088764(n+1)+2)/2`
-/

namespace A087680.P5627267492784042235
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A111284 (A088764 (n + 1) + 2).toNat : ℚ) / 2

end

end A087680.P5627267492784042235

namespace A087680

/-- `A111284(A088764(n+1)+2)/2` -/
def P5627267492784042235.Spec : Prop :=
  ∀ n, P5627267492784042235.a n = (A087680 (n + 1) : ℚ)

end A087680

/-! ## A087680.P15501133735109450690

`A241663(A092402(n+1))`
-/

namespace A087680.P15501133735109450690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241663 (A092402 (n + 1)).toNat

end

end A087680.P15501133735109450690

namespace A087680

/-- `A241663(A092402(n+1))` -/
def P15501133735109450690.Spec : Prop :=
  ∀ n, P15501133735109450690.a n = A087680 (n + 1)

end A087680

/-!
# A087681: Numbers n such that n + 6 and n - 6 are both prime.

The programs for A087681, there is no canonical definition to state claims against.
-/

/-! ## A087681.P13135243614145595818

`A046133(1+n)+6`
-/

namespace A087681.P13135243614145595818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046133 (1 + n) + 6

end

end A087681.P13135243614145595818

/-! ## A087681.P7480612078998935608

`A092216(1+n)-6`
-/

namespace A087681.P7480612078998935608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092216 (1 + n) - 6

end

end A087681.P7480612078998935608

/-! ## A087681.P10813961199237421769

`1+2*A088766(n+1)`
-/

namespace A087681.P10813961199237421769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A088766 (n + 1)

end

end A087681.P10813961199237421769

/-! ## A087681.P7411879660444210814

`p?[A015917(n+1)]+6`
-/

namespace A087681.P7411879660444210814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015917 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 6

end

end A087681.P7411879660444210814

/-! ## A087681.P16748111015466036871

`p?[A000040(n+1)+12]-6`
-/

namespace A087681.P16748111015466036871
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 12

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 6

end

end A087681.P16748111015466036871

/-! ## A087681.P18101469819358270908

`∩[A086304(n+1), A139049(n+1)]`
-/

namespace A087681.P18101469819358270908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087681.P18101469819358270908

/-! ## A087681.P2397881061708882403

`∩[A118538(n+1), A139049(n+1)]`
-/

namespace A087681.P2397881061708882403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087681.P2397881061708882403

/-! ## A087681.P7828644968465949306

`A130773(A088766(n+1))`
-/

namespace A087681.P7828644968465949306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130773 (A088766 (n + 1)).toNat

end

end A087681.P7828644968465949306

/-! ## A087681.P606631506277723261

`A004276(A088766(n+1)+2)+2`
-/

namespace A087681.P606631506277723261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004276 (A088766 (n + 1) + 2).toNat + 2

end

end A087681.P606631506277723261

/-! ## A087681.P18111697207858915763

`A020742(A088766(n+1)-2)-2`
-/

namespace A087681.P18111697207858915763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020742 (A088766 (n + 1) - 2).toNat - 2

end

end A087681.P18111697207858915763

/-! ## A087681.P4672517778050940956

`A156323(2*n+1)+6`
-/

namespace A087681.P4672517778050940956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156323 (2 * n + 1) + 6

end

end A087681.P4672517778050940956

/-! ## A087681.P12006403324198653057

`A020715(A046133(n+1))`
-/

namespace A087681.P12006403324198653057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020715 (A046133 (n + 1)).toNat

end

end A087681.P12006403324198653057

/-! ## A087681.P3166887297558502037

`A023448(A092216(n+1))`
-/

namespace A087681.P3166887297558502037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023448 (A092216 (n + 1)).toNat

end

end A087681.P3166887297558502037

/-! ## A087681.P14072267952811953630

`A023454(2*A092216(n+1))/2`
-/

namespace A087681.P14072267952811953630
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023454 (2 * A092216 (n + 1)).toNat : ℚ) / 2

end

end A087681.P14072267952811953630

/-!
# A087682: Numbers n such that n + 8 and n - 8 are both prime.

The programs for A087682, there is no canonical definition to state claims against.
-/

/-! ## A087682.P11966495305848940892

`A049488(1+n)+8`
-/

namespace A087682.P11966495305848940892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049488 (1 + n) + 8

end

end A087682.P11966495305848940892

/-! ## A087682.P12916340389889449018

`1+2*A088768(n+1)`
-/

namespace A087682.P12916340389889449018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + 2 * A088768 (n + 1)

end

end A087682.P12916340389889449018

/-! ## A087682.P6486819545839012668

`A272815(Δ[n²])+8`
-/

namespace A087682.P6486819545839012668
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272815 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 8

end

end A087682.P6486819545839012668

/-! ## A087682.P8942430939634304016

`p?[A000040(n+1)-16]+8`
-/

namespace A087682.P8942430939634304016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 16

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 8

end

end A087682.P8942430939634304016

/-! ## A087682.P5360927368416163717

`A005408(A088768(n+1))`
-/

namespace A087682.P5360927368416163717
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A088768 (n + 1)).toNat

end

end A087682.P5360927368416163717

/-! ## A087682.P6517291527635576984

`p?[A004273(A089559(n+1))]+8`
-/

namespace A087682.P6517291527635576984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A089559 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 8

end

end A087682.P6517291527635576984

/-! ## A087682.P6218081416840830665

`A020722(A049488(n+1))`
-/

namespace A087682.P6218081416840830665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020722 (A049488 (n + 1)).toNat

end

end A087682.P6218081416840830665

/-!
# A087683: Numbers n such that n + 10 and n - 10 are both prime.

The programs for A087683, there is no canonical definition to state claims against.
-/

/-! ## A087683.P4715853394344966186

`A153419(1+n)+10`
-/

namespace A087683.P4715853394344966186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153419 (1 + n) + 10

end

end A087683.P4715853394344966186

/-! ## A087683.P10733023941895764888

`2*A088770(1+n)+1`
-/

namespace A087683.P10733023941895764888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088770 (1 + n) + 1

end

end A087683.P10733023941895764888

/-! ## A087683.P8047294018564786585

`A272816(Δ[n²])+10`
-/

namespace A087683.P8047294018564786585
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272816 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 10

end

end A087683.P8047294018564786585

/-! ## A087683.P17215825067790285479

`∩[A172407(n+1), A175225(n+1)]`
-/

namespace A087683.P17215825067790285479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172407 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175225 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087683.P17215825067790285479

/-! ## A087683.P664619077658755204

`A016825(A088770(n+1))/2`
-/

namespace A087683.P664619077658755204
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A016825 (A088770 (n + 1)).toNat : ℚ) / 2

end

end A087683.P664619077658755204

/-! ## A087683.P2818175673543908190

`A144396(A088770(n+1))`
-/

namespace A087683.P2818175673543908190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144396 (A088770 (n + 1)).toNat

end

end A087683.P2818175673543908190

/-! ## A087683.P10758195650323769742

`A033465(A088770(n+1))`
-/

namespace A087683.P10758195650323769742
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033465 (A088770 (n + 1)).toNat

end

end A087683.P10758195650323769742

/-! ## A087683.P7140081964194709042

`A004273(A088770(n+1)+1)`
-/

namespace A087683.P7140081964194709042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A088770 (n + 1) + 1).toNat

end

end A087683.P7140081964194709042

/-! ## A087683.P7067285528544208626

`A020725(2*A088770(n+1))`
-/

namespace A087683.P7067285528544208626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (2 * A088770 (n + 1)).toNat

end

end A087683.P7067285528544208626

/-! ## A087683.P2871620828325715572

`p?[A023462(A000040(n+1))]+10`
-/

namespace A087683.P2871620828325715572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023462 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 10

end

end A087683.P2871620828325715572

/-! ## A087683.P14242554531662856932

`A008619(4*A088770(n+1))`
-/

namespace A087683.P14242554531662856932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (4 * A088770 (n + 1)).toNat

end

end A087683.P14242554531662856932

/-! ## A087683.P12708708025305028991

`A028242(4*A088770(n+1))`
-/

namespace A087683.P12708708025305028991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028242 (4 * A088770 (n + 1)).toNat

end

end A087683.P12708708025305028991

/-!
# A087684: Consecutive repeating elements in sequence A006158.

The programs for A087684, there is no canonical definition to state claims against.
-/

/-! ## A087684.P13366713514962902385

`record[gcd(A006158(n+1), A006158(n+2))]`
-/

namespace A087684.P13366713514962902385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006158 (n + 1)) (A006158 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087684.P13366713514962902385

/-! ## A087684.P11375503789684237647

`A164707(2*n+1)+A069010(A000225(n))`
-/

namespace A087684.P11375503789684237647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164707 (2 * n + 1) + A069010 (A000225 n).toNat

end

end A087684.P11375503789684237647

/-! ## A087684.P9047740774473241437

`A164707(2*n+1)+A000120(A131577(n))`
-/

namespace A087684.P9047740774473241437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164707 (2 * n + 1) + A000120 (A131577 n).toNat

end

end A087684.P9047740774473241437

/-! ## A087684.P17124476190251598332

`A164707(2*n+1)+A060576(A007800(n+1))`
-/

namespace A087684.P17124476190251598332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164707 (2 * n + 1) + A060576 (A007800 (n + 1)).toNat

end

end A087684.P17124476190251598332

/-! ## A087684.P17786642065855696088

`A164707(2*n+1)+A059841(A232106(n+1))`
-/

namespace A087684.P17786642065855696088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164707 (2 * n + 1) + A059841 (A232106 (n + 1)).toNat

end

end A087684.P17786642065855696088

/-!
# A087685: Primes p such that 5^p - 4^p is composite.

The programs for A087685, there is no canonical definition to state claims against.
-/

/-! ## A087685.P3458688277957840761

`A045344(lt[A225644(2*n), A385231(2*(n+1))])`
-/

namespace A087685.P3458688277957840761
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225644 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385231 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A087685.P3458688277957840761

/-! ## A087685.P7410480512307823501

`A000040(lt[A380488(2*n+5), A242706(n+1)])`
-/

namespace A087685.P7410480512307823501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380488 (2 * n + 5)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A087685.P7410480512307823501

/-! ## A087685.P13209613715370633787

`record[A151800(n)/A279387(n+1)]`
-/

namespace A087685.P13209613715370633787
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A151800 n : ℚ) / (A279387 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087685.P13209613715370633787

/-! ## A087685.P17162229321642731798

`A118003(A181325(n+1))`
-/

namespace A087685.P17162229321642731798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118003 (A181325 (n + 1)).toNat

end

end A087685.P17162229321642731798

/-! ## A087685.P3548227237508725545

`∩[A181325(n), A382445(n+1)]`
-/

namespace A087685.P3548227237508725545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181325 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382445 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087685.P3548227237508725545

/-!
# A087686: Elements of A004001 that repeat consecutively.

The programs for A087686, the canonical program `A087686.P3585357864765935205` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087686 has offset 1).

The definition of A087686 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087686.P9795347042828248441

`A266188(1+n)+n`
-/

namespace A087686.P9795347042828248441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266188 (1 + n) + (n : ℤ)

end

end A087686.P9795347042828248441

namespace A087686

/-- `A266188(1+n)+n` -/
def P9795347042828248441.Spec : Prop :=
  ∀ n, P9795347042828248441.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P3585357864765935205

`n+a(A004001(n))` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087686

/-- `n+a(A004001(n))` -/
def P3585357864765935205.Spec : Prop :=
  ∀ n, (P3585357864765935205.a n : ℤ) = A087686 (n + 1)

theorem P3585357864765935205.correct : P3585357864765935205.Spec := by
  intro n
  simp only [A087686, Nat.add_sub_cancel]

end A087686

/-! ## A087686.P13718656057860563448

`comp[A088359(n+1)-1]+1`
-/

namespace A087686.P13718656057860563448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088359 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A087686.P13718656057860563448

namespace A087686

/-- `comp[A088359(n+1)-1]+1` -/
def P13718656057860563448.Spec : Prop :=
  ∀ n, (P13718656057860563448.a n : ℤ) = A087686 (n + 1)

end A087686

/-! ## A087686.P9744647857939484574

`A266188(A188163(n+1))`
-/

namespace A087686.P9744647857939484574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266188 (A188163 (n + 1)).toNat

end

end A087686.P9744647857939484574

namespace A087686

/-- `A266188(A188163(n+1))` -/
def P9744647857939484574.Spec : Prop :=
  ∀ n, P9744647857939484574.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P14206240533942961758

`fp[A080677(n+1)]+1`
-/

namespace A087686.P14206240533942961758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080677 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A087686.P14206240533942961758

namespace A087686

/-- `fp[A080677(n+1)]+1` -/
def P14206240533942961758.Spec : Prop :=
  ∀ n, (P14206240533942961758.a n : ℤ) = A087686 (n + 1)

end A087686

/-! ## A087686.P5053164608605764008

`lt[1, A051135(n+1)]+1`
-/

namespace A087686.P5053164608605764008
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051135 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A087686.P5053164608605764008

namespace A087686

/-- `lt[1, A051135(n+1)]+1` -/
def P5053164608605764008.Spec : Prop :=
  ∀ n, (P5053164608605764008.a n : ℤ) = A087686 (n + 1)

end A087686

/-! ## A087686.P730474093002209742

`∑[runs[A188163(n+1)-n]]`
-/

namespace A087686.P730474093002209742
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188163 (n + 1) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A087686.P730474093002209742

namespace A087686

/-- `∑[runs[A188163(n+1)-n]]` -/
def P730474093002209742.Spec : Prop :=
  ∀ n, (P730474093002209742.a n : ℤ) = A087686 (n + 1)

end A087686

/-! ## A087686.P8551982101948967311

`A028310(comp[A188163(n+1)])`
-/

namespace A087686.P8551982101948967311
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188163 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A087686.P8551982101948967311

namespace A087686

/-- `A028310(comp[A188163(n+1)])` -/
def P8551982101948967311.Spec : Prop :=
  ∀ n, P8551982101948967311.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P10289983691367290999

`eq[A283468(n+1), A283468(A028310(n))]+1`
-/

namespace A087686.P10289983691367290999
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283468 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283468 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A087686.P10289983691367290999

namespace A087686

/-- `eq[A283468(n+1), A283468(A028310(n))]+1` -/
def P10289983691367290999.Spec : Prop :=
  ∀ n, (P10289983691367290999.a n : ℤ) = A087686 (n + 1)

end A087686

/-! ## A087686.P14414735856853294387

`A266640(a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A087686.P14414735856853294387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A266640 (a (n - 1)).toNat + a (n - 1)

end

end A087686.P14414735856853294387

namespace A087686

/-- `A266640(a(n-1))+a(n-1)` -/
def P14414735856853294387.Spec : Prop :=
  ∀ n, P14414735856853294387.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P7453318123457825502

`record[root(n+1, gcd(8, A276441(n+1)))]`
-/

namespace A087686.P7453318123457825502
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ (1 / (Int.gcd 8 (A276441 (n + 1)) : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087686.P7453318123457825502

namespace A087686

/-- `record[root(n+1, gcd(8, A276441(n+1)))]` -/
def P7453318123457825502.Spec : Prop :=
  ∀ n, P7453318123457825502.a n = (A087686 (n + 1) : ℝ)

end A087686

/-! ## A087686.P6372820312398738358

`A004001(comp[A093879(n+1)+n])`
-/

namespace A087686.P6372820312398738358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093879 (n + 1) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004001 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A087686.P6372820312398738358

namespace A087686

/-- `A004001(comp[A093879(n+1)+n])` -/
def P6372820312398738358.Spec : Prop :=
  ∀ n, P6372820312398738358.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P2646659942939345652

`record[(1-A093879(n+1))*A004001(n+1)]`
-/

namespace A087686.P2646659942939345652
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A093879 (n + 1)) * A004001 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087686.P2646659942939345652

namespace A087686

/-- `record[(1-A093879(n+1))*A004001(n+1)]` -/
def P2646659942939345652.Spec : Prop :=
  ∀ n, P2646659942939345652.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P989852158667344221

`record[(1-A093879(n+1))*A162598(n+1)]`
-/

namespace A087686.P989852158667344221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A093879 (n + 1)) * A162598 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087686.P989852158667344221

namespace A087686

/-- `record[(1-A093879(n+1))*A162598(n+1)]` -/
def P989852158667344221.Spec : Prop :=
  ∀ n, P989852158667344221.a n = A087686 (n + 1)

end A087686

/-! ## A087686.P9520152291593393388

`eq[A283470(A233583(n+1)), A283470(n+1)]+1`
-/

namespace A087686.P9520152291593393388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283470 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283470 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A087686.P9520152291593393388

namespace A087686

/-- `eq[A283470(A233583(n+1)), A283470(n+1)]+1` -/
def P9520152291593393388.Spec : Prop :=
  ∀ n, (P9520152291593393388.a n : ℤ) = A087686 (n + 1)

end A087686

/-!
# A087687: Number of solutions to x^2 + y^2 + z^2 == 0 (mod n).

The programs for A087687, there is no canonical definition to state claims against.
-/

/-! ## A087687.P3001971048511766833

`A062775(n+1)/A038712(A000188(n+1))`
-/

namespace A087687.P3001971048511766833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062775 (n + 1) : ℚ) / (A038712 (A000188 (n + 1)).toNat : ℚ)

end

end A087687.P3001971048511766833

/-! ## A087687.P278707532585022419

`A062775(n+1)/A059905(A038712(n+1))`
-/

namespace A087687.P278707532585022419
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A062775 (n + 1) : ℚ) / (A059905 (A038712 (n + 1)).toNat : ℚ)

end

end A087687.P278707532585022419

/-! ## A087687.P12131245391471568531

`gcd(A062775(4*(n+1)), A062775(n+1))`
-/

namespace A087687.P12131245391471568531
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A062775 (4 * (n + 1))) (A062775 (n + 1))

end

end A087687.P12131245391471568531

/-! ## A087687.P7985954901968788868

`(2*A331996(n+1)-A088964(n+1))/A038712(A000188(n+1))`
-/

namespace A087687.P7985954901968788868
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A331996 (n + 1) - A088964 (n + 1) : ℚ) / (A038712 (A000188 (n + 1)).toNat : ℚ)

end

end A087687.P7985954901968788868

/-! ## A087687.P16138420561969075760

`(2*A331996(n+1)-A088964(n+1))/A059905(A038712(n+1))`
-/

namespace A087687.P16138420561969075760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * A331996 (n + 1) - A088964 (n + 1) : ℚ) / (A059905 (A038712 (n + 1)).toNat : ℚ)

end

end A087687.P16138420561969075760

/-!
# A087688: a(n) = number of solutions to x^3 - x == 0 (mod n).

The programs for A087688, the canonical program `A087688.P5495407506411150870` is in `Seq.B002.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087688 has offset 1).

The definition of A087688 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087688.P5495407506411150870

`∑{d}[1+n, A114811(#)]`

The canonical program, it is in `Seq.B002.C002`.
-/

namespace A087688

/-- `∑{d}[1+n, A114811(#)]` -/
def P5495407506411150870.Spec : Prop :=
  ∀ n, P5495407506411150870.a n = A087688 (n + 1)

theorem P5495407506411150870.correct : P5495407506411150870.Spec := by
  intro n
  simp only [A087688, Nat.add_sub_cancel]

end A087688

/-! ## A087688.P3151350796864062996

`A087782(n+1)*A337910(n+1)`
-/

namespace A087688.P3151350796864062996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087782 (n + 1) * A337910 (n + 1)

end

end A087688.P3151350796864062996

namespace A087688

/-- `A087782(n+1)*A337910(n+1)` -/
def P3151350796864062996.Spec : Prop :=
  ∀ n, P3151350796864062996.a n = A087688 (n + 1)

end A087688

/-! ## A087688.P7344029976737473189

`A337632(A000217(n)+A000010(2*(n+1)))`
-/

namespace A087688.P7344029976737473189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337632 (A000217 n + A000010 (2 * (n + 1))).toNat

end

end A087688.P7344029976737473189

namespace A087688

/-- `A337632(A000217(n)+A000010(2*(n+1)))` -/
def P7344029976737473189.Spec : Prop :=
  ∀ n, P7344029976737473189.a n = A087688 (n + 1)

end A087688

/-! ## A087688.P6078005774578245251

`A078644(A078644(n+1)^A034380(n+1))`
-/

namespace A087688.P6078005774578245251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078644 (SequenceMachineLib.roundAway ((A078644 (n + 1) : ℚ) ^ (A034380 (n + 1) : ℤ))).toNat

end

end A087688.P6078005774578245251

namespace A087688

/-- `A078644(A078644(n+1)^A034380(n+1))` -/
def P6078005774578245251.Spec : Prop :=
  ∀ n, P6078005774578245251.a n = A087688 (n + 1)

end A087688

/-!
# A087689: Numerators of successive partial sums of sum(1/(2^n-1)).

The programs for A087689, there is no canonical definition to state claims against.
-/

/-! ## A087689.P11604567097104378356

`A265709(2^n)`
-/

namespace A087689.P11604567097104378356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265709 (2 ^ n)

end

end A087689.P11604567097104378356

/-! ## A087689.P11626930608084199191

`record[A265709(A057728(n+1))]`
-/

namespace A087689.P11626930608084199191
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265709 (A057728 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087689.P11626930608084199191

/-! ## A087689.P3457462512958348942

`record[A265709(A386248(n+1))]`
-/

namespace A087689.P3457462512958348942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265709 (A386248 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087689.P3457462512958348942

/-! ## A087689.P17211896158310621431

`record[A265709(n+1)/A000265(n+1)]`
-/

namespace A087689.P17211896158310621431
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A265709 (n + 1) : ℚ) / (A000265 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087689.P17211896158310621431

/-! ## A087689.P15049470948873041996

`record[A265709(A011782(A008611(n)))]`
-/

namespace A087689.P15049470948873041996
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265709 (A011782 (A008611 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087689.P15049470948873041996

/-!
# A087690: Denominators of successive partial sums of sum(1/(2^n-1)).

The programs for A087690, there is no canonical definition to state claims against.
-/

/-! ## A087690.P7133663770930157862

`A265710(2^n)`
-/

namespace A087690.P7133663770930157862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265710 (2 ^ n)

end

end A087690.P7133663770930157862

/-! ## A087690.P17472941031387115706

`A306650(2^n)`
-/

namespace A087690.P17472941031387115706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306650 (2 ^ n)

end

end A087690.P17472941031387115706

/-! ## A087690.P16617283876005129140

`record[A265710(A001316(n))]`
-/

namespace A087690.P16617283876005129140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265710 (A001316 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087690.P16617283876005129140

/-! ## A087690.P6543879679190294082

`record[A265710(A017910(n))]`
-/

namespace A087690.P6543879679190294082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265710 (A017910 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087690.P6543879679190294082

/-! ## A087690.P12249715358321156327

`record[A265710(A059268(n))]`
-/

namespace A087690.P12249715358321156327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265710 (A059268 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087690.P12249715358321156327

/-!
# A087691: Squares of primes of the form 4*k+3.

The programs for A087691, the canonical program `A087691.P847001691907876156` is in `Seq.B001.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087691 has offset 1).

The definition of A087691 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A087691.P847001691907876156

`A002145(n+1)²`

The canonical program, it is in `Seq.B001.C004`.
-/

namespace A087691

/-- `A002145(n+1)²` -/
def P847001691907876156.Spec : Prop :=
  ∀ n, P847001691907876156.a n = A087691 (n + 1)

theorem P847001691907876156.correct : P847001691907876156.Spec := by
  intro n
  simp only [A087691, Nat.add_sub_cancel]

end A087691

/-! ## A087691.P6339393679081201125

`p?[4*n-1]²`
-/

namespace A087691.P6339393679081201125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2

end

end A087691.P6339393679081201125

namespace A087691

/-- `p?[4*n-1]²` -/
def P6339393679081201125.Spec : Prop :=
  ∀ n, P6339393679081201125.a n = A087691 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6339393679081201125.correct : P6339393679081201125.Spec := by
  intro n
  simp only [A087691, Nat.add_sub_cancel, A087691.P6339393679081201125.f1, A087691.P6339393679081201125.a, A087691.P847001691907876156.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087691

/-! ## A087691.P3529154952266076144

`A339900(Δ[n²])²`
-/

namespace A087691.P3529154952266076144
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339900 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat ^ 2

end

end A087691.P3529154952266076144

namespace A087691

/-- `A339900(Δ[n²])²` -/
def P3529154952266076144.Spec : Prop :=
  ∀ n, P3529154952266076144.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P7957713935049332244

`A002145(1+n)^2`
-/

namespace A087691.P7957713935049332244
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (1 + n) ^ 2

end

end A087691.P7957713935049332244

namespace A087691

/-- `A002145(1+n)^2` -/
def P7957713935049332244.Spec : Prop :=
  ∀ n, P7957713935049332244.a n = A087691 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7957713935049332244.correct : P7957713935049332244.Spec := by
  intro n
  simp only [A087691, Nat.add_sub_cancel, A087691.P7957713935049332244.a, A087691.P847001691907876156.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A087691

/-! ## A087691.P18322300277596673019

`(1-A090658(n+1))²`
-/

namespace A087691.P18322300277596673019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A090658 (n + 1)) ^ 2

end

end A087691.P18322300277596673019

namespace A087691

/-- `(1-A090658(n+1))²` -/
def P18322300277596673019.Spec : Prop :=
  ∀ n, P18322300277596673019.a n = A087691 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18322300277596673019.correct : P18322300277596673019.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087691] [A087691.P18322300277596673019.a, A087691.P847001691907876156.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A090658, A090658.P13517223795634800117.a, A087915, A087915.P15618837605475670392.a, A089257, A089257.P2468635216140757826.a, A005099, A005099.P10931608205613365939.a, A089193, A089193.P2689755802632067634.a]

end A087691

/-! ## A087691.P12905862741163391287

`(4*A005099(n+1)-1)²`
-/

namespace A087691.P12905862741163391287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * A005099 (n + 1) - 1) ^ 2

end

end A087691.P12905862741163391287

namespace A087691

/-- `(4*A005099(n+1)-1)²` -/
def P12905862741163391287.Spec : Prop :=
  ∀ n, P12905862741163391287.a n = A087691 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12905862741163391287.correct : P12905862741163391287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087691] [A087691.P12905862741163391287.a, A087691.P847001691907876156.a] [A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A005099, A005099.P10931608205613365939.a]

end A087691

/-! ## A087691.P13356121185400175344

`(1-2*(A104635(n+1)+1))²`
-/

namespace A087691.P13356121185400175344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - 2 * (A104635 (n + 1) + 1)) ^ 2

end

end A087691.P13356121185400175344

namespace A087691

/-- `(1-2*(A104635(n+1)+1))²` -/
def P13356121185400175344.Spec : Prop :=
  ∀ n, P13356121185400175344.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P14766854620169310933

`(A190105(n+1)+A005099(n+1))²`
-/

namespace A087691.P14766854620169310933
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A190105 (n + 1) + A005099 (n + 1)) ^ 2

end

end A087691.P14766854620169310933

namespace A087691

/-- `(A190105(n+1)+A005099(n+1))²` -/
def P14766854620169310933.Spec : Prop :=
  ∀ n, P14766854620169310933.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P5283152406272995395

`(A048630(n+1)/A002144(n+1))²`
-/

namespace A087691.P5283152406272995395
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A048630 (n + 1) : ℚ) / (A002144 (n + 1) : ℚ)) ^ 2

end

end A087691.P5283152406272995395

namespace A087691

/-- `(A048630(n+1)/A002144(n+1))²` -/
def P5283152406272995395.Spec : Prop :=
  ∀ n, P5283152406272995395.a n = (A087691 (n + 1) : ℚ)

end A087691

/-! ## A087691.P2034463404542270222

`A002145(n+1)*A339900(2*n+1)`
-/

namespace A087691.P2034463404542270222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1) * A339900 (2 * n + 1)

end

end A087691.P2034463404542270222

namespace A087691

/-- `A002145(n+1)*A339900(2*n+1)` -/
def P2034463404542270222.Spec : Prop :=
  ∀ n, P2034463404542270222.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P1812257760427117638

`A002145(C(n+1, n))*A002145(n+1)`
-/

namespace A087691.P1812257760427117638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (Nat.choose (n + 1) n) * A002145 (n + 1)

end

end A087691.P1812257760427117638

namespace A087691

/-- `A002145(C(n+1, n))*A002145(n+1)` -/
def P1812257760427117638.Spec : Prop :=
  ∀ n, P1812257760427117638.a n = A087691 (n + 1)

/-- Found by the tactic `unfold_norm_num`. -/
theorem P1812257760427117638.correct : P1812257760427117638.Spec := by
  intro n
  simp only [A087691, Nat.add_sub_cancel, A087691.P1812257760427117638.a, A087691.P847001691907876156.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A087691

/-! ## A087691.P2148157594961965014

`gcd(A034955(n+1)²², A048630(n+1)²)`
-/

namespace A087691.P2148157594961965014
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((A034955 (n + 1) ^ 2) ^ 2) (A048630 (n + 1) ^ 2)

end

end A087691.P2148157594961965014

namespace A087691

/-- `gcd(A034955(n+1)²², A048630(n+1)²)` -/
def P2148157594961965014.Spec : Prop :=
  ∀ n, (P2148157594961965014.a n : ℤ) = A087691 (n + 1)

end A087691

/-! ## A087691.P12093577545634842923

`A034955(n+1)+A034955(n+1)-A002145(n+1)`
-/

namespace A087691.P12093577545634842923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034955 (n + 1) + (A034955 (n + 1) - A002145 (n + 1))

end

end A087691.P12093577545634842923

namespace A087691

/-- `A034955(n+1)+A034955(n+1)-A002145(n+1)` -/
def P12093577545634842923.Spec : Prop :=
  ∀ n, P12093577545634842923.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P2232459635276389285

`(A022757(n+1)-A002144(n+1))*A002145(n+1)`
-/

namespace A087691.P2232459635276389285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022757 (n + 1) - A002144 (n + 1)) * A002145 (n + 1)

end

end A087691.P2232459635276389285

namespace A087691

/-- `(A022757(n+1)-A002144(n+1))*A002145(n+1)` -/
def P2232459635276389285.Spec : Prop :=
  ∀ n, P2232459635276389285.a n = A087691 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2232459635276389285.correct : P2232459635276389285.Spec := by
  intro n
  simp only [A087691, Nat.add_sub_cancel, A087691.P2232459635276389285.a, A087691.P847001691907876156.a, A002144, A002144.P15538936588089724505.f1, A002144.P15538936588089724505.a, A002145, A002145.P4185971227795926526.f1, A002145.P4185971227795926526.a, A022757, A022757.P13043222127189136114.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087691

/-! ## A087691.P10132217475127522202

`A002145(n+1)/A002144(n+1)*A048630(n+1)`
-/

namespace A087691.P10132217475127522202
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002145 (n + 1) : ℚ) / (A002144 (n + 1) : ℚ) * (A048630 (n + 1) : ℚ)

end

end A087691.P10132217475127522202

namespace A087691

/-- `A002145(n+1)/A002144(n+1)*A048630(n+1)` -/
def P10132217475127522202.Spec : Prop :=
  ∀ n, P10132217475127522202.a n = (A087691 (n + 1) : ℚ)

end A087691

/-! ## A087691.P11836923567451162880

`A045326(2+n)²`
-/

namespace A087691.P11836923567451162880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045326 (2 + n) ^ 2

end

end A087691.P11836923567451162880

namespace A087691

/-- `A045326(2+n)²` -/
def P11836923567451162880.Spec : Prop :=
  ∀ n, P11836923567451162880.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P5951885800661545932

`A002145(n+1)*A045326(n+2)`
-/

namespace A087691.P5951885800661545932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002145 (n + 1) * A045326 (n + 2)

end

end A087691.P5951885800661545932

namespace A087691

/-- `A002145(n+1)*A045326(n+2)` -/
def P5951885800661545932.Spec : Prop :=
  ∀ n, P5951885800661545932.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P12542494564281045912

`(A022757(n+1)-A002313(n+2))*A002145(n+1)`
-/

namespace A087691.P12542494564281045912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A022757 (n + 1) - A002313 (n + 2)) * A002145 (n + 1)

end

end A087691.P12542494564281045912

namespace A087691

/-- `(A022757(n+1)-A002313(n+2))*A002145(n+1)` -/
def P12542494564281045912.Spec : Prop :=
  ∀ n, P12542494564281045912.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P1037241698127639586

`record[A080088(n+2)²]`
-/

namespace A087691.P1037241698127639586
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080088 (n + 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087691.P1037241698127639586

namespace A087691

/-- `record[A080088(n+2)²]` -/
def P1037241698127639586.Spec : Prop :=
  ∀ n, P1037241698127639586.a n = A087691 (n + 1)

end A087691

/-! ## A087691.P14836140032868986302

`A001248(A080148(n+1))`
-/

namespace A087691.P14836140032868986302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001248 (A080148 (n + 1)).toNat

end

end A087691.P14836140032868986302

namespace A087691

/-- `A001248(A080148(n+1))` -/
def P14836140032868986302.Spec : Prop :=
  ∀ n, P14836140032868986302.a n = A087691 (n + 1)

end A087691

/-!
# A087692: Number of cubes in multiplicative group modulo n.

The programs for A087692, the canonical program `A087692.P12632502844116438028` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087692 has offset 1).

The definition of A087692 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A060839, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A087692.P12632502844116438028

`A000010(n+1)/A060839(n+1)`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A087692

/-- `A000010(n+1)/A060839(n+1)` -/
def P12632502844116438028.Spec : Prop :=
  ∀ n, P12632502844116438028.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P14815720998810141369

`A115070(A282779(n+1))`
-/

namespace A087692.P14815720998810141369
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115070 (A282779 (n + 1)).toNat

end

end A087692.P14815720998810141369

namespace A087692

/-- `A115070(A282779(n+1))` -/
def P14815720998810141369.Spec : Prop :=
  ∀ n, P14815720998810141369.a n = A087692 (n + 1)

end A087692

/-! ## A087692.P11457931390674359131

`Δ[A002088(n)]/A060839(n+1)`
-/

namespace A087692.P11457931390674359131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (A060839 (n + 1) : ℚ)

end

end A087692.P11457931390674359131

namespace A087692

/-- `Δ[A002088(n)]/A060839(n+1)` -/
def P11457931390674359131.Spec : Prop :=
  ∀ n, P11457931390674359131.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P4792941280801331922

`A060594(n+1)*A293483(n+1)`
-/

namespace A087692.P4792941280801331922
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060594 (n + 1) * A293483 (n + 1)

end

end A087692.P4792941280801331922

namespace A087692

/-- `A060594(n+1)*A293483(n+1)` -/
def P4792941280801331922.Spec : Prop :=
  ∀ n, P4792941280801331922.a n = A087692 (n + 1)

end A087692

/-! ## A087692.P5167624525718298946

`(A155828(n+1)+1)*A293483(n+1)`
-/

namespace A087692.P5167624525718298946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A155828 (n + 1) + 1) * A293483 (n + 1)

end

end A087692.P5167624525718298946

namespace A087692

/-- `(A155828(n+1)+1)*A293483(n+1)` -/
def P5167624525718298946.Spec : Prop :=
  ∀ n, P5167624525718298946.a n = A087692 (n + 1)

end A087692

/-! ## A087692.P11470208681659423508

`∑{d}[n+1, A114643(#)]*A293483(n+1)`
-/

namespace A087692.P11470208681659423508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ d ∈ Nat.divisors (f1 n), A114643 d) * A293483 (n + 1)

end

end A087692.P11470208681659423508

namespace A087692

/-- `∑{d}[n+1, A114643(#)]*A293483(n+1)` -/
def P11470208681659423508.Spec : Prop :=
  ∀ n, P11470208681659423508.a n = A087692 (n + 1)

end A087692

/-! ## A087692.P4529361121976464596

`2^(A046072(n+1)-C(n, n²))*A293483(n+1)`
-/

namespace A087692.P4529361121976464596
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A046072 (n + 1) - (Nat.choose n (n ^ 2) : ℤ) : ℤ) * (A293483 (n + 1) : ℚ)

end

end A087692.P4529361121976464596

namespace A087692

/-- `2^(A046072(n+1)-C(n, n²))*A293483(n+1)` -/
def P4529361121976464596.Spec : Prop :=
  ∀ n, P4529361121976464596.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P14232382563070299255

`A293483(n+1)*A322362(A319100(n+1))`
-/

namespace A087692.P14232382563070299255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293483 (n + 1) * A322362 (A319100 (n + 1)).toNat

end

end A087692.P14232382563070299255

namespace A087692

/-- `A293483(n+1)*A322362(A319100(n+1))` -/
def P14232382563070299255.Spec : Prop :=
  ∀ n, P14232382563070299255.a n = A087692 (n + 1)

end A087692

/-! ## A087692.P16860724244118665785

`lcm(A028233(A293484(n+1)), A293483(n+1))`
-/

namespace A087692.P16860724244118665785
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A028233 (A293484 (n + 1)).toNat) (A293483 (n + 1))

end

end A087692.P16860724244118665785

namespace A087692

/-- `lcm(A028233(A293484(n+1)), A293483(n+1))` -/
def P16860724244118665785.Spec : Prop :=
  ∀ n, (P16860724244118665785.a n : ℤ) = A087692 (n + 1)

end A087692

/-! ## A087692.P7805982890264724805

`(A002088(n+1)-A002088(n))/A060839(n+1)`
-/

namespace A087692.P7805982890264724805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002088 (n + 1) - A002088 n : ℚ) / (A060839 (n + 1) : ℚ)

end

end A087692.P7805982890264724805

namespace A087692

/-- `(A002088(n+1)-A002088(n))/A060839(n+1)` -/
def P7805982890264724805.Spec : Prop :=
  ∀ n, P7805982890264724805.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P3271079855512410998

`A046073(n+1)*A060594(n+1)/A060839(n+1)`
-/

namespace A087692.P3271079855512410998
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046073 (n + 1) * A060594 (n + 1) : ℚ) / (A060839 (n + 1) : ℚ)

end

end A087692.P3271079855512410998

namespace A087692

/-- `A046073(n+1)*A060594(n+1)/A060839(n+1)` -/
def P3271079855512410998.Spec : Prop :=
  ∀ n, P3271079855512410998.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P5609192431759896468

`A115069(n+1)/A060839(n+1)*A115070(n+1)`
-/

namespace A087692.P5609192431759896468
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A115069 (n + 1) : ℚ) / (A060839 (n + 1) : ℚ) * (A115070 (n + 1) : ℚ)

end

end A087692.P5609192431759896468

namespace A087692

/-- `A115069(n+1)/A060839(n+1)*A115070(n+1)` -/
def P5609192431759896468.Spec : Prop :=
  ∀ n, P5609192431759896468.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P6895513062433885874

`A000010(n+1)/A046073(n+1)*A293483(n+1)`
-/

namespace A087692.P6895513062433885874
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) / (A046073 (n + 1) : ℚ) * (A293483 (n + 1) : ℚ)

end

end A087692.P6895513062433885874

namespace A087692

/-- `A000010(n+1)/A046073(n+1)*A293483(n+1)` -/
def P6895513062433885874.Spec : Prop :=
  ∀ n, P6895513062433885874.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P4523473708958508230

`A000010(n+1)*A060594(n+1)/A319100(n+1)`
-/

namespace A087692.P4523473708958508230
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) * A060594 (n + 1) : ℚ) / (A319100 (n + 1) : ℚ)

end

end A087692.P4523473708958508230

namespace A087692

/-- `A000010(n+1)*A060594(n+1)/A319100(n+1)` -/
def P4523473708958508230.Spec : Prop :=
  ∀ n, P4523473708958508230.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P16252614155953289021

`A073103(n+1)/A060839(n+1)*A250207(n+1)`
-/

namespace A087692.P16252614155953289021
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A073103 (n + 1) : ℚ) / (A060839 (n + 1) : ℚ) * (A250207 (n + 1) : ℚ)

end

end A087692.P16252614155953289021

namespace A087692

/-- `A073103(n+1)/A060839(n+1)*A250207(n+1)` -/
def P16252614155953289021.Spec : Prop :=
  ∀ n, P16252614155953289021.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P12593485477891395226

`A247257(n+1)/A060839(n+1)*A293485(n+1)`
-/

namespace A087692.P12593485477891395226
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247257 (n + 1) : ℚ) / (A060839 (n + 1) : ℚ) * (A293485 (n + 1) : ℚ)

end

end A087692.P12593485477891395226

namespace A087692

/-- `A247257(n+1)/A060839(n+1)*A293485(n+1)` -/
def P12593485477891395226.Spec : Prop :=
  ∀ n, P12593485477891395226.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P4055675748009250483

`A293482(n+1)/A060839(n+1)*A319099(n+1)`
-/

namespace A087692.P4055675748009250483
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293482 (n + 1) : ℚ) / (A060839 (n + 1) : ℚ) * (A319099 (n + 1) : ℚ)

end

end A087692.P4055675748009250483

namespace A087692

/-- `A293482(n+1)/A060839(n+1)*A319099(n+1)` -/
def P4055675748009250483.Spec : Prop :=
  ∀ n, P4055675748009250483.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P5782137382494564910

`A293484(n+1)/A060839(n+1)*A319101(n+1)`
-/

namespace A087692.P5782137382494564910
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293484 (n + 1) : ℚ) / (A060839 (n + 1) : ℚ) * (A319101 (n + 1) : ℚ)

end

end A087692.P5782137382494564910

namespace A087692

/-- `A293484(n+1)/A060839(n+1)*A319101(n+1)` -/
def P5782137382494564910.Spec : Prop :=
  ∀ n, P5782137382494564910.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P17664962287733682038

`A000010(n+1)²/(A046073(n+1)*A319100(n+1))`
-/

namespace A087692.P17664962287733682038
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) ^ 2 : ℚ) / (A046073 (n + 1) * A319100 (n + 1) : ℚ)

end

end A087692.P17664962287733682038

namespace A087692

/-- `A000010(n+1)²/(A046073(n+1)*A319100(n+1))` -/
def P17664962287733682038.Spec : Prop :=
  ∀ n, P17664962287733682038.a n = (A087692 (n + 1) : ℚ)

end A087692

/-! ## A087692.P17633428933611541832

`A293483(n+1)²/A046073(n+1)*A319100(n+1)`
-/

namespace A087692.P17633428933611541832
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A293483 (n + 1) ^ 2 : ℚ) / (A046073 (n + 1) : ℚ) * (A319100 (n + 1) : ℚ)

end

end A087692.P17633428933611541832

namespace A087692

/-- `A293483(n+1)²/A046073(n+1)*A319100(n+1)` -/
def P17633428933611541832.Spec : Prop :=
  ∀ n, P17633428933611541832.a n = (A087692 (n + 1) : ℚ)

end A087692

/-!
# A087693: Lesser twin prime p such that 2^p-1 is composite.

The programs for A087693, the canonical program `A087693.P16308165039062413688` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087693 has offset 0).

The definition of A087693 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1268 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087693.P16308165039062413688

`p?[A054723(n+1)+2]-2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087693

/-- `p?[A054723(n+1)+2]-2` -/
def P16308165039062413688.Spec : Prop :=
  ∀ n, P16308165039062413688.a n = A087693 n

theorem P16308165039062413688.correct : P16308165039062413688.Spec := by
  intro n
  simp only [A087693]

end A087693

/-! ## A087693.P12456975241613011253

`∩[A001359(n+1), A054723(n+1)]`
-/

namespace A087693.P12456975241613011253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001359 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P12456975241613011253

namespace A087693

/-- `∩[A001359(n+1), A054723(n+1)]` -/
def P12456975241613011253.Spec : Prop :=
  ∀ n, (P12456975241613011253.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P7569110267607121939

`∩[A001838(n+1), A054723(n+1)]`
-/

namespace A087693.P7569110267607121939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001838 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P7569110267607121939

namespace A087693

/-- `∩[A001838(n+1), A054723(n+1)]` -/
def P7569110267607121939.Spec : Prop :=
  ∀ n, (P7569110267607121939.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P5225311111901574925

`∩[A054723(n+1), A054799(n+1)]`
-/

namespace A087693.P5225311111901574925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054799 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P5225311111901574925

namespace A087693

/-- `∩[A054723(n+1), A054799(n+1)]` -/
def P5225311111901574925.Spec : Prop :=
  ∀ n, (P5225311111901574925.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P6834164850121510143

`∩[A054723(n+1), A063693(n+1)]`
-/

namespace A087693.P6834164850121510143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063693 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P6834164850121510143

namespace A087693

/-- `∩[A054723(n+1), A063693(n+1)]` -/
def P6834164850121510143.Spec : Prop :=
  ∀ n, (P6834164850121510143.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P16356679158101991951

`∩[A054723(n+1), A063700(n+1)]`
-/

namespace A087693.P16356679158101991951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P16356679158101991951

namespace A087693

/-- `∩[A054723(n+1), A063700(n+1)]` -/
def P16356679158101991951.Spec : Prop :=
  ∀ n, (P16356679158101991951.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P8725479415506556853

`∩[A054723(n+1), A065873(n+1)]`
-/

namespace A087693.P8725479415506556853
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065873 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P8725479415506556853

namespace A087693

/-- `∩[A054723(n+1), A065873(n+1)]` -/
def P8725479415506556853.Spec : Prop :=
  ∀ n, (P8725479415506556853.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P14546059702616623281

`∩[A054723(n+1), A066147(n+1)]`
-/

namespace A087693.P14546059702616623281
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066147 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P14546059702616623281

namespace A087693

/-- `∩[A054723(n+1), A066147(n+1)]` -/
def P14546059702616623281.Spec : Prop :=
  ∀ n, (P14546059702616623281.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P14986639872585985870

`∩[A054723(n+1), A067532(n+1)]`
-/

namespace A087693.P14986639872585985870
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067532 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P14986639872585985870

namespace A087693

/-- `∩[A054723(n+1), A067532(n+1)]` -/
def P14986639872585985870.Spec : Prop :=
  ∀ n, (P14986639872585985870.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P16900555166709822709

`∩[A054723(n+1), A072282(n+1)]`
-/

namespace A087693.P16900555166709822709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072282 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P16900555166709822709

namespace A087693

/-- `∩[A054723(n+1), A072282(n+1)]` -/
def P16900555166709822709.Spec : Prop :=
  ∀ n, (P16900555166709822709.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P1233203114538254176

`∩[A054723(n+1), A073534(n+1)]`
-/

namespace A087693.P1233203114538254176
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073534 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P1233203114538254176

namespace A087693

/-- `∩[A054723(n+1), A073534(n+1)]` -/
def P1233203114538254176.Spec : Prop :=
  ∀ n, (P1233203114538254176.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P8539439091763447541

`∩[A054723(n+1), A111166(n+1)]`
-/

namespace A087693.P8539439091763447541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111166 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P8539439091763447541

namespace A087693

/-- `∩[A054723(n+1), A111166(n+1)]` -/
def P8539439091763447541.Spec : Prop :=
  ∀ n, (P8539439091763447541.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P7951566652984383321

`∩[A054723(n+1), A124588(n+1)]`
-/

namespace A087693.P7951566652984383321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124588 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P7951566652984383321

namespace A087693

/-- `∩[A054723(n+1), A124588(n+1)]` -/
def P7951566652984383321.Spec : Prop :=
  ∀ n, (P7951566652984383321.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P15874508898677643159

`∩[A054723(n+1), A181747(n+1)]`
-/

namespace A087693.P15874508898677643159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181747 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P15874508898677643159

namespace A087693

/-- `∩[A054723(n+1), A181747(n+1)]` -/
def P15874508898677643159.Spec : Prop :=
  ∀ n, (P15874508898677643159.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P8125463966147013382

`∩[A054723(n+1), A238528(n+1)]`
-/

namespace A087693.P8125463966147013382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238528 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P8125463966147013382

namespace A087693

/-- `∩[A054723(n+1), A238528(n+1)]` -/
def P8125463966147013382.Spec : Prop :=
  ∀ n, (P8125463966147013382.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P861317198789168538

`∩[A054723(n+1), A274212(n+1)]`
-/

namespace A087693.P861317198789168538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274212 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P861317198789168538

namespace A087693

/-- `∩[A054723(n+1), A274212(n+1)]` -/
def P861317198789168538.Spec : Prop :=
  ∀ n, (P861317198789168538.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P13607089157055197145

`∩[A395788(n+1), A054723(n+1)]`
-/

namespace A087693.P13607089157055197145
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395788 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P13607089157055197145

namespace A087693

/-- `∩[A395788(n+1), A054723(n+1)]` -/
def P13607089157055197145.Spec : Prop :=
  ∀ n, (P13607089157055197145.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P5444346653821615964

`∩[A040976(n+1), A054723(n+1)]`
-/

namespace A087693.P5444346653821615964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P5444346653821615964

namespace A087693

/-- `∩[A040976(n+1), A054723(n+1)]` -/
def P5444346653821615964.Spec : Prop :=
  ∀ n, (P5444346653821615964.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P13928242318556136248

`∩[A054723(n+1), A078444(n+1)]`
-/

namespace A087693.P13928242318556136248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078444 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P13928242318556136248

namespace A087693

/-- `∩[A054723(n+1), A078444(n+1)]` -/
def P13928242318556136248.Spec : Prop :=
  ∀ n, (P13928242318556136248.a n : ℤ) = A087693 n

end A087693

/-! ## A087693.P9399884050231039300

`∩[A054723(n+1), A157049(n+1)]`
-/

namespace A087693.P9399884050231039300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157049 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087693.P9399884050231039300

namespace A087693

/-- `∩[A054723(n+1), A157049(n+1)]` -/
def P9399884050231039300.Spec : Prop :=
  ∀ n, (P9399884050231039300.a n : ℤ) = A087693 n

end A087693

/-!
# A087694: Number of solutions to x^2 + xy + y^2 == 0 (mod n).

The programs for A087694, the canonical program `A087694.P12240670254306234750` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087694 has offset 1).

The definition of A087694 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087694.P12240670254306234750

`∑{d}[n+1, A162397(#)*A227128((n+1)/#)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087694

/-- `∑{d}[n+1, A162397(#)*A227128((n+1)/#)]` -/
def P12240670254306234750.Spec : Prop :=
  ∀ n, P12240670254306234750.a n = A087694 (n + 1)

theorem P12240670254306234750.correct : P12240670254306234750.Spec := by
  intro n
  simp only [A087694, Nat.add_sub_cancel]

end A087694

/-! ## A087694.P4293245823120940297

`∑{d}[n+1, A131099(#)*A365428((n+1)/#)]`
-/

namespace A087694.P4293245823120940297
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A131099 d * A365428 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A087694.P4293245823120940297

namespace A087694

/-- `∑{d}[n+1, A131099(#)*A365428((n+1)/#)]` -/
def P4293245823120940297.Spec : Prop :=
  ∀ n, P4293245823120940297.a n = A087694 (n + 1)

end A087694

/-!
# A087695: Numbers n such that n + 3 and n - 3 are both prime.

The programs for A087695, the canonical program `A087695.P4000952237766351123` is in `Seq.B005.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087695 has offset 1).

The definition of A087695 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A046117, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A087695.P4000952237766351123

`A046117(n+1)-3`

The canonical program, it is in `Seq.B005.C000`.
-/

namespace A087695

/-- `A046117(n+1)-3` -/
def P4000952237766351123.Spec : Prop :=
  ∀ n, P4000952237766351123.a n = A087695 (n + 1)

theorem P4000952237766351123.correct : P4000952237766351123.Spec := by
  intro n
  simp only [A087695, Nat.add_sub_cancel]

end A087695

/-! ## A087695.P18069750131934654300

`A023201(1+n)+3`
-/

namespace A087695.P18069750131934654300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (1 + n) + 3

end

end A087695.P18069750131934654300

namespace A087695

/-- `A023201(1+n)+3` -/
def P18069750131934654300.Spec : Prop :=
  ∀ n, P18069750131934654300.a n = A087695 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18069750131934654300.correct : P18069750131934654300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A087695] [A087695.P18069750131934654300.a, A087695.P4000952237766351123.a] [A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A046117, A046117.P460302525211984613.a, A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052928, A052928.P15665125645728880594.a]

end A087695

/-! ## A087695.P10536504863596378224

`2*A088763(1+n)`
-/

namespace A087695.P10536504863596378224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088763 (1 + n)

end

end A087695.P10536504863596378224

namespace A087695

/-- `2*A088763(1+n)` -/
def P10536504863596378224.Spec : Prop :=
  ∀ n, P10536504863596378224.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P15568898283200226107

`A104010(n+1)/2`
-/

namespace A087695.P15568898283200226107
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A104010 (n + 1) : ℚ) / 2

end

end A087695.P15568898283200226107

namespace A087695

/-- `A104010(n+1)/2` -/
def P15568898283200226107.Spec : Prop :=
  ∀ n, P15568898283200226107.a n = (A087695 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P15568898283200226107.correct : P15568898283200226107.Spec := by
  intro n
  simp only [A087695, Nat.add_sub_cancel, A087695.P15568898283200226107.a, A087695.P4000952237766351123.a, A046117, A046117.P460302525211984613.a, A104010, A104010.P5743034670165287868.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A281006, A281006.P4753203276795461863.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087695

/-! ## A087695.P17868403813825871001

`ceil(sqrt(A111192(n+1)))`
-/

namespace A087695.P17868403813825871001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A111192 (n + 1) : ℝ)⌉

end

end A087695.P17868403813825871001

namespace A087695

/-- `ceil(sqrt(A111192(n+1)))` -/
def P17868403813825871001.Spec : Prop :=
  ∀ n, P17868403813825871001.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P9550982614454948082

`A088763(n+1)+A088763(n+1)`
-/

namespace A087695.P9550982614454948082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088763 (n + 1) + A088763 (n + 1)

end

end A087695.P9550982614454948082

namespace A087695

/-- `A088763(n+1)+A088763(n+1)` -/
def P9550982614454948082.Spec : Prop :=
  ∀ n, P9550982614454948082.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P13103634799651329098

`A067831(n+2)-3`
-/

namespace A087695.P13103634799651329098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067831 (n + 2) - 3

end

end A087695.P13103634799651329098

namespace A087695

/-- `A067831(n+2)-3` -/
def P13103634799651329098.Spec : Prop :=
  ∀ n, P13103634799651329098.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P9892321368557627293

`A172071(n+2)-3`
-/

namespace A087695.P9892321368557627293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172071 (n + 2) - 3

end

end A087695.P9892321368557627293

namespace A087695

/-- `A172071(n+2)-3` -/
def P9892321368557627293.Spec : Prop :=
  ∀ n, P9892321368557627293.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P3542737076866856153

`A172988(n+2)-3`
-/

namespace A087695.P3542737076866856153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172988 (n + 2) - 3

end

end A087695.P3542737076866856153

namespace A087695

/-- `A172988(n+2)-3` -/
def P3542737076866856153.Spec : Prop :=
  ∀ n, P3542737076866856153.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P12473612379173710177

`(A046117(n+1)+p?[A015914(n+1)])/2`
-/

namespace A087695.P12473612379173710177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A046117 (n + 1) + f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / 2

end

end A087695.P12473612379173710177

namespace A087695

/-- `(A046117(n+1)+p?[A015914(n+1)])/2` -/
def P12473612379173710177.Spec : Prop :=
  ∀ n, P12473612379173710177.a n = (A087695 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12473612379173710177.correct : P12473612379173710177.Spec := by
  intro n
  simp only [A087695, Nat.add_sub_cancel, A087695.P12473612379173710177.f1, A087695.P12473612379173710177.a, A087695.P4000952237766351123.a, A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A046117, A046117.P460302525211984613.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052928, A052928.P15665125645728880594.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A087695

/-! ## A087695.P10294343375100748633

`p?[A262084(n+1)]+3`
-/

namespace A087695.P10294343375100748633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 3

end

end A087695.P10294343375100748633

namespace A087695

/-- `p?[A262084(n+1)]+3` -/
def P10294343375100748633.Spec : Prop :=
  ∀ n, P10294343375100748633.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P7727308117983949106

`A156274(Δ[n²])+3`
-/

namespace A087695.P7727308117983949106
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156274 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 3

end

end A087695.P7727308117983949106

namespace A087695

/-- `A156274(Δ[n²])+3` -/
def P7727308117983949106.Spec : Prop :=
  ∀ n, P7727308117983949106.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P2489885305693604394

`p?[A000040(n+1)+6]-3`
-/

namespace A087695.P2489885305693604394
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 6

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 3

end

end A087695.P2489885305693604394

namespace A087695

/-- `p?[A000040(n+1)+6]-3` -/
def P2489885305693604394.Spec : Prop :=
  ∀ n, P2489885305693604394.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P7819443096135029756

`p?[A006093(n+1)+7]-3`
-/

namespace A087695.P7819443096135029756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 3

end

end A087695.P7819443096135029756

namespace A087695

/-- `p?[A006093(n+1)+7]-3` -/
def P7819443096135029756.Spec : Prop :=
  ∀ n, P7819443096135029756.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P5304976137429917187

`A086801(A172072(n+2))`
-/

namespace A087695.P5304976137429917187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (A172072 (n + 2)).toNat

end

end A087695.P5304976137429917187

namespace A087695

/-- `A086801(A172072(n+2))` -/
def P5304976137429917187.Spec : Prop :=
  ∀ n, P5304976137429917187.a n = A087695 (n + 1)

end A087695

/-! ## A087695.P16177934618573934638

`∩[A086801(n+1), A113935(n+1)]`
-/

namespace A087695.P16177934618573934638
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087695.P16177934618573934638

namespace A087695

/-- `∩[A086801(n+1), A113935(n+1)]` -/
def P16177934618573934638.Spec : Prop :=
  ∀ n, (P16177934618573934638.a n : ℤ) = A087695 (n + 1)

end A087695

/-! ## A087695.P9909250219594828363

`∩[A113935(n+1), A154115(n+1)]`
-/

namespace A087695.P9909250219594828363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113935 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154115 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087695.P9909250219594828363

namespace A087695

/-- `∩[A113935(n+1), A154115(n+1)]` -/
def P9909250219594828363.Spec : Prop :=
  ∀ n, (P9909250219594828363.a n : ℤ) = A087695 (n + 1)

end A087695

/-! ## A087695.P10421498753232524087

`∩[A086801(n+1), A298252(n+1)]`
-/

namespace A087695.P10421498753232524087
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086801 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087695.P10421498753232524087

namespace A087695

/-- `∩[A086801(n+1), A298252(n+1)]` -/
def P10421498753232524087.Spec : Prop :=
  ∀ n, (P10421498753232524087.a n : ℤ) = A087695 (n + 1)

end A087695

/-! ## A087695.P5226980684061291984

`∩[A154115(n+1), A298252(n+1)]`
-/

namespace A087695.P5226980684061291984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154115 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087695.P5226980684061291984

namespace A087695

/-- `∩[A154115(n+1), A298252(n+1)]` -/
def P5226980684061291984.Spec : Prop :=
  ∀ n, (P5226980684061291984.a n : ℤ) = A087695 (n + 1)

end A087695

/-! ## A087695.P8906713025451750943

`∩[A169606(n+1), A298252(n+1)]`
-/

namespace A087695.P8906713025451750943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169606 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087695.P8906713025451750943

namespace A087695

/-- `∩[A169606(n+1), A298252(n+1)]` -/
def P8906713025451750943.Spec : Prop :=
  ∀ n, (P8906713025451750943.a n : ℤ) = A087695 (n + 1)

end A087695

/-!
# A087696: Numbers n such that n + 5 and n - 5 are both prime.

The programs for A087696, there is no canonical definition to state claims against.
-/

/-! ## A087696.P7473165136190847300

`2*A088765(1+n)`
-/

namespace A087696.P7473165136190847300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088765 (1 + n)

end

end A087696.P7473165136190847300

/-! ## A087696.P7797052844795926656

`A023203(1+n)+5`
-/

namespace A087696.P7797052844795926656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023203 (1 + n) + 5

end

end A087696.P7797052844795926656

/-! ## A087696.P1053094940613537328

`A092146(1+n)-5`
-/

namespace A087696.P1053094940613537328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092146 (1 + n) - 5

end

end A087696.P1053094940613537328

/-! ## A087696.P12039877379488378463

`A088765(n+1)+A088765(n+1)`
-/

namespace A087696.P12039877379488378463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088765 (n + 1) + A088765 (n + 1)

end

end A087696.P12039877379488378463

/-! ## A087696.P18407517282474337382

`A140445(Δ[n²])+5`
-/

namespace A087696.P18407517282474337382
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140445 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat + 5

end

end A087696.P18407517282474337382

/-! ## A087696.P4979970170978909906

`p?[A175225(n+1)]-5`
-/

namespace A087696.P4979970170978909906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175225 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 5

end

end A087696.P4979970170978909906

/-! ## A087696.P17837675948505059992

`p?[A040976(n+1)-8]+5`
-/

namespace A087696.P17837675948505059992
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (n + 1) - 8

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 5

end

end A087696.P17837675948505059992

/-! ## A087696.P17690047911893567132

`p?[A000040(n+1)+10]-5`
-/

namespace A087696.P17690047911893567132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 10

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 5

end

end A087696.P17690047911893567132

/-! ## A087696.P5178259788887215453

`abs(5-p?[A008864(n+1)+9])`
-/

namespace A087696.P5178259788887215453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1) + 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |5 - f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)|

end

end A087696.P5178259788887215453

/-! ## A087696.P7324646285889542909

`∩[A175222(n+1), A173064(n+3)]`
-/

namespace A087696.P7324646285889542909
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173064 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087696.P7324646285889542909

/-! ## A087696.P1549617221913708221

`2*∩[A089038(n+1), A089253(n+1)]`
-/

namespace A087696.P1549617221913708221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089038 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089253 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087696.P1549617221913708221

/-! ## A087696.P10839933447309560105

`A004277(A088765(n+1))`
-/

namespace A087696.P10839933447309560105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A088765 (n + 1)).toNat

end

end A087696.P10839933447309560105

/-! ## A087696.P14098010903665610142

`A020710(A015916(n+1))`
-/

namespace A087696.P14098010903665610142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020710 (A015916 (n + 1)).toNat

end

end A087696.P14098010903665610142

/-! ## A087696.P5453955822328705998

`A023447(A092146(n+1))`
-/

namespace A087696.P5453955822328705998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023447 (A092146 (n + 1)).toNat

end

end A087696.P5453955822328705998

/-! ## A087696.P17896651258467217121

`A107820(A023203(n+1))`
-/

namespace A087696.P17896651258467217121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107820 (A023203 (n + 1)).toNat

end

end A087696.P17896651258467217121

/-! ## A087696.P616073269225130479

`A023452(2*A092146(n+1))/2`
-/

namespace A087696.P616073269225130479
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023452 (2 * A092146 (n + 1)).toNat : ℚ) / 2

end

end A087696.P616073269225130479

/-!
# A087697: Numbers k such that k + 7 and k - 7 are both prime.

The programs for A087697, there is no canonical definition to state claims against.
-/

/-! ## A087697.P12515451408221832265

`2*A088767(1+n)`
-/

namespace A087697.P12515451408221832265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088767 (1 + n)

end

end A087697.P12515451408221832265

/-! ## A087697.P4751610990398679912

`A153417(1+n)+7`
-/

namespace A087697.P4751610990398679912
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153417 (1 + n) + 7

end

end A087697.P4751610990398679912

/-! ## A087697.P35101403906098333

`A098933(1+n)-7`
-/

namespace A087697.P35101403906098333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098933 (1 + n) - 7

end

end A087697.P35101403906098333

/-! ## A087697.P4746926806448433061

`A088767(n+1)+A088767(n+1)`
-/

namespace A087697.P4746926806448433061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088767 (n + 1) + A088767 (n + 1)

end

end A087697.P4746926806448433061

/-! ## A087697.P7776695882664214301

`A140446(2*n+1)+7`
-/

namespace A087697.P7776695882664214301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140446 (2 * n + 1) + 7

end

end A087697.P7776695882664214301

/-! ## A087697.P3797766531631453900

`p?[A000040(n+1)+14]-7`
-/

namespace A087697.P3797766531631453900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 14

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 7

end

end A087697.P3797766531631453900

/-! ## A087697.P6492792862840990933

`2*∩[A089192(n+1), A105760(n+1)]`
-/

namespace A087697.P6492792862840990933
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087697.P6492792862840990933

/-! ## A087697.P12220326056705163033

`2*∩[A089192(n+1), A161720(n+3)]`
-/

namespace A087697.P12220326056705163033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089192 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161720 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087697.P12220326056705163033

/-! ## A087697.P12689133769089325837

`record[A006530(A000040(n+2)+14)-7]`
-/

namespace A087697.P12689133769089325837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A000040 (n + 2) + 14).toNat - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A087697.P12689133769089325837

/-! ## A087697.P16098374057921919258

`2*abs((p?[A209259(n)+14]-7)/2)`
-/

namespace A087697.P16098374057921919258
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209259 n + 14

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * |(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 7 : ℚ) / 2|

end

end A087697.P16098374057921919258

/-! ## A087697.P1614743419545023251

`A004277(A088767(n+1))`
-/

namespace A087697.P1614743419545023251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A088767 (n + 1)).toNat

end

end A087697.P1614743419545023251

/-! ## A087697.P8386409203897717927

`A023449(A098933(n+1))`
-/

namespace A087697.P8386409203897717927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023449 (A098933 (n + 1)).toNat

end

end A087697.P8386409203897717927

/-! ## A087697.P1830137275370034407

`A020719(A153417(n+1))`
-/

namespace A087697.P1830137275370034407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020719 (A153417 (n + 1)).toNat

end

end A087697.P1830137275370034407

/-! ## A087697.P16087674450642409082

`p?[A023456(A000040(n+1))]+7`
-/

namespace A087697.P16087674450642409082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023456 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 7

end

end A087697.P16087674450642409082

/-! ## A087697.P4258287009869967660

`record[A014963(A000040(n+2)+14)]-7`
-/

namespace A087697.P4258287009869967660
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A000040 (n + 2) + 14).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 7

end

end A087697.P4258287009869967660

/-!
# A087698: Triangle read by rows, giving T(n,k) = maximum number of examples (Boolean inputs) at Hamming distance 2 for symmetric Boolean functions that can have different outputs.

The programs for A087698, the canonical program `A087698.P14480629531617901505` is in `Seq.B003.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087698 has offset 0).

The definition of A087698 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087698.P6760266397490912284

`T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=0`
-/

namespace A087698.P6760266397490912284
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 0] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A087698.P6760266397490912284

namespace A087698

/-- `T(n-1,k)+T(n-1,k-1)` -/
def P6760266397490912284.Spec : Prop :=
  ∀ n, (P6760266397490912284.a n : ℤ) = A087698 n

end A087698

/-! ## A087698.P2940150850203869891

`T(n-1,k)-floor(-T(n-1,k-1))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A087698.P2940150850203869891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 0] fun n a =>
  SequenceMachineLib.triUp a n - (-SequenceMachineLib.triUpLeft a n)

end

end A087698.P2940150850203869891

namespace A087698

/-- `T(n-1,k)-floor(-T(n-1,k-1))` -/
def P2940150850203869891.Spec : Prop :=
  ∀ n, P2940150850203869891.a n = A087698 n

end A087698

/-! ## A087698.P6158150222355342910

`2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=0`
-/

namespace A087698.P6158150222355342910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 0] fun n a =>
  2 * SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n)

end

end A087698.P6158150222355342910

namespace A087698

/-- `2*T(n-1,k-1)-(T(n-1,k-1)-T(n-1,k))` -/
def P6158150222355342910.Spec : Prop :=
  ∀ n, P6158150222355342910.a n = A087698 n

end A087698

/-! ## A087698.P17968546603511906849

`T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=0, a(5)=1, a(6)=1, a(7)=1`
-/

namespace A087698.P17968546603511906849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 0, 1, 1, 1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n

end

end A087698.P17968546603511906849

namespace A087698

/-- `T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)` -/
def P17968546603511906849.Spec : Prop :=
  ∀ n, (P17968546603511906849.a n : ℤ) = A087698 n

end A087698

/-! ## A087698.P14447508772120457239

`T(row(n)-1, row(n)-col(n))+T(n-1,k)` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=0`
-/

namespace A087698.P14447508772120457239
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 1, 1, 0] fun n a =>
  SequenceMachineLib.triAt a ((SequenceMachineLib.triRow n : ℤ) - 1) ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ)) + SequenceMachineLib.triUp a n

end

end A087698.P14447508772120457239

namespace A087698

/-- `T(row(n)-1, row(n)-col(n))+T(n-1,k)` -/
def P14447508772120457239.Spec : Prop :=
  ∀ n, (P14447508772120457239.a n : ℤ) = A087698 n

end A087698

/-! ## A087698.P14480629531617901505

`abs(A159853(n))`

The canonical program, it is in `Seq.B003.C001`.
-/

namespace A087698

/-- `abs(A159853(n))` -/
def P14480629531617901505.Spec : Prop :=
  ∀ n, P14480629531617901505.a n = A087698 n

theorem P14480629531617901505.correct : P14480629531617901505.Spec := by
  intro n
  simp only [A087698]

end A087698

/-! ## A087698.P2349525729759945610

`A159853(char[1]+n)`
-/

namespace A087698.P2349525729759945610
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159853 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A087698.P2349525729759945610

namespace A087698

/-- `A159853(char[1]+n)` -/
def P2349525729759945610.Spec : Prop :=
  ∀ n, P2349525729759945610.a n = A087698 n

end A087698

/-! ## A087698.P7514672470229368935

`(T(n-1,k)+T(n-1,k-1))%A029841(n)` with `a(0)=1`
-/

namespace A087698.P7514672470229368935
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n) (A029841 n)

end

end A087698.P7514672470229368935

namespace A087698

/-- `(T(n-1,k)+T(n-1,k-1))%A029841(n)` -/
def P7514672470229368935.Spec : Prop :=
  ∀ n, P7514672470229368935.a n = A087698 n

end A087698

/-! ## A087698.P1484431554428607165

`(T(n-1,k-1)+T(n-1,k))%A261638(n)` with `a(0)=1`
-/

namespace A087698.P1484431554428607165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.tmod (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n) (A261638 n)

end

end A087698.P1484431554428607165

namespace A087698

/-- `(T(n-1,k-1)+T(n-1,k))%A261638(n)` -/
def P1484431554428607165.Spec : Prop :=
  ∀ n, P1484431554428607165.a n = A087698 n

end A087698

/-! ## A087698.P10884297026843244178

`A028326(n)-A028275(n)`
-/

namespace A087698.P10884297026843244178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028326 n - A028275 n

end

end A087698.P10884297026843244178

namespace A087698

/-- `A028326(n)-A028275(n)` -/
def P10884297026843244178.Spec : Prop :=
  ∀ n, P10884297026843244178.a n = A087698 n

/-- Found by the tactic `unfold_references`. -/
theorem P10884297026843244178.correct : P10884297026843244178.Spec := by
  intro n
  simp only [A087698, Nat.add_sub_cancel, A087698.P10884297026843244178.a, A087698.P14480629531617901505.a, A028275, A028275.P981092791414747383.a, A028326, A028326.P7676793339942299677.a, A159853, A159853.P10122269261997446491.f1, A159853.P10122269261997446491.a, A083920, A083920.P13248752610546876947.a, A097805, A097805.P1755176267250853107.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A087698

/-! ## A087698.P14283602712844959096

`gcd(A000038(n), A159853(n))`
-/

namespace A087698.P14283602712844959096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A159853 n)

end

end A087698.P14283602712844959096

namespace A087698

/-- `gcd(A000038(n), A159853(n))` -/
def P14283602712844959096.Spec : Prop :=
  ∀ n, (P14283602712844959096.a n : ℤ) = A087698 n

end A087698

/-! ## A087698.P4566207984325747160

`lcm(A020985(n), A159853(n))`
-/

namespace A087698.P4566207984325747160
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A159853 n)

end

end A087698.P4566207984325747160

namespace A087698

/-- `lcm(A020985(n), A159853(n))` -/
def P4566207984325747160.Spec : Prop :=
  ∀ n, (P4566207984325747160.a n : ℤ) = A087698 n

end A087698

/-! ## A087698.P1252571424138760070

`A109128(n)+1-A028275(n)`
-/

namespace A087698.P1252571424138760070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109128 n + (1 - A028275 n)

end

end A087698.P1252571424138760070

namespace A087698

/-- `A109128(n)+1-A028275(n)` -/
def P1252571424138760070.Spec : Prop :=
  ∀ n, P1252571424138760070.a n = A087698 n

/-- Found by the tactic `unfold_references`. -/
theorem P1252571424138760070.correct : P1252571424138760070.Spec := by
  intro n
  simp only [A087698, Nat.add_sub_cancel, A087698.P1252571424138760070.a, A087698.P14480629531617901505.a, A028275, A028275.P981092791414747383.a, A109128, A109128.P7867596798531783597.a, A159853, A159853.P10122269261997446491.f1, A159853.P10122269261997446491.a, A028326, A028326.P7676793339942299677.a, A083920, A083920.P13248752610546876947.a, A097805, A097805.P1755176267250853107.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A087698

/-! ## A087698.P15750702826237856230

`A072405(n)+1-A323211(n)`
-/

namespace A087698.P15750702826237856230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072405 n + (1 - A323211 n)

end

end A087698.P15750702826237856230

namespace A087698

/-- `A072405(n)+1-A323211(n)` -/
def P15750702826237856230.Spec : Prop :=
  ∀ n, P15750702826237856230.a n = A087698 n

end A087698

/-! ## A087698.P6147210303819498260

`2*A007318(n)-A028275(n)`
-/

namespace A087698.P6147210303819498260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A007318 n - A028275 n

end

end A087698.P6147210303819498260

namespace A087698

/-- `2*A007318(n)-A028275(n)` -/
def P6147210303819498260.Spec : Prop :=
  ∀ n, P6147210303819498260.a n = A087698 n

/-- Found by the tactic `unfold_references`. -/
theorem P6147210303819498260.correct : P6147210303819498260.Spec := by
  intro n
  simp only [A087698, Nat.add_sub_cancel, A087698.P6147210303819498260.a, A087698.P14480629531617901505.a, A007318, A007318.P11755526479805562006.a, A028275, A028275.P981092791414747383.a, A159853, A159853.P10122269261997446491.f1, A159853.P10122269261997446491.a, A028326, A028326.P7676793339942299677.a, A083920, A083920.P13248752610546876947.a, A097805, A097805.P1755176267250853107.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A087698

/-! ## A087698.P14942565357753920275

`2*A072405(n)-A007318(n)`
-/

namespace A087698.P14942565357753920275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072405 n - A007318 n

end

end A087698.P14942565357753920275

namespace A087698

/-- `2*A072405(n)-A007318(n)` -/
def P14942565357753920275.Spec : Prop :=
  ∀ n, P14942565357753920275.a n = A087698 n

end A087698

/-! ## A087698.P7830327622783536199

`2*A072405(n)-abs(A108086(n))`
-/

namespace A087698.P7830327622783536199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072405 n - |A108086 n|

end

end A087698.P7830327622783536199

namespace A087698

/-- `2*A072405(n)-abs(A108086(n))` -/
def P7830327622783536199.Spec : Prop :=
  ∀ n, P7830327622783536199.a n = A087698 n

end A087698

/-! ## A087698.P7303360024930162953

`2*A072405(n)-abs(A130595(n))`
-/

namespace A087698.P7303360024930162953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072405 n - |A130595 n|

end

end A087698.P7303360024930162953

namespace A087698

/-- `2*A072405(n)-abs(A130595(n))` -/
def P7303360024930162953.Spec : Prop :=
  ∀ n, P7303360024930162953.a n = A087698 n

end A087698

/-! ## A087698.P4476970852584521056

`2*A072405(n)-sqrt(A008459(n))`
-/

namespace A087698.P4476970852584521056
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 * A072405 n : ℝ) - Real.sqrt (A008459 n : ℝ)

end

end A087698.P4476970852584521056

namespace A087698

/-- `2*A072405(n)-sqrt(A008459(n))` -/
def P4476970852584521056.Spec : Prop :=
  ∀ n, P4476970852584521056.a n = (A087698 n : ℝ)

end A087698

/-! ## A087698.P12964852905674701693

`2*A072405(n)-Δ[A102363(n)]`
-/

namespace A087698.P12964852905674701693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A072405 n - (f1 (n + 1) - f1 n)

end

end A087698.P12964852905674701693

namespace A087698

/-- `2*A072405(n)-Δ[A102363(n)]` -/
def P12964852905674701693.Spec : Prop :=
  ∀ n, P12964852905674701693.a n = A087698 n

end A087698

/-!
# A087699: Greater twin prime p such that 2^p-1 is composite.

The programs for A087699, the canonical program `A087699.P13314073770453062209` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A087699 has offset 0).

The definition of A087699 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 421 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A087699.P13314073770453062209

`p?[A054723(n+1)-2]+2`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A087699

/-- `p?[A054723(n+1)-2]+2` -/
def P13314073770453062209.Spec : Prop :=
  ∀ n, P13314073770453062209.a n = A087699 n

theorem P13314073770453062209.correct : P13314073770453062209.Spec := by
  intro n
  simp only [A087699]

end A087699

/-! ## A087699.P1209034301870056658

`filter[A054723(1+n), A353464(#)]`
-/

namespace A087699.P1209034301870056658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353464 (f1 j).toNat = 1) n)

end

end A087699.P1209034301870056658

namespace A087699

/-- `filter[A054723(1+n), A353464(#)]` -/
def P1209034301870056658.Spec : Prop :=
  ∀ n, P1209034301870056658.a n = A087699 n

end A087699

/-! ## A087699.P4084952753535703339

`∩[A054723(n+1), A238327(n)]`
-/

namespace A087699.P4084952753535703339
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238327 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P4084952753535703339

namespace A087699

/-- `∩[A054723(n+1), A238327(n)]` -/
def P4084952753535703339.Spec : Prop :=
  ∀ n, (P4084952753535703339.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P3159851550847067160

`A007429(p?[A054723(n+1)-2])`
-/

namespace A087699.P3159851550847067160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007429 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A087699.P3159851550847067160

namespace A087699

/-- `A007429(p?[A054723(n+1)-2])` -/
def P3159851550847067160.Spec : Prop :=
  ∀ n, P3159851550847067160.a n = A087699 n

end A087699

/-! ## A087699.P10374742507104675465

`A151800(p?[A054723(n+1)-2])`
-/

namespace A087699.P10374742507104675465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151800 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat

end

end A087699.P10374742507104675465

namespace A087699

/-- `A151800(p?[A054723(n+1)-2])` -/
def P10374742507104675465.Spec : Prop :=
  ∀ n, P10374742507104675465.a n = A087699 n

end A087699

/-! ## A087699.P17074214624478194350

`∩[A006512(n+1), A054723(n+1)]`
-/

namespace A087699.P17074214624478194350
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006512 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P17074214624478194350

namespace A087699

/-- `∩[A006512(n+1), A054723(n+1)]` -/
def P17074214624478194350.Spec : Prop :=
  ∀ n, (P17074214624478194350.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P5850048915808920553

`∩[A048974(n+1), A054723(n+1)]`
-/

namespace A087699.P5850048915808920553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P5850048915808920553

namespace A087699

/-- `∩[A048974(n+1), A054723(n+1)]` -/
def P5850048915808920553.Spec : Prop :=
  ∀ n, (P5850048915808920553.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P17994303958570973147

`∩[A052147(n+1), A054723(n+1)]`
-/

namespace A087699.P17994303958570973147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052147 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P17994303958570973147

namespace A087699

/-- `∩[A052147(n+1), A054723(n+1)]` -/
def P17994303958570973147.Spec : Prop :=
  ∀ n, (P17994303958570973147.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P6677787050372381799

`∩[A054723(n+1), A067187(n+1)]`
-/

namespace A087699.P6677787050372381799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067187 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P6677787050372381799

namespace A087699

/-- `∩[A054723(n+1), A067187(n+1)]` -/
def P6677787050372381799.Spec : Prop :=
  ∀ n, (P6677787050372381799.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P6364351725582780956

`∩[A054723(n+1), A067531(n+1)]`
-/

namespace A087699.P6364351725582780956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067531 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P6364351725582780956

namespace A087699

/-- `∩[A054723(n+1), A067531(n+1)]` -/
def P6364351725582780956.Spec : Prop :=
  ∀ n, (P6364351725582780956.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P4145792893450201822

`∩[A054723(n+1), A067829(n+1)]`
-/

namespace A087699.P4145792893450201822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067829 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P4145792893450201822

namespace A087699

/-- `∩[A054723(n+1), A067829(n+1)]` -/
def P4145792893450201822.Spec : Prop :=
  ∀ n, (P4145792893450201822.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P706916521622873705

`∩[A054723(n+1), A072281(n+1)]`
-/

namespace A087699.P706916521622873705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072281 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P706916521622873705

namespace A087699

/-- `∩[A054723(n+1), A072281(n+1)]` -/
def P706916521622873705.Spec : Prop :=
  ∀ n, (P706916521622873705.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P8288320838765244222

`∩[A054723(n+1), A075862(n+1)]`
-/

namespace A087699.P8288320838765244222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075862 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P8288320838765244222

namespace A087699

/-- `∩[A054723(n+1), A075862(n+1)]` -/
def P8288320838765244222.Spec : Prop :=
  ∀ n, (P8288320838765244222.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P7918767067582903682

`∩[A054723(n+1), A078892(n+1)]`
-/

namespace A087699.P7918767067582903682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P7918767067582903682

namespace A087699

/-- `∩[A054723(n+1), A078892(n+1)]` -/
def P7918767067582903682.Spec : Prop :=
  ∀ n, (P7918767067582903682.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P16658283565838654837

`∩[A054723(n+1), A079445(n+1)]`
-/

namespace A087699.P16658283565838654837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079445 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P16658283565838654837

namespace A087699

/-- `∩[A054723(n+1), A079445(n+1)]` -/
def P16658283565838654837.Spec : Prop :=
  ∀ n, (P16658283565838654837.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P10820122750897565690

`∩[A054723(n+1), A088685(n+1)]`
-/

namespace A087699.P10820122750897565690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088685 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P10820122750897565690

namespace A087699

/-- `∩[A054723(n+1), A088685(n+1)]` -/
def P10820122750897565690.Spec : Prop :=
  ∀ n, (P10820122750897565690.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P11649456971144946665

`∩[A054723(n+1), A094743(n+1)]`
-/

namespace A087699.P11649456971144946665
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094743 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P11649456971144946665

namespace A087699

/-- `∩[A054723(n+1), A094743(n+1)]` -/
def P11649456971144946665.Spec : Prop :=
  ∀ n, (P11649456971144946665.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P2386238502481609564

`∩[A054723(n+1), A123123(n+1)]`
-/

namespace A087699.P2386238502481609564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P2386238502481609564

namespace A087699

/-- `∩[A054723(n+1), A123123(n+1)]` -/
def P2386238502481609564.Spec : Prop :=
  ∀ n, (P2386238502481609564.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P15176135500742569525

`∩[A054723(n+1), A139690(n+1)]`
-/

namespace A087699.P15176135500742569525
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P15176135500742569525

namespace A087699

/-- `∩[A054723(n+1), A139690(n+1)]` -/
def P15176135500742569525.Spec : Prop :=
  ∀ n, (P15176135500742569525.a n : ℤ) = A087699 n

end A087699

/-! ## A087699.P7242288181820132337

`∩[A054723(n+1), A157048(n+1)]`
-/

namespace A087699.P7242288181820132337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054723 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157048 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A087699.P7242288181820132337

namespace A087699

/-- `∩[A054723(n+1), A157048(n+1)]` -/
def P7242288181820132337.Spec : Prop :=
  ∀ n, (P7242288181820132337.a n : ℤ) = A087699 n

end A087699

