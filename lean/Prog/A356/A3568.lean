import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C004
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
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C047
import Seq.B000.C048
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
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
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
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
# A356802: A refinement of the Mahonian numbers (non-canonical ordering).

The programs for A356802, there is no canonical definition to state claims against.
-/

/-! ## A356802.P7301731616005008735

`A060351(lt[A100405(n), A000203(n+1)])`
-/

namespace A356802.P7301731616005008735
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100405 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060351 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A356802.P7301731616005008735

/-! ## A356802.P4419075775379962583

`A060351(n+1)%A087489(A059575(n+1))`
-/

namespace A356802.P4419075775379962583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A060351 (n + 1)) (A087489 (A059575 (n + 1)).toNat)

end

end A356802.P4419075775379962583

/-! ## A356802.P11594603555901110408

`A060351(C(A132263(n+1), n))`
-/

namespace A356802.P11594603555901110408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060351 (Nat.choose (A132263 (n + 1)).toNat n)

end

end A356802.P11594603555901110408

/-!
# A356803: a(n) = product of prohibited prime factors of A354790(n).

The programs for A356803, there is no canonical definition to state claims against.
-/

/-! ## A356803.P4177719010497779952

`A019565(A356804(n+1))`
-/

namespace A356803.P4177719010497779952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A356804 (n + 1)).toNat

end

end A356803.P4177719010497779952

/-! ## A356803.P14147574482846398010

`A260443(A134744(3*n+4)*A356804(n+1))`
-/

namespace A356803.P14147574482846398010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260443 (A134744 (3 * n + 4) * A356804 (n + 1)).toNat

end

end A356803.P14147574482846398010

/-! ## A356803.P3548982227156308411

`A119319(A094600(n))`
-/

namespace A356803.P3548982227156308411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119319 (A094600 n).toNat

end

end A356803.P3548982227156308411

/-!
# A356804: a(n) is a binary encoded version of A356803(n).

The programs for A356804, there is no canonical definition to state claims against.
-/

/-! ## A356804.P16427845432363904976

`∑{p}[A356803(n+1), A048675(#)]`
-/

namespace A356804.P16427845432363904976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356803 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A048675 p

end

end A356804.P16427845432363904976

/-! ## A356804.P14895373369645763977

`∑{p}[A356803(n+1), A087207(#)]`
-/

namespace A356804.P14895373369645763977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356803 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A087207 p

end

end A356804.P14895373369645763977

/-! ## A356804.P13831770452989948746

`∑{p}[A356803(n+1), A253566(#)]`
-/

namespace A356804.P13831770452989948746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356803 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A253566 p

end

end A356804.P13831770452989948746

/-! ## A356804.P6541921889849333611

`∑{p}[A356803(n+1), A292382(#)]`
-/

namespace A356804.P6541921889849333611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356803 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, A292382 p

end

end A356804.P6541921889849333611

/-! ## A356804.P10764840888867832831

`A003986(A046661(n+1)-A125899(n+1))`
-/

namespace A356804.P10764840888867832831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003986 (A046661 (n + 1) - A125899 (n + 1)).toNat

end

end A356804.P10764840888867832831

/-!
# A356806: a(n) = Sum_{k=0..n} (k*n-1)^(n-k) * binomial(n,k).

The programs for A356806, the canonical program `A356806.P6989872950399668225` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356806 has offset 0).

The definition of A356806 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A356806.anchor (n : ℕ) : (A356806 n : ℚ) = ∑ k ∈ Finset.range (n + 1), ((k * n : ℤ) - 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ)` in `Proof.A356.A356806`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356806.P6989872950399668225

`∑{#}[n, (#*n-1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356806

/-- `∑{#}[n, (#*n-1)^(n-#)*C(n, #)]` -/
def P6989872950399668225.Spec : Prop :=
  ∀ n, P6989872950399668225.a n = (A356806 n : ℚ)

end A356806

/-! ## A356806.P7931834377711079531

`A362839(∑[4*n])`
-/

namespace A356806.P7931834377711079531
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362839 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A356806.P7931834377711079531

namespace A356806

/-- `A362839(∑[4*n])` -/
def P7931834377711079531.Spec : Prop :=
  ∀ n, P7931834377711079531.a n = A356806 n

end A356806

/-!
# A356807: Tetranacci sequence beginning with 3, 7, 12, 24.

The programs for A356807, the canonical program `A356807.P3178694988400913714` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356807 has offset 1).

The definition of A356807 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356807.P11899058489766223972

`ogf((3+4x+2x^2+2x^3)/(1-x-x^2-x^3-x^4))`
-/

namespace A356807.P11899058489766223972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 4, 2, 2] [1, -1, -1, -1, -1] n

end

end A356807.P11899058489766223972

namespace A356807

/-- `ogf((3+4x+2x^2+2x^3)/(1-x-x^2-x^3-x^4))` -/
def P11899058489766223972.Spec : Prop :=
  ∀ n, P11899058489766223972.a n = A356807 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11899058489766223972.correct : P11899058489766223972.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356807, Nat.add_sub_cancel, A356807.P11899058489766223972.a, A356807.P3178694988400913714.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A356807

/-! ## A356807.P3178694988400913714

`a(n-1)+a(n-2)+a(n-3)+a(n-4)` with `a(0)=3, a(1)=7, a(2)=12, a(3)=24`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356807

/-- `a(n-1)+a(n-2)+a(n-3)+a(n-4)` -/
def P3178694988400913714.Spec : Prop :=
  ∀ n, (P3178694988400913714.a n : ℤ) = A356807 (n + 1)

theorem P3178694988400913714.correct : P3178694988400913714.Spec := by
  intro n
  simp only [A356807, Nat.add_sub_cancel]

end A356807

/-! ## A356807.P13186037770674769771

`A001631(n+1)+A001630(n+4)`
-/

namespace A356807.P13186037770674769771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001631 (n + 1) + A001630 (n + 4)

end

end A356807.P13186037770674769771

namespace A356807

/-- `A001631(n+1)+A001630(n+4)` -/
def P13186037770674769771.Spec : Prop :=
  ∀ n, P13186037770674769771.a n = A356807 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13186037770674769771.correct : P13186037770674769771.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356807] [A356807.P13186037770674769771.a, A356807.P3178694988400913714.a] [A001630, A001630.P861898949444330519.a, A001631, A001631.P8118101284238173115.a]

end A356807

/-! ## A356807.P5083944484010884507

`A001630(n+4)+A000288(n)-A251656(n)`
-/

namespace A356807.P5083944484010884507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001630 (n + 4) + (A000288 n - A251656 n)

end

end A356807.P5083944484010884507

namespace A356807

/-- `A001630(n+4)+A000288(n)-A251656(n)` -/
def P5083944484010884507.Spec : Prop :=
  ∀ n, P5083944484010884507.a n = A356807 (n + 1)

end A356807

/-! ## A356807.P8803063243882395966

`A008574(A001630(n+2))-A251703(n)`
-/

namespace A356807.P8803063243882395966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A001630 (n + 2)).toNat - A251703 n

end

end A356807.P8803063243882395966

namespace A356807

/-- `A008574(A001630(n+2))-A251703(n)` -/
def P8803063243882395966.Spec : Prop :=
  ∀ n, P8803063243882395966.a n = A356807 (n + 1)

end A356807

/-!
# A356809: Fibonacci numbers which are not the sum of two squares.

The programs for A356809, there is no canonical definition to state claims against.
-/

/-! ## A356809.P11470008493674393800

`A001906(lt[A096688(n+1), A098380(3*(n+1))])`
-/

namespace A356809.P11470008493674393800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096688 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098380 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A356809.P11470008493674393800

/-! ## A356809.P839541386371173072

`A000045(lt[A026741(n), A242862(n+3)%(n+1)])`
-/

namespace A356809.P839541386371173072
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A242862 (n + 3)) (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A356809.P839541386371173072

/-! ## A356809.P6157249532630955350

`A036415(A115165(n+1))`
-/

namespace A356809.P6157249532630955350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036415 (A115165 (n + 1)).toNat

end

end A356809.P6157249532630955350

/-! ## A356809.P16218690899374396262

`A088305(∑[A325521(n!)])`
-/

namespace A356809.P16218690899374396262
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325521 (Nat.factorial n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088305 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A356809.P16218690899374396262

/-!
# A356811: a(n) = Sum_{k=0..n} (k*n+1)^(n-k) * binomial(n,k).

The programs for A356811, the canonical program `A356811.P17598295726246357337` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356811 has offset 0).

The definition of A356811 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A356811.anchor (n : ℕ) : (A356811 n : ℚ) = ∑ k ∈ Finset.range (n + 1), (k * n + 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ)` in `Proof.A356.A356811`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356811.P17598295726246357337

`∑{#}[n, (#*n+1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356811

/-- `∑{#}[n, (#*n+1)^(n-#)*C(n, #)]` -/
def P17598295726246357337.Spec : Prop :=
  ∀ n, P17598295726246357337.a n = (A356811 n : ℚ)

end A356811

/-!
# A356812: Expansion of e.g.f. exp(x * (1 - exp(2*x))).

The programs for A356812, the canonical program `A356812.P7191292215789599681` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356812 has offset 0).

The definition of A356812 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356812.P7191292215789599681

`∑{#}[n, (-1)^#*(2*#+1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356812

/-- `∑{#}[n, (-1)^#*(2*#+1)^(n-#)*C(n, #)]` -/
def P7191292215789599681.Spec : Prop :=
  ∀ n, P7191292215789599681.a n = (A356812 n : ℚ)

end A356812

/-! ## A356812.P12677251192852488444

`A305571(A007662(n))-A001787(n)`
-/

namespace A356812.P12677251192852488444
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305571 (A007662 n).toNat - A001787 n

end

end A356812.P12677251192852488444

namespace A356812

/-- `A305571(A007662(n))-A001787(n)` -/
def P12677251192852488444.Spec : Prop :=
  ∀ n, P12677251192852488444.a n = A356812 n

end A356812

/-!
# A356813: Expansion of e.g.f. exp(x * (1 - exp(3*x))).

The programs for A356813, the canonical program `A356813.P10452228403433372858` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356813 has offset 0).

The definition of A356813 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356813.P10452228403433372858

`∑{#}[n, (-1)^#*(3*#+1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356813

/-- `∑{#}[n, (-1)^#*(3*#+1)^(n-#)*C(n, #)]` -/
def P10452228403433372858.Spec : Prop :=
  ∀ n, P10452228403433372858.a n = (A356813 n : ℚ)

end A356813

/-!
# A356814: a(n) = Sum_{k=0..n} (-1)^k * (k*n+1)^(n-k) * binomial(n,k).

The programs for A356814, the canonical program `A356814.P3848326404298917559` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356814 has offset 0).

The definition of A356814 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A356814.anchor (n : ℕ) : (A356814 n : ℚ) = ∑ k ∈ Finset.range (n + 1), ((-1) ^ k : ℚ) * (k * n + 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ)` in `Proof.A356.A356814`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356814.P3848326404298917559

`∑{#}[n, (-1)^#*(#*n+1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356814

/-- `∑{#}[n, (-1)^#*(#*n+1)^(n-#)*C(n, #)]` -/
def P3848326404298917559.Spec : Prop :=
  ∀ n, P3848326404298917559.a n = (A356814 n : ℚ)

end A356814

/-!
# A356815: Expansion of e.g.f. exp(-x * (exp(2*x) + 1)).

The programs for A356815, the canonical program `A356815.P18407829802048635933` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356815 has offset 0).

The definition of A356815 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356815.P18407829802048635933

`∑{#}[n, (-1)^#*(2*#-1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356815

/-- `∑{#}[n, (-1)^#*(2*#-1)^(n-#)*C(n, #)]` -/
def P18407829802048635933.Spec : Prop :=
  ∀ n, P18407829802048635933.a n = (A356815 n : ℚ)

end A356815

/-!
# A356816: Expansion of e.g.f. exp(-x * (exp(3*x) + 1)).

The programs for A356816, the canonical program `A356816.P9507784747638921531` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356816 has offset 0).

The definition of A356816 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356816.P9507784747638921531

`∑{#}[n, (-1)^#*(3*#-1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356816

/-- `∑{#}[n, (-1)^#*(3*#-1)^(n-#)*C(n, #)]` -/
def P9507784747638921531.Spec : Prop :=
  ∀ n, P9507784747638921531.a n = (A356816 n : ℚ)

end A356816

/-!
# A356817: a(n) = Sum_{k=0..n} (-1)^k * (k*n-1)^(n-k) * binomial(n,k).

The programs for A356817, the canonical program `A356817.P7887561986601385796` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356817 has offset 0).

The definition of A356817 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A356817.anchor (n : ℕ) : (A356817 n : ℚ) = ∑ k ∈ Finset.range (n + 1), ((-1) ^ k : ℚ) * ((k * n : ℤ) - 1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ)` in `Proof.A356.A356817`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356817.P7887561986601385796

`∑{#}[n, (-1)^#*(#*n-1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356817

/-- `∑{#}[n, (-1)^#*(#*n-1)^(n-#)*C(n, #)]` -/
def P7887561986601385796.Spec : Prop :=
  ∀ n, P7887561986601385796.a n = (A356817 n : ℚ)

end A356817

/-!
# A356818: Expansion of e.g.f. exp(-x * (exp(x) + 1)).

The programs for A356818, the canonical program `A356818.P1439269061336379461` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356818 has offset 0).

The definition of A356818 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356818.P1439269061336379461

`∑{#}[n, (-1)^#*(#-1)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356818

/-- `∑{#}[n, (-1)^#*(#-1)^(n-#)*C(n, #)]` -/
def P1439269061336379461.Spec : Prop :=
  ∀ n, P1439269061336379461.a n = (A356818 n : ℚ)

end A356818

/-! ## A356818.P8492843118680791420

`∑{#}[n, (-1)^(n-#)*C(n, #)*A292952(#)]`
-/

namespace A356818.P8492843118680791420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k : ℚ) * (A292952 k : ℚ)

end

end A356818.P8492843118680791420

namespace A356818

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A292952(#)]` -/
def P8492843118680791420.Spec : Prop :=
  ∀ n, P8492843118680791420.a n = (A356818 n : ℚ)

end A356818

/-!
# A356819: Expansion of e.g.f. exp(-x * exp(2*x)).

The programs for A356819, the canonical program `A356819.P12793941174380573738` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356819 has offset 0).

The definition of A356819 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356819.P12793941174380573738

`∑{#}[n, (-1)^#*(2*#)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356819

/-- `∑{#}[n, (-1)^#*(2*#)^(n-#)*C(n, #)]` -/
def P12793941174380573738.Spec : Prop :=
  ∀ n, P12793941174380573738.a n = (A356819 n : ℚ)

end A356819

/-!
# A356820: Expansion of e.g.f. exp(-x * exp(3*x)).

The programs for A356820, the canonical program `A356820.P8341713881116665759` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356820 has offset 0).

The definition of A356820 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356820.P8341713881116665759

`∑{#}[n, (-1)^#*(3*#)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356820

/-- `∑{#}[n, (-1)^#*(3*#)^(n-#)*C(n, #)]` -/
def P8341713881116665759.Spec : Prop :=
  ∀ n, P8341713881116665759.a n = (A356820 n : ℚ)

end A356820

/-!
# A356822: Irregular triangle read by rows where row n starts with n and each further term is the sum of the distinct palindromes in the concatenation of the decimal digits of preceding terms.

The programs for A356822, there is no canonical definition to state claims against.
-/

/-! ## A356822.P820009182635257419

`A136069(n+2)%A000043(A335456(n))`
-/

namespace A356822.P820009182635257419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A136069 (n + 2)) (A000043 (A335456 n).toNat)

end

end A356822.P820009182635257419

/-!
# A356823: Tribternary numbers.

The programs for A356823, there is no canonical definition to state claims against.
-/

/-! ## A356823.P2977074236163915433

`A005836(eq[0, and(n, 2*and(n, 2*n))]+1)`
-/

namespace A356823.P2977074236163915433
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * Nat.land n (2 * n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005836 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A356823.P2977074236163915433

/-! ## A356823.P10807298439317052128

`lt[A000245(A005812(n)), A290091(n)]`
-/

namespace A356823.P10807298439317052128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (A005812 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290091 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356823.P10807298439317052128

/-! ## A356823.P13910296452898930055

`eq[A049310(A303837(n+4)), A289814(n)]`
-/

namespace A356823.P13910296452898930055
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 (A303837 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289814 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356823.P13910296452898930055

/-! ## A356823.P13013095310003919235

`A028898(A278038(n))`
-/

namespace A356823.P13013095310003919235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028898 (A278038 n).toNat

end

end A356823.P13013095310003919235

/-! ## A356823.P4175151833096114618

`eq[A049801(n+3), A255288(n)]`
-/

namespace A356823.P4175151833096114618
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049801 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255288 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356823.P4175151833096114618

/-!
# A356824: Palindromes that can be written as the sum of two palindromic primes.

The programs for A356824, there is no canonical definition to state claims against.
-/

/-! ## A356824.P6798592282355885530

`filter[A287961(n+1), A136522(#)]`
-/

namespace A356824.P6798592282355885530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A356824.P6798592282355885530

/-! ## A356824.P10985594644483309881

`∩[A287961(n+1), record[A262087(n)]]`
-/

namespace A356824.P10985594644483309881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262087 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356824.P10985594644483309881

/-! ## A356824.P4985717094786820137

`∩[A002113(n+1), A287961(n+1)]`
-/

namespace A356824.P4985717094786820137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002113 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356824.P4985717094786820137

/-! ## A356824.P9963198606532709141

`∩[A083158(n+1), A287961(n+1)]`
-/

namespace A356824.P9963198606532709141
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083158 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356824.P9963198606532709141

/-! ## A356824.P13753532742929176369

`∩[A084991(n+1), A287961(n+1)]`
-/

namespace A356824.P13753532742929176369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084991 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287961 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356824.P13753532742929176369

/-!
# A356827: Expansion of e.g.f. exp(x * exp(3*x)).

The programs for A356827, the canonical program `A356827.P7984737331246799801` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356827 has offset 0).

The definition of A356827 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356827.P7984737331246799801

`∑{#}[n, (3*#)^(n-#)*C(n, #)]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356827

/-- `∑{#}[n, (3*#)^(n-#)*C(n, #)]` -/
def P7984737331246799801.Spec : Prop :=
  ∀ n, P7984737331246799801.a n = (A356827 n : ℚ)

end A356827

/-! ## A356827.P15402690711718966908

`A384513(A302545(2*n)+A066178(n))`
-/

namespace A356827.P15402690711718966908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384513 (A302545 (2 * n) + A066178 n).toNat

end

end A356827.P15402690711718966908

namespace A356827

/-- `A384513(A302545(2*n)+A066178(n))` -/
def P15402690711718966908.Spec : Prop :=
  ∀ n, P15402690711718966908.a n = A356827 n

end A356827

/-!
# A356828: Number of vertex cuts in the n-ladder graph P_2 x P_n.

The programs for A356828, the canonical program `A356828.P8709742292613504345` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356828 has offset 1).

The definition of A356828 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356828.P1858457551470168188

`ogf((2x+7x^2+3x^3)/(1-8x+20x^2-16x^3-x^4+4x^5))`
-/

namespace A356828.P1858457551470168188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, 7, 3] [1, -8, 20, -16, -1, 4] n

end

end A356828.P1858457551470168188

namespace A356828

/-- `ogf((2x+7x^2+3x^3)/(1-8x+20x^2-16x^3-x^4+4x^5))` -/
def P1858457551470168188.Spec : Prop :=
  ∀ n, P1858457551470168188.a n = A356828 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1858457551470168188.correct : P1858457551470168188.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356828, Nat.add_sub_cancel, A356828.P1858457551470168188.a, A356828.P8709742292613504345.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A356828

/-! ## A356828.P13967002552239127515

`2^(2*(n+1))-A059020(n+1)-1`
-/

namespace A356828.P13967002552239127515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (2 * (n + 1)) : ℤ) - A059020 (n + 1) - 1

end

end A356828.P13967002552239127515

namespace A356828

/-- `2^(2*(n+1))-A059020(n+1)-1` -/
def P13967002552239127515.Spec : Prop :=
  ∀ n, P13967002552239127515.a n = A356828 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13967002552239127515.correct : P13967002552239127515.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356828] [A356828.P13967002552239127515.a, A356828.P8709742292613504345.a] [A059020, A059020.P3737895964616894655.a]

end A356828

/-! ## A356828.P8709742292613504345

`8*a(n-1)-20*a(n-2)+16*a(n-3)+a(n-4)-4*a(n-5)` with `a(0)=0, a(1)=2, a(2)=23, a(3)=147, a(4)=748`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356828

/-- `8*a(n-1)-20*a(n-2)+16*a(n-3)+a(n-4)-4*a(n-5)` -/
def P8709742292613504345.Spec : Prop :=
  ∀ n, P8709742292613504345.a n = A356828 (n + 1)

theorem P8709742292613504345.correct : P8709742292613504345.Spec := by
  intro n
  simp only [A356828, Nat.add_sub_cancel]

end A356828

/-! ## A356828.P15506287811569984662

`abs(1-4^(n+1))-A059020(n+1)`
-/

namespace A356828.P15506287811569984662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (4 ^ (n + 1) : ℤ)| - A059020 (n + 1)

end

end A356828.P15506287811569984662

namespace A356828

/-- `abs(1-4^(n+1))-A059020(n+1)` -/
def P15506287811569984662.Spec : Prop :=
  ∀ n, P15506287811569984662.a n = A356828 (n + 1)

end A356828

/-!
# A356829: Number of vertex cuts in the n-Möbius ladder.

The programs for A356829, the canonical program `A356829.P17230402961984168518` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356829 has offset 1).

The definition of A356829 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A286185, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356829.P17230402961984168518

`2^(2*(n+1))-A286185(n+1)-1`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A356829

/-- `2^(2*(n+1))-A286185(n+1)-1` -/
def P17230402961984168518.Spec : Prop :=
  ∀ n, P17230402961984168518.a n = A356829 (n + 1)

theorem P17230402961984168518.correct : P17230402961984168518.Spec := by
  intro n
  simp only [A356829, Nat.add_sub_cancel]

end A356829

/-! ## A356829.P642722645348787770

`ogf((8x^2+2x^3-28x^4+10x^5-4x^6)/(1-10x+35x^2-48x^3+11x^4+22x^5-7x^6-4x^7))`
-/

namespace A356829.P642722645348787770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 8, 2, -28, 10, -4] [1, -10, 35, -48, 11, 22, -7, -4] n

end

end A356829.P642722645348787770

namespace A356829

/-- `ogf((8x^2+2x^3-28x^4+10x^5-4x^6)/(1-10x+35x^2-48x^3+11x^4+22x^5-7x^6-4x^7))` -/
def P642722645348787770.Spec : Prop :=
  ∀ n, P642722645348787770.a n = A356829 (n + 1)

end A356829

/-! ## A356829.P12253884412523928166

`A356830(n+1)-2*n`
-/

namespace A356829.P12253884412523928166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356830 (n + 1) - (2 * n : ℤ)

end

end A356829.P12253884412523928166

namespace A356829

/-- `A356830(n+1)-2*n` -/
def P12253884412523928166.Spec : Prop :=
  ∀ n, P12253884412523928166.a n = A356829 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12253884412523928166.correct : P12253884412523928166.Spec := by
  intro n
  simp only [A356829, Nat.add_sub_cancel, A356829.P12253884412523928166.a, A356829.P17230402961984168518.a, A286185, A286185.P1744816653617601400.a, A356830, A356830.P9176712600671338645.a, A286182, A286182.P18040158897190895158.a, A000129, A000129.P3563729298025900801.a, A002203, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A356829

/-! ## A356829.P7932375172674825383

`A356830(n+1)+1-A005408(n)`
-/

namespace A356829.P7932375172674825383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356830 (n + 1) + 1 - A005408 n

end

end A356829.P7932375172674825383

namespace A356829

/-- `A356830(n+1)+1-A005408(n)` -/
def P7932375172674825383.Spec : Prop :=
  ∀ n, P7932375172674825383.a n = A356829 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P7932375172674825383.correct : P7932375172674825383.Spec := by
  intro n
  simp only [A356829, Nat.add_sub_cancel, A356829.P7932375172674825383.a, A356829.P17230402961984168518.a, A005408, A005408.P17437947328870227736.a, A286185, A286185.P1744816653617601400.a, A356830, A356830.P9176712600671338645.a, A286182, A286182.P18040158897190895158.a, A000129, A000129.P3563729298025900801.a, A002203, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A356829

/-! ## A356829.P6614010752994809995

`A356830(n+1)+1-A247328(n+1)`
-/

namespace A356829.P6614010752994809995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356830 (n + 1) + 1 - A247328 (n + 1)

end

end A356829.P6614010752994809995

namespace A356829

/-- `A356830(n+1)+1-A247328(n+1)` -/
def P6614010752994809995.Spec : Prop :=
  ∀ n, P6614010752994809995.a n = A356829 (n + 1)

end A356829

/-! ## A356829.P12406165688423421467

`A286206(2*n+1)-A286185(n+1)`
-/

namespace A356829.P12406165688423421467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286206 (2 * n + 1) - A286185 (n + 1)

end

end A356829.P12406165688423421467

namespace A356829

/-- `A286206(2*n+1)-A286185(n+1)` -/
def P12406165688423421467.Spec : Prop :=
  ∀ n, P12406165688423421467.a n = A356829 (n + 1)

end A356829

/-! ## A356829.P16470532946491015930

`A286183(n+1)+A356644(n+1)-A286185(n+1)`
-/

namespace A356829.P16470532946491015930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286183 (n + 1) + (A356644 (n + 1) - A286185 (n + 1))

end

end A356829.P16470532946491015930

namespace A356829

/-- `A286183(n+1)+A356644(n+1)-A286185(n+1)` -/
def P16470532946491015930.Spec : Prop :=
  ∀ n, P16470532946491015930.a n = A356829 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P16470532946491015930.correct : P16470532946491015930.Spec := by
  intro n
  simp only [A356829, Nat.add_sub_cancel, A356829.P16470532946491015930.a, A356829.P17230402961984168518.a, A286183, A286183.P14973827005455647571.a, A286185, A286185.P1744816653617601400.a, A356644, A356644.P10888177438195276063.a, A007574, A007574.P1354935611169580180.a, A286182, A286182.P18040158897190895158.a, A000129, A000129.P3563729298025900801.a, A002203, A002203.P17775519618444720850.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A356829

/-!
# A356830: Number of vertex cuts in the n-prism graph.

The programs for A356830, the canonical program `A356830.P9176712600671338645` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356830 has offset 1).

The definition of A356830 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A286182, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356830.P9176712600671338645

`2^(2*(n+1))-A286182(n+1)-1`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A356830

/-- `2^(2*(n+1))-A286182(n+1)-1` -/
def P9176712600671338645.Spec : Prop :=
  ∀ n, P9176712600671338645.a n = A356830 (n + 1)

theorem P9176712600671338645.correct : P9176712600671338645.Spec := by
  intro n
  simp only [A356830, Nat.add_sub_cancel]

end A356830

/-! ## A356830.P2654194010238394891

`ogf((2x-8x^2+38x^3-36x^4-20x^5-12x^6)/(1-10x+35x^2-48x^3+11x^4+22x^5-7x^6-4x^7))`
-/

namespace A356830.P2654194010238394891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2, -8, 38, -36, -20, -12] [1, -10, 35, -48, 11, 22, -7, -4] n

end

end A356830.P2654194010238394891

namespace A356830

/-- `ogf((2x-8x^2+38x^3-36x^4-20x^5-12x^6)/(1-10x+35x^2-48x^3+11x^4+22x^5-7x^6-4x^7))` -/
def P2654194010238394891.Spec : Prop :=
  ∀ n, P2654194010238394891.a n = A356830 (n + 1)

end A356830

/-! ## A356830.P1036099048492446519

`A356829(1+n)+2*n`
-/

namespace A356830.P1036099048492446519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356829 (1 + n) + (2 * n : ℤ)

end

end A356830.P1036099048492446519

namespace A356830

/-- `A356829(1+n)+2*n` -/
def P1036099048492446519.Spec : Prop :=
  ∀ n, P1036099048492446519.a n = A356830 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1036099048492446519.correct : P1036099048492446519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356830] [A356830.P1036099048492446519.a, A356830.P9176712600671338645.a] [A286182, A286182.P18040158897190895158.a, A356829, A356829.P17230402961984168518.a, A000129, A000129.P3563729298025900801.a, A002203, A002203.P17775519618444720850.a, A286185, A286185.P1744816653617601400.a]

end A356830

/-! ## A356830.P8522011387439231297

`A286206(2*n+1)-A286182(n+1)`
-/

namespace A356830.P8522011387439231297
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286206 (2 * n + 1) - A286182 (n + 1)

end

end A356830.P8522011387439231297

namespace A356830

/-- `A286206(2*n+1)-A286182(n+1)` -/
def P8522011387439231297.Spec : Prop :=
  ∀ n, P8522011387439231297.a n = A356830 (n + 1)

end A356830

/-! ## A356830.P676079490171789974

`A286207(2*n+1)-A286182(n+1)`
-/

namespace A356830.P676079490171789974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286207 (2 * n + 1) - A286182 (n + 1)

end

end A356830.P676079490171789974

namespace A356830

/-- `A286207(2*n+1)-A286182(n+1)` -/
def P676079490171789974.Spec : Prop :=
  ∀ n, P676079490171789974.a n = A356830 (n + 1)

end A356830

/-! ## A356830.P11514794994221303010

`A126646(A005408(n))-A286182(n+1)`
-/

namespace A356830.P11514794994221303010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 (A005408 n).toNat - A286182 (n + 1)

end

end A356830.P11514794994221303010

namespace A356830

/-- `A126646(A005408(n))-A286182(n+1)` -/
def P11514794994221303010.Spec : Prop :=
  ∀ n, P11514794994221303010.a n = A356830 (n + 1)

end A356830

/-! ## A356830.P704767092252876647

`A145071(A005408(n))-A286185(n+1)`
-/

namespace A356830.P704767092252876647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145071 (A005408 n).toNat - A286185 (n + 1)

end

end A356830.P704767092252876647

namespace A356830

/-- `A145071(A005408(n))-A286185(n+1)` -/
def P704767092252876647.Spec : Prop :=
  ∀ n, P704767092252876647.a n = A356830 (n + 1)

end A356830

/-!
# A356831: Size of the automorphism group for the underlying graph of the divisibility graph of size n.

The programs for A356831, there is no canonical definition to state claims against.
-/

/-! ## A356831.P2901461842404266916

`A001227(A374632(n)+A192649(n+3))`
-/

namespace A356831.P2901461842404266916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A374632 n + A192649 (n + 3)).toNat

end

end A356831.P2901461842404266916

/-! ## A356831.P4690870912562576149

`A001227(A163832(n)+A003057(n+2))`
-/

namespace A356831.P4690870912562576149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (A163832 n + A003057 (n + 2)).toNat

end

end A356831.P4690870912562576149

/-! ## A356831.P8239495934791796202

`A038548(A029747(n+1)*A329605(n+1)+2)`
-/

namespace A356831.P8239495934791796202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038548 (A029747 (n + 1) * A329605 (n + 1) + 2).toNat

end

end A356831.P8239495934791796202

/-! ## A356831.P2928898741994478309

`A286324(eq[A194812(2*n+1), A319072(n+1)])`
-/

namespace A356831.P2928898741994478309
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194812 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319072 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286324 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A356831.P2928898741994478309

/-!
# A356832: Number of permutations p of [n] such that at most one element of {p(1),...,p(i-1)} is between p(i) and p(i+1) for all i < n and n = 0 or p(n) < 3.

The programs for A356832, the canonical program `A356832.P2306579909094365560` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356832 has offset 0).

The definition of A356832 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A356692, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356832.P3443810684518467324

`1+A291683(n)`
-/

namespace A356832.P3443810684518467324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + A291683 n

end

end A356832.P3443810684518467324

namespace A356832

/-- `1+A291683(n)` -/
def P3443810684518467324.Spec : Prop :=
  ∀ n, P3443810684518467324.a n = A356832 n

/-- Found by the tactic `unfold_references`. -/
theorem P3443810684518467324.correct : P3443810684518467324.Spec := by
  intro n
  simp only [A356832, Nat.add_sub_cancel, A356832.P3443810684518467324.a, A356832.P2306579909094365560.a, A291683, A291683.P1048456644799221161.a, A356692, A356692.P13157815753767290513.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A356832

/-! ## A356832.P2306579909094365560

`A356692(C(n+1, 2)+n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A356832

/-- `A356692(C(n+1, 2)+n)` -/
def P2306579909094365560.Spec : Prop :=
  ∀ n, P2306579909094365560.a n = A356832 n

theorem P2306579909094365560.correct : P2306579909094365560.Spec := by
  intro n
  simp only [A356832]

end A356832

/-! ## A356832.P4745516455248728838

`A356692(∑[n])`
-/

namespace A356832.P4745516455248728838
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356692 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A356832.P4745516455248728838

namespace A356832

/-- `A356692(∑[n])` -/
def P4745516455248728838.Spec : Prop :=
  ∀ n, P4745516455248728838.a n = A356832 n

end A356832

/-! ## A356832.P12524140238719608791

`A291680(A133263(n))+1`
-/

namespace A356832.P12524140238719608791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291680 (A133263 n).toNat + 1

end

end A356832.P12524140238719608791

namespace A356832

/-- `A291680(A133263(n))+1` -/
def P12524140238719608791.Spec : Prop :=
  ∀ n, P12524140238719608791.a n = A356832 n

end A356832

/-! ## A356832.P14076053877952098625

`A291680(A238531(n+1))+1`
-/

namespace A356832.P14076053877952098625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291680 (A238531 (n + 1)).toNat + 1

end

end A356832.P14076053877952098625

namespace A356832

/-- `A291680(A238531(n+1))+1` -/
def P14076053877952098625.Spec : Prop :=
  ∀ n, P14076053877952098625.a n = A356832 n

end A356832

/-!
# A356833: Primes p such that the minimum number of divisors among the numbers between p and NextPrime(p) is a square.

The programs for A356833, there is no canonical definition to state claims against.
-/

/-! ## A356833.P7431062050702430956

`A104199(A313938(n+1))`
-/

namespace A356833.P7431062050702430956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104199 (A313938 (n + 1)).toNat

end

end A356833.P7431062050702430956

/-! ## A356833.P2854689220200899742

`filter[A136003(n+2), A246146(#)]`
-/

namespace A356833.P2854689220200899742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136003 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A246146 (f1 j).toNat = 1) n)

end

end A356833.P2854689220200899742

/-! ## A356833.P5537914223013644890

`eq[A114010(n+1), A347859(n)]`
-/

namespace A356833.P5537914223013644890
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114010 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347859 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356833.P5537914223013644890

/-!
# A356834: a(n) = n! * Sum_{k=0..floor(n/2)} (n - 2*k)^n/(n - 2*k)!.

The programs for A356834, the canonical program `A356834.P15708584015679453671` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356834 has offset 0).

The definition of A356834 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356834.P15708584015679453671

`n!*∑{#}[floor(n/2), (n-2*#)^n/(n-2*#)!]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356834

/-- `n!*∑{#}[floor(n/2), (n-2*#)^n/(n-2*#)!]` -/
def P15708584015679453671.Spec : Prop :=
  ∀ n, P15708584015679453671.a n = (A356834 n : ℚ)

end A356834

/-!
# A356835: Coordination sequence of the {4,3,5} hyperbolic honeycomb.

The programs for A356835, there is no canonical definition to state claims against.
-/

/-! ## A356835.P793388463133104360

`A267890(n)-A373948(A002468(n+1))`
-/

namespace A356835.P793388463133104360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267890 n - A373948 (A002468 (n + 1)).toNat

end

end A356835.P793388463133104360

/-! ## A356835.P1493406665925752723

`or(A344039(n), A375280(A375271(n+1)))`
-/

namespace A356835.P1493406665925752723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A344039 n) (A375280 (A375271 (n + 1)).toNat)

end

end A356835.P1493406665925752723

/-!
# A356836: Coordination sequence of the {5,3,4} hyperbolic honeycomb.

The programs for A356836, there is no canonical definition to state claims against.
-/

/-! ## A356836.P14787473118572928494

`A047201(∑[∑[A242631(n)]])`
-/

namespace A356836.P14787473118572928494
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242631 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047201 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A356836.P14787473118572928494

/-!
# A356837: Coordination sequence of the {3,5,3} hyperbolic honeycomb.

The programs for A356837, there is no canonical definition to state claims against.
-/

/-! ## A356837.P2506999829001233240

`ogf((1+7x+11x^2+23x^3+23x^4+11x^5+7x^6+x^7)/(1-13x+11x^2-29x^3+29x^4-11x^5+13x^6-x^7))`
-/

namespace A356837.P2506999829001233240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 7, 11, 23, 23, 11, 7, 1] [1, -13, 11, -29, 29, -11, 13, -1] n

end

end A356837.P2506999829001233240

/-!
# A356838: The smallest of the most common prime factors of n.

The programs for A356838, the canonical program `A356838.P1755932698928318834` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356838 has offset 2).

The definition of A356838 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9998 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356838.P1755932698928318834

`A020639(A261969(2+n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356838

/-- `A020639(A261969(2+n))` -/
def P1755932698928318834.Spec : Prop :=
  ∀ n, P1755932698928318834.a n = A356838 (n + 2)

theorem P1755932698928318834.correct : P1755932698928318834.Spec := by
  intro n
  simp only [A356838, Nat.add_sub_cancel]

end A356838

/-! ## A356838.P17658804303652216679

`A126773(A261969(n+2))`
-/

namespace A356838.P17658804303652216679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126773 (A261969 (n + 2)).toNat

end

end A356838.P17658804303652216679

namespace A356838

/-- `A126773(A261969(n+2))` -/
def P17658804303652216679.Spec : Prop :=
  ∀ n, P17658804303652216679.a n = A356838 (n + 2)

end A356838

/-! ## A356838.P5959742404244471781

`A067695(A295417(n+2))`
-/

namespace A356838.P5959742404244471781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067695 (A295417 (n + 2)).toNat

end

end A356838.P5959742404244471781

namespace A356838

/-- `A067695(A295417(n+2))` -/
def P5959742404244471781.Spec : Prop :=
  ∀ n, P5959742404244471781.a n = A356838 (n + 2)

end A356838

/-! ## A356838.P3207891941530278610

`A080368(A304768(n+2))`
-/

namespace A356838.P3207891941530278610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080368 (A304768 (n + 2)).toNat

end

end A356838.P3207891941530278610

namespace A356838

/-- `A080368(A304768(n+2))` -/
def P3207891941530278610.Spec : Prop :=
  ∀ n, P3207891941530278610.a n = A356838 (n + 2)

end A356838

/-! ## A356838.P5307612320093103249

`A356840(A285109(n+2))`
-/

namespace A356838.P5307612320093103249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356840 (A285109 (n + 2)).toNat

end

end A356838.P5307612320093103249

namespace A356838

/-- `A356840(A285109(n+2))` -/
def P5307612320093103249.Spec : Prop :=
  ∀ n, P5307612320093103249.a n = A356838 (n + 2)

end A356838

/-! ## A356838.P5935266998886846754

`A000040(A363486(n+2))`
-/

namespace A356838.P5935266998886846754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A363486 (n + 2)).toNat

end

end A356838.P5935266998886846754

namespace A356838

/-- `A000040(A363486(n+2))` -/
def P5935266998886846754.Spec : Prop :=
  ∀ n, P5935266998886846754.a n = A356838 (n + 2)

end A356838

/-! ## A356838.P470768228141153252

`A088387(A375400(n+2))`
-/

namespace A356838.P470768228141153252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088387 (A375400 (n + 2)).toNat

end

end A356838.P470768228141153252

namespace A356838

/-- `A088387(A375400(n+2))` -/
def P470768228141153252.Spec : Prop :=
  ∀ n, P470768228141153252.a n = A356838 (n + 2)

end A356838

/-!
# A356839: a(n) = A005132(2*n) + A005132(2*n+1).

The programs for A356839, there is no canonical definition to state claims against.
-/

/-! ## A356839.P10679517192182561107

`A005132(2*n)+A005132(2*n+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A356839.P10679517192182561107
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005132 (2 * n) + A005132 (2 * n + 1)

end

end A356839.P10679517192182561107

/-! ## A356839.P8564939676745906239

`Δ[A065056(A004273(n))]`
-/

namespace A356839.P8564939676745906239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065056 (A004273 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A356839.P8564939676745906239

/-! ## A356839.P7643442657310994153

`Δ[A065056(A004277(n)-1)]`
-/

namespace A356839.P7643442657310994153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065056 (A004277 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A356839.P7643442657310994153

/-! ## A356839.P17017666111604582392

`Δ[A065056(A028310(n)-1+n)]`
-/

namespace A356839.P17017666111604582392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065056 (A028310 n - 1 + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A356839.P17017666111604582392

/-! ## A356839.P18024905652141749928

`A210605(n+1)+A210604(n+1)`
-/

namespace A356839.P18024905652141749928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210605 (n + 1) + A210604 (n + 1)

end

end A356839.P18024905652141749928

/-! ## A356839.P14638640355391322614

`A210605(n+1)+A005132(2*n)`
-/

namespace A356839.P14638640355391322614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210605 (n + 1) + A005132 (2 * n)

end

end A356839.P14638640355391322614

/-! ## A356839.P7274113041788931460

`A210604(n+1)+A005132(2*n+1)`
-/

namespace A356839.P7274113041788931460
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210604 (n + 1) + A005132 (2 * n + 1)

end

end A356839.P7274113041788931460

/-! ## A356839.P12212170987442221957

`A065056(2*n+1)-A065056(A004273(n))`
-/

namespace A356839.P12212170987442221957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065056 (2 * n + 1) - A065056 (A004273 n).toNat

end

end A356839.P12212170987442221957

/-! ## A356839.P1614684451250250282

`A209386(2*n)+A160356(2*n+1)`
-/

namespace A356839.P1614684451250250282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209386 (2 * n) + A160356 (2 * n + 1)

end

end A356839.P1614684451250250282

/-! ## A356839.P17871605563057849602

`A160356(2*n+1)+A209387(2*n)-1`
-/

namespace A356839.P17871605563057849602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160356 (2 * n + 1) + (A209387 (2 * n) - 1)

end

end A356839.P17871605563057849602

/-! ## A356839.P10842420301065831511

`(A209386(2*n+1)+A209386(2*n))/2`
-/

namespace A356839.P10842420301065831511
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A209386 (2 * n + 1) + A209386 (2 * n) : ℚ) / 2

end

end A356839.P10842420301065831511

/-! ## A356839.P853243002719727825

`A014682(A209386(2*n+1)+A209386(2*n))`
-/

namespace A356839.P853243002719727825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A209386 (2 * n + 1) + A209386 (2 * n)).toNat

end

end A356839.P853243002719727825

/-! ## A356839.P18338799041521350053

`A004524(A209387(2*n+1))+A004524(A209387(2*n))`
-/

namespace A356839.P18338799041521350053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004524 (A209387 (2 * n + 1)).toNat + A004524 (A209387 (2 * n)).toNat

end

end A356839.P18338799041521350053

/-! ## A356839.P2693496084117989499

`A001281(A209386(2*n+1)+A209386(2*n))`
-/

namespace A356839.P2693496084117989499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A209386 (2 * n + 1) + A209386 (2 * n)).toNat

end

end A356839.P2693496084117989499

/-! ## A356839.P5358669450615550791

`A004525(A209386(2*n+1)+A209386(2*n))`
-/

namespace A356839.P5358669450615550791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A209386 (2 * n + 1) + A209386 (2 * n)).toNat

end

end A356839.P5358669450615550791

/-! ## A356839.P1450137026716348768

`A025480(A209386(2*n+1)+A209386(2*n))`
-/

namespace A356839.P1450137026716348768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025480 (A209386 (2 * n + 1) + A209386 (2 * n)).toNat

end

end A356839.P1450137026716348768

/-! ## A356839.P11771733516727105197

`A110654(A209386(2*n+1)+A209386(2*n))`
-/

namespace A356839.P11771733516727105197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A209386 (2 * n + 1) + A209386 (2 * n)).toNat

end

end A356839.P11771733516727105197

/-!
# A356840: Largest most common prime factor of n.

The programs for A356840, the canonical program `A356840.P71090366362835746` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356840 has offset 2).

The definition of A356840 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356840.P6119552927522822607

`A002034(A261969(2+n))`
-/

namespace A356840.P6119552927522822607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A261969 (2 + n)).toNat

end

end A356840.P6119552927522822607

namespace A356840

/-- `A002034(A261969(2+n))` -/
def P6119552927522822607.Spec : Prop :=
  ∀ n, P6119552927522822607.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P5572851828851209748

`A006530(A375931(2+n))`
-/

namespace A356840.P5572851828851209748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A375931 (2 + n)).toNat

end

end A356840.P5572851828851209748

namespace A356840

/-- `A006530(A375931(2+n))` -/
def P5572851828851209748.Spec : Prop :=
  ∀ n, P5572851828851209748.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P1489644834101229215

`A327498(A261969(n+2))`
-/

namespace A356840.P1489644834101229215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327498 (A261969 (n + 2)).toNat

end

end A356840.P1489644834101229215

namespace A356840

/-- `A327498(A261969(n+2))` -/
def P1489644834101229215.Spec : Prop :=
  ∀ n, P1489644834101229215.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P13840855140836836277

`p?[A088387(A261969(n+1))]`
-/

namespace A356840.P13840855140836836277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088387 (A261969 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A356840.P13840855140836836277

namespace A356840

/-- `p?[A088387(A261969(n+1))]` -/
def P13840855140836836277.Spec : Prop :=
  ∀ n, P13840855140836836277.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P9495814177790011856

`A304180(A261969(sqrt(∑[2*n+1])+1))`
-/

namespace A356840.P9495814177790011856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304180 (A261969 (SequenceMachineLib.roundAway (Real.sqrt ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℝ) + 1)).toNat).toNat

end

end A356840.P9495814177790011856

namespace A356840

/-- `A304180(A261969(sqrt(∑[2*n+1])+1))` -/
def P9495814177790011856.Spec : Prop :=
  ∀ n, P9495814177790011856.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P71090366362835746

`A085392(2*A261969(n+2))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356840

/-- `A085392(2*A261969(n+2))` -/
def P71090366362835746.Spec : Prop :=
  ∀ n, P71090366362835746.a n = A356840 (n + 2)

theorem P71090366362835746.correct : P71090366362835746.Spec := by
  intro n
  simp only [A356840, Nat.add_sub_cancel]

end A356840

/-! ## A356840.P1305285399981828086

`A088387(A261969(n+2)²)`
-/

namespace A356840.P1305285399981828086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088387 (A261969 (n + 2) ^ 2).toNat

end

end A356840.P1305285399981828086

namespace A356840

/-- `A088387(A261969(n+2)²)` -/
def P1305285399981828086.Spec : Prop :=
  ∀ n, P1305285399981828086.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P8359027232649234082

`A020639(A079881(A217434(n+2))²)`
-/

namespace A356840.P8359027232649234082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A079881 (A217434 (n + 2)).toNat ^ 2).toNat

end

end A356840.P8359027232649234082

namespace A356840

/-- `A020639(A079881(A217434(n+2))²)` -/
def P8359027232649234082.Spec : Prop :=
  ∀ n, P8359027232649234082.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P9352243250091428137

`A359612(A295417(n+2))`
-/

namespace A356840.P9352243250091428137
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359612 (A295417 (n + 2)).toNat

end

end A356840.P9352243250091428137

namespace A356840

/-- `A359612(A295417(n+2))` -/
def P9352243250091428137.Spec : Prop :=
  ∀ n, P9352243250091428137.a n = A356840 (n + 2)

end A356840

/-! ## A356840.P17057807487061415790

`A080367(A304768(n+2))`
-/

namespace A356840.P17057807487061415790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080367 (A304768 (n + 2)).toNat

end

end A356840.P17057807487061415790

namespace A356840

/-- `A080367(A304768(n+2))` -/
def P17057807487061415790.Spec : Prop :=
  ∀ n, P17057807487061415790.a n = A356840 (n + 2)

end A356840

/-!
# A356841: Numbers k such that the k-th composition in standard order covers an interval of positive integers (gapless).

The programs for A356841, there is no canonical definition to state claims against.
-/

/-! ## A356841.P13472112872454729180

`comp[A356842(1+n)]`
-/

namespace A356841.P13472112872454729180
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356842 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356841.P13472112872454729180

/-! ## A356841.P5397733772772633766

`eq[0, A073490(A333219(n+1))]`
-/

namespace A356841.P5397733772772633766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A333219 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356841.P5397733772772633766

/-! ## A356841.P16102234967235437939

`eq[0, A117371(A333219(1+n))]`
-/

namespace A356841.P16102234967235437939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117371 (A333219 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356841.P16102234967235437939

/-! ## A356841.P5483104425228294693

`∪[A333217(n+1), A356843(n+1)]`
-/

namespace A356841.P5483104425228294693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333217 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356843 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A356841.P5483104425228294693

/-! ## A356841.P5572742432407958847

`lt[char[A356842(n+1)]*A285434(n), 1]`
-/

namespace A356841.P5572742432407958847
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356842 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A285434 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f3 j : ℤ)) n

end

end A356841.P5572742432407958847

/-!
# A356842: Numbers k such that the k-th composition in standard order does not cover an interval of positive integers (not gapless).

The programs for A356842, there is no canonical definition to state claims against.
-/

/-! ## A356842.P12937001690486511510

`lt[0, A073490(A333219(1+n))]`
-/

namespace A356842.P12937001690486511510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A333219 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356842.P12937001690486511510

/-! ## A356842.P4053212462150838855

`eq[1, A073490(A333219(n+1))]`
-/

namespace A356842.P4053212462150838855
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A333219 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356842.P4053212462150838855

/-! ## A356842.P18228576070592815291

`comp[A356841(1+n)]`
-/

namespace A356842.P18228576070592815291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356841 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356842.P18228576070592815291

/-!
# A356843: Numbers k such that the k-th composition in standard order covers an interval of positive integers (gapless) but contains no 1's.

The programs for A356843, there is no canonical definition to state claims against.
-/

/-! ## A356843.P2797404097642550662

`lt[A333766(n), A333768(n)²]`
-/

namespace A356843.P2797404097642550662
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333766 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333768 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356843.P2797404097642550662

/-! ## A356843.P7295920705885595569

`filter[A356841(n+2), A085405(#)]`
-/

namespace A356843.P7295920705885595569
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356841 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A085405 (f1 j).toNat = 1) n)

end

end A356843.P7295920705885595569

/-! ## A356843.P10823246907831325617

`lt[A087117(3*n+1), A333768(n)]`
-/

namespace A356843.P10823246907831325617
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333768 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356843.P10823246907831325617

/-! ## A356843.P9593393215002034375

`∩[A022340(n+1), A356841(n+1)]`
-/

namespace A356843.P9593393215002034375
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022340 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356843.P9593393215002034375

/-! ## A356843.P13408886787894662568

`∩[comp[A333217(n+1)], A356841(n+1)]`
-/

namespace A356843.P13408886787894662568
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333217 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356841 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f3 j = (x : ℤ)) n

end

end A356843.P13408886787894662568

/-!
# A356844: Numbers k such that the k-th composition in standard order contains at least one 1. Numbers that are odd or whose binary expansion contains at least two adjacent 1's.

The programs for A356844, the canonical program `A356844.P3472404750105698882` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356844 has offset 1).

The definition of A356844 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356844.P11950674338971892920

`comp[xor(3*n, n)]`
-/

namespace A356844.P11950674338971892920
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (3 * n) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356844.P11950674338971892920

namespace A356844

/-- `comp[xor(3*n, n)]` -/
def P11950674338971892920.Spec : Prop :=
  ∀ n, (P11950674338971892920.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P13792005891016952179

`comp[and(2*n, -n)]`
-/

namespace A356844.P13792005891016952179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 * n : ℤ) (-(n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356844.P13792005891016952179

namespace A356844

/-- `comp[and(2*n, -n)]` -/
def P13792005891016952179.Spec : Prop :=
  ∀ n, (P13792005891016952179.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P3472404750105698882

`lt[0, and(n, ceil(n/2))]`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356844

/-- `lt[0, and(n, ceil(n/2))]` -/
def P3472404750105698882.Spec : Prop :=
  ∀ n, (P3472404750105698882.a n : ℤ) = A356844 (n + 1)

theorem P3472404750105698882.correct : P3472404750105698882.Spec := by
  intro n
  simp only [A356844, Nat.add_sub_cancel]

end A356844

/-! ## A356844.P2707802995547187756

`comp[or(2*n, n)-n]`
-/

namespace A356844.P2707802995547187756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor (2 * n) n : ℤ) - (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356844.P2707802995547187756

namespace A356844

/-- `comp[or(2*n, n)-n]` -/
def P2707802995547187756.Spec : Prop :=
  ∀ n, (P2707802995547187756.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P11748890173494352837

`comp[n-and(n, 3*n)]`
-/

namespace A356844.P11748890173494352837
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.land n (3 * n) : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356844.P11748890173494352837

namespace A356844

/-- `comp[n-and(n, 3*n)]` -/
def P11748890173494352837.Spec : Prop :=
  ∀ n, (P11748890173494352837.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P5056817178813075086

`lt[-and(n, 2*n+1), 0]`
-/

namespace A356844.P5056817178813075086
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.land n (2 * n + 1) : ℤ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A356844.P5056817178813075086

namespace A356844

/-- `lt[-and(n, 2*n+1), 0]` -/
def P5056817178813075086.Spec : Prop :=
  ∀ n, (P5056817178813075086.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P13494434671843418094

`lt[0, and(n, 2*n+1)²]`
-/

namespace A356844.P13494434671843418094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land n (2 * n + 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356844.P13494434671843418094

namespace A356844

/-- `lt[0, and(n, 2*n+1)²]` -/
def P13494434671843418094.Spec : Prop :=
  ∀ n, (P13494434671843418094.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P11858768039544840000

`comp[eq[0, and(n+1, 2*n)]]`
-/

namespace A356844.P11858768039544840000
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (2 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j = f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356844.P11858768039544840000

namespace A356844

/-- `comp[eq[0, and(n+1, 2*n)]]` -/
def P11858768039544840000.Spec : Prop :=
  ∀ n, (P11858768039544840000.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P2834231437752108787

`lt[and(n, -(n+2+n)), n]`
-/

namespace A356844.P2834231437752108787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(n + 2 + n : ℤ))

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A356844.P2834231437752108787

namespace A356844

/-- `lt[and(n, -(n+2+n)), n]` -/
def P2834231437752108787.Spec : Prop :=
  ∀ n, (P2834231437752108787.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P13702602078928898824

`lt[0, and(n+1, 2*n)^9]`
-/

namespace A356844.P13702602078928898824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.land (n + 1) (2 * n) ^ 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356844.P13702602078928898824

namespace A356844

/-- `lt[0, and(n+1, 2*n)^9]` -/
def P13702602078928898824.Spec : Prop :=
  ∀ n, (P13702602078928898824.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P16187386013750990120

`lt[or(n+1, 2*n), 3*n]`
-/

namespace A356844.P16187386013750990120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor (n + 1) (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356844.P16187386013750990120

namespace A356844

/-- `lt[or(n+1, 2*n), 3*n]` -/
def P16187386013750990120.Spec : Prop :=
  ∀ n, (P16187386013750990120.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P2907445533678416223

`lt[xor(n+1, 2*n), 3*n]`
-/

namespace A356844.P2907445533678416223
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) (2 * n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356844.P2907445533678416223

namespace A356844

/-- `lt[xor(n+1, 2*n), 3*n]` -/
def P2907445533678416223.Spec : Prop :=
  ∀ n, (P2907445533678416223.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P3554967057072561529

`eq[0, C(2, and(n+1, 2*n)²)]`
-/

namespace A356844.P3554967057072561529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (Nat.land (n + 1) (2 * n) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356844.P3554967057072561529

namespace A356844

/-- `eq[0, C(2, and(n+1, 2*n)²)]` -/
def P3554967057072561529.Spec : Prop :=
  ∀ n, (P3554967057072561529.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P9195347489845025164

`lt[and(n, -(2*n)), n-1]-1`
-/

namespace A356844.P9195347489845025164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(2 * n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j < f2 j) n : ℤ) - 1

end

end A356844.P9195347489845025164

namespace A356844

/-- `lt[and(n, -(2*n)), n-1]-1` -/
def P9195347489845025164.Spec : Prop :=
  ∀ n, P9195347489845025164.a n = A356844 (n + 1)

end A356844

/-! ## A356844.P5429582700432856964

`eq[0, C(2, and(n+1, 2*n)+1)]`
-/

namespace A356844.P5429582700432856964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (Nat.land (n + 1) (2 * n) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356844.P5429582700432856964

namespace A356844

/-- `eq[0, C(2, and(n+1, 2*n)+1)]` -/
def P5429582700432856964.Spec : Prop :=
  ∀ n, (P5429582700432856964.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P5505863521811982261

`eq[0, floor(1/and(2*n+1, n+1))]`
-/

namespace A356844.P5505863521811982261
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (Nat.land (2 * n + 1) (n + 1) : ℚ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356844.P5505863521811982261

namespace A356844

/-- `eq[0, floor(1/and(2*n+1, n+1))]` -/
def P5505863521811982261.Spec : Prop :=
  ∀ n, (P5505863521811982261.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P7078617743983055396

`comp[or(n, 2*n+1)%(2*n+1)]`
-/

namespace A356844.P7078617743983055396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 * n + 1) % (2 * n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A356844.P7078617743983055396

namespace A356844

/-- `comp[or(n, 2*n+1)%(2*n+1)]` -/
def P7078617743983055396.Spec : Prop :=
  ∀ n, (P7078617743983055396.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P9908916764436419584

`comp[A022340(n)]`
-/

namespace A356844.P9908916764436419584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022340 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356844.P9908916764436419584

namespace A356844

/-- `comp[A022340(n)]` -/
def P9908916764436419584.Spec : Prop :=
  ∀ n, (P9908916764436419584.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P5700319548350335445

`comp[A124108(n)]`
-/

namespace A356844.P5700319548350335445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124108 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356844.P5700319548350335445

namespace A356844

/-- `comp[A124108(n)]` -/
def P5700319548350335445.Spec : Prop :=
  ∀ n, (P5700319548350335445.a n : ℤ) = A356844 (n + 1)

end A356844

/-! ## A356844.P2534169764191300545

`comp[A178729(n)]`
-/

namespace A356844.P2534169764191300545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178729 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356844.P2534169764191300545

namespace A356844

/-- `comp[A178729(n)]` -/
def P2534169764191300545.Spec : Prop :=
  ∀ n, (P2534169764191300545.a n : ℤ) = A356844 (n + 1)

end A356844

/-!
# A356845: Odd numbers with gapless prime indices.

The programs for A356845, the canonical program `A356845.P13701475926047040906` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356845 has offset 1).

The definition of A356845 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5385 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356845.P16377813564645485594

`∩[1+2*n, A073491(n+1)]`
-/

namespace A356845.P16377813564645485594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356845.P16377813564645485594

namespace A356845

/-- `∩[1+2*n, A073491(n+1)]` -/
def P16377813564645485594.Spec : Prop :=
  ∀ n, (P16377813564645485594.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P5493156975730805889

`filter[1+2*n, A137794(#)]`
-/

namespace A356845.P5493156975730805889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 2 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137794 (f1 j) = 1) n)

end

end A356845.P5493156975730805889

namespace A356845

/-- `filter[1+2*n, A137794(#)]` -/
def P5493156975730805889.Spec : Prop :=
  ∀ n, (P5493156975730805889.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P9836251949238705809

`record[gcd((n+1)/2^val(n+1, 2), A117371(n+1))]`
-/

namespace A356845.P9836251949238705809
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))) (A117371 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356845.P9836251949238705809

namespace A356845

/-- `record[gcd((n+1)/2^val(n+1, 2), A117371(n+1))]` -/
def P9836251949238705809.Spec : Prop :=
  ∀ n, (P9836251949238705809.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P13701475926047040906

`eq[ϕ/a(n-1), A137794(n+1)]+1` with `a(0)=1`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A356845

/-- `eq[ϕ/a(n-1), A137794(n+1)]+1` -/
def P13701475926047040906.Spec : Prop :=
  ∀ n, (P13701475926047040906.a n : ℤ) = A356845 (n + 1)

theorem P13701475926047040906.correct : P13701475926047040906.Spec := by
  intro n
  simp only [A356845, Nat.add_sub_cancel]

end A356845

/-! ## A356845.P5746029630202509194

`∩[A073491(n+1), A004273(n)]`
-/

namespace A356845.P5746029630202509194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356845.P5746029630202509194

namespace A356845

/-- `∩[A073491(n+1), A004273(n)]` -/
def P5746029630202509194.Spec : Prop :=
  ∀ n, (P5746029630202509194.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P4071632588048518496

`∩[A073491(n+1), A060747(n)]`
-/

namespace A356845.P4071632588048518496
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060747 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356845.P4071632588048518496

namespace A356845

/-- `∩[A073491(n+1), A060747(n)]` -/
def P4071632588048518496.Spec : Prop :=
  ∀ n, (P4071632588048518496.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P15182770887845666951

`record[A074044(2*n+1)]`
-/

namespace A356845.P15182770887845666951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074044 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356845.P15182770887845666951

namespace A356845

/-- `record[A074044(2*n+1)]` -/
def P15182770887845666951.Spec : Prop :=
  ∀ n, P15182770887845666951.a n = A356845 (n + 1)

end A356845

/-! ## A356845.P5201002603426678539

`record[or((-1)^n, A074044(n+1))]`
-/

namespace A356845.P5201002603426678539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ((-1) ^ n) (A074044 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356845.P5201002603426678539

namespace A356845

/-- `record[or((-1)^n, A074044(n+1))]` -/
def P5201002603426678539.Spec : Prop :=
  ∀ n, P5201002603426678539.a n = A356845 (n + 1)

end A356845

/-! ## A356845.P3066077197754923009

`eq[n%2, A287170(round(acot(n)+n))]`
-/

namespace A356845.P3066077197754923009
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287170 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356845.P3066077197754923009

namespace A356845

/-- `eq[n%2, A287170(round(acot(n)+n))]` -/
def P3066077197754923009.Spec : Prop :=
  ∀ n, (P3066077197754923009.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P13228286427766824379

`2*lt[A287170(2*n+1), 2]+1`
-/

namespace A356845.P13228286427766824379
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287170 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A356845.P13228286427766824379

namespace A356845

/-- `2*lt[A287170(2*n+1), 2]+1` -/
def P13228286427766824379.Spec : Prop :=
  ∀ n, (P13228286427766824379.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P10688368194027947331

`filter[A073491(n+1), A000035(#)]`
-/

namespace A356845.P10688368194027947331
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A000035 (f1 j).toNat = 1) n)

end

end A356845.P10688368194027947331

namespace A356845

/-- `filter[A073491(n+1), A000035(#)]` -/
def P10688368194027947331.Spec : Prop :=
  ∀ n, P10688368194027947331.a n = A356845 (n + 1)

end A356845

/-! ## A356845.P11607017748715303051

`∩[A073491(n+1), A231564(n+1)]`
-/

namespace A356845.P11607017748715303051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073491 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231564 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356845.P11607017748715303051

namespace A356845

/-- `∩[A073491(n+1), A231564(n+1)]` -/
def P11607017748715303051.Spec : Prop :=
  ∀ n, (P11607017748715303051.a n : ℤ) = A356845 (n + 1)

end A356845

/-! ## A356845.P1450274857742520373

`filter[2*n+1, A137795(#)]`
-/

namespace A356845.P1450274857742520373
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A137795 (f1 j) = 1) n)

end

end A356845.P1450274857742520373

namespace A356845

/-- `filter[2*n+1, A137795(#)]` -/
def P1450274857742520373.Spec : Prop :=
  ∀ n, (P1450274857742520373.a n : ℤ) = A356845 (n + 1)

end A356845

/-!
# A356846: Number of integer compositions of n into parts not covering an interval of positive integers.

The programs for A356846, there is no canonical definition to state claims against.
-/

/-! ## A356846.P2361193288782114838

`A011782(n)-A107428(A028310(n))`
-/

namespace A356846.P2361193288782114838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - A107428 (A028310 n).toNat

end

end A356846.P2361193288782114838

/-! ## A356846.P10524856887254343687

`A295556(A175378(n+1))`
-/

namespace A356846.P10524856887254343687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295556 (A175378 (n + 1)).toNat

end

end A356846.P10524856887254343687

/-! ## A356846.P8183085220373513541

`A135665(A220913(n))`
-/

namespace A356846.P8183085220373513541
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135665 (A220913 n).toNat

end

end A356846.P8183085220373513541

/-! ## A356846.P12483796151545157835

`A171944(A287776(n))`
-/

namespace A356846.P12483796151545157835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171944 (A287776 n).toNat

end

end A356846.P12483796151545157835

/-! ## A356846.P14492392720608371590

`A135661(A000238(n+1))`
-/

namespace A356846.P14492392720608371590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135661 (A000238 (n + 1)).toNat

end

end A356846.P14492392720608371590

/-!
# A356847: Greedily choose a(n) to be the least prime p > a(n-1) such that all sums a(i) + a(j) - 1, 1 <= i < j, are also prime.

The programs for A356847, there is no canonical definition to state claims against.
-/

/-! ## A356847.P15744300512998115314

`round(A175532(n+2)/2)`
-/

namespace A356847.P15744300512998115314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A175532 (n + 2) : ℚ) / 2)

end

end A356847.P15744300512998115314

/-! ## A356847.P2740614909519771463

`A006530(A175532(n+2)+1)`
-/

namespace A356847.P2740614909519771463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A175532 (n + 2) + 1).toNat

end

end A356847.P2740614909519771463

/-!
# A356848: Expansion of g.f. A(x) satisfying A(x) = x * Sum_{n>=0} d^n/dx^n x^(2*n-1) * A(x)^n / n!.

The programs for A356848, there is no canonical definition to state claims against.
-/

/-! ## A356848.P6155304988713735121

`A399756(3*a(n-1))` with `a(0)=1, a(1)=1`
-/

namespace A356848.P6155304988713735121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A399756 (3 * a (n - 1)).toNat

end

end A356848.P6155304988713735121

/-!
# A356849: a(n) = a(n-1) - a(n-2) + 3*a(n-3) with a(0) = 1, a(1) = 2 and a(2) = 4.

The programs for A356849, the canonical program `A356849.P14452545432592652150` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356849 has offset 0).

The definition of A356849 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)-a(n-2)+3*a(n-3)` (program `A356849.P14452545432592652150`, by `A356849.P14452545432592652150.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356849.P11984660142453649465

`ogf((1+x+3x^2)/(1-x+x^2-3x^3))`
-/

namespace A356849.P11984660142453649465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 3] [1, -1, 1, -3] n

end

end A356849.P11984660142453649465

namespace A356849

/-- `ogf((1+x+3x^2)/(1-x+x^2-3x^3))` -/
def P11984660142453649465.Spec : Prop :=
  ∀ n, P11984660142453649465.a n = A356849 n

/-- Found by the tactic `generating_function`. -/
theorem P11984660142453649465.correct : P11984660142453649465.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356849, Nat.add_sub_cancel, A356849.P11984660142453649465.a, A356849.P14452545432592652150.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A356849

/-! ## A356849.P14452545432592652150

`a(n-1)-a(n-2)+3*a(n-3)` with `a(0)=1, a(1)=2, a(2)=4`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356849

/-- `a(n-1)-a(n-2)+3*a(n-3)` -/
def P14452545432592652150.Spec : Prop :=
  ∀ n, P14452545432592652150.a n = A356849 n

theorem P14452545432592652150.correct : P14452545432592652150.Spec := by
  intro n
  simp only [A356849]

end A356849

/-! ## A356849.P13213163909755016633

`a(n-1)-(a(n-2)-3*a(n-3))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A356849.P13213163909755016633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 1) - (a (n - 2) - 3 * a (n - 3))

end

end A356849.P13213163909755016633

namespace A356849

/-- `a(n-1)-(a(n-2)-3*a(n-3))` -/
def P13213163909755016633.Spec : Prop :=
  ∀ n, P13213163909755016633.a n = A356849 n

/-- Found by the tactic `unfold_ring`. -/
theorem P13213163909755016633.correct : P13213163909755016633.Spec := by
  intro n
  simp only [A356849, Nat.add_sub_cancel, A356849.P13213163909755016633.a, A356849.P14452545432592652150.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A356849

/-! ## A356849.P14436394841553811534

`a(n-1)+3*a(n-3)-a(n-2)` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A356849.P14436394841553811534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  a (n - 1) + 3 * a (n - 3) - a (n - 2)

end

end A356849.P14436394841553811534

namespace A356849

/-- `a(n-1)+3*a(n-3)-a(n-2)` -/
def P14436394841553811534.Spec : Prop :=
  ∀ n, P14436394841553811534.a n = A356849 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14436394841553811534.correct : P14436394841553811534.Spec := by
  sequence_tactic Tactics.keepers_merged [A356849] [A356849.P14436394841553811534.a, A356849.P14452545432592652150.a] []

end A356849

/-! ## A356849.P392062369782336069

`A042942(n+1)-A249093(A085449(n+3))`
-/

namespace A356849.P392062369782336069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042942 (n + 1) - A249093 (A085449 (n + 3)).toNat

end

end A356849.P392062369782336069

namespace A356849

/-- `A042942(n+1)-A249093(A085449(n+3))` -/
def P392062369782336069.Spec : Prop :=
  ∀ n, P392062369782336069.a n = A356849 n

end A356849

/-!
# A356850: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number not occurring earlier such that a(n) is coprime to the previous Omega(a(n)) terms.

The programs for A356850, there is no canonical definition to state claims against.
-/

/-! ## A356850.P4943162300617812043

`A084937(n+1)+A000122(A013576(n+3))`
-/

namespace A356850.P4943162300617812043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084937 (n + 1) + A000122 (A013576 (n + 3)).toNat

end

end A356850.P4943162300617812043

/-! ## A356850.P11747958609124972250

`or(A084937(n+1), A118917(A183176(n+1)))`
-/

namespace A356850.P11747958609124972250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A084937 (n + 1)) (A118917 (A183176 (n + 1)).toNat)

end

end A356850.P11747958609124972250

/-! ## A356850.P5986900599691057229

`or(A084937(n+1), A324179(A295091(n+1)))`
-/

namespace A356850.P5986900599691057229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A084937 (n + 1)) (A324179 (A295091 (n + 1)).toNat)

end

end A356850.P5986900599691057229

/-! ## A356850.P7505877864402728880

`A084937(n+1)+A025466(A172454(2*(n+1)))`
-/

namespace A356850.P7505877864402728880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084937 (n + 1) + A025466 (A172454 (2 * (n + 1))).toNat

end

end A356850.P7505877864402728880

/-! ## A356850.P7927826162829460777

`A132349(A225269(3*n+4))+A084937(n+1)`
-/

namespace A356850.P7927826162829460777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132349 (A225269 (3 * n + 4)).toNat + A084937 (n + 1)

end

end A356850.P7927826162829460777

/-!
# A356852: Minimum over all order two bases for the interval [1, n] of the maximum number of ways some number in the interval [1, n] can be written as a sum of at most two elements of the basis.

The programs for A356852, the canonical program `A356852.P6348023218238720434` is in `Seq.B002.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356852 has offset 1).

The definition of A356852 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 301 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356852.P1761497225490835162

`A004216(6*A072013(n+5))`
-/

namespace A356852.P1761497225490835162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004216 (6 * A072013 (n + 5)).toNat

end

end A356852.P1761497225490835162

namespace A356852

/-- `A004216(6*A072013(n+5))` -/
def P1761497225490835162.Spec : Prop :=
  ∀ n, P1761497225490835162.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P6216839683181206212

`A055642(A206437(n+1)+A047366(n+1))`
-/

namespace A356852.P6216839683181206212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A206437 (n + 1) + A047366 (n + 1)).toNat

end

end A356852.P6216839683181206212

namespace A356852

/-- `A055642(A206437(n+1)+A047366(n+1))` -/
def P6216839683181206212.Spec : Prop :=
  ∀ n, P6216839683181206212.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P1907630564625213651

`floor(root(A330673(n), 6))`
-/

namespace A356852.P1907630564625213651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A330673 n : ℝ) ^ (1 / (6 : ℝ))⌋

end

end A356852.P1907630564625213651

namespace A356852

/-- `floor(root(A330673(n), 6))` -/
def P1907630564625213651.Spec : Prop :=
  ∀ n, P1907630564625213651.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P6348023218238720434

`A055642(A245920(n)+A053738(n+1))`

The canonical program, it is in `Seq.B002.C007`.
-/

namespace A356852

/-- `A055642(A245920(n)+A053738(n+1))` -/
def P6348023218238720434.Spec : Prop :=
  ∀ n, P6348023218238720434.a n = A356852 (n + 1)

theorem P6348023218238720434.correct : P6348023218238720434.Spec := by
  intro n
  simp only [A356852, Nat.add_sub_cancel]

end A356852

/-! ## A356852.P9520996891090157060

`A055642(A390329(n+1)-2)`
-/

namespace A356852.P9520996891090157060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A390329 (n + 1) - 2).toNat

end

end A356852.P9520996891090157060

namespace A356852

/-- `A055642(A390329(n+1)-2)` -/
def P9520996891090157060.Spec : Prop :=
  ∀ n, P9520996891090157060.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P16072386042241342020

`A085310(floor(sqrt(A260998(n+1))))`
-/

namespace A356852.P16072386042241342020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085310 (Int.sqrt (A260998 (n + 1))).toNat

end

end A356852.P16072386042241342020

namespace A356852

/-- `A085310(floor(sqrt(A260998(n+1))))` -/
def P16072386042241342020.Spec : Prop :=
  ∀ n, P16072386042241342020.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P5588884331019672414

`A248103(floor(sqrt(A260998(n+1))))`
-/

namespace A356852.P5588884331019672414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248103 (Int.sqrt (A260998 (n + 1))).toNat

end

end A356852.P5588884331019672414

namespace A356852

/-- `A248103(floor(sqrt(A260998(n+1))))` -/
def P5588884331019672414.Spec : Prop :=
  ∀ n, P5588884331019672414.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P5656099305783510325

`A260998(floor(sqrt(A260998(n+1))))`
-/

namespace A356852.P5656099305783510325
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260998 (Int.sqrt (A260998 (n + 1))).toNat

end

end A356852.P5656099305783510325

namespace A356852

/-- `A260998(floor(sqrt(A260998(n+1))))` -/
def P5656099305783510325.Spec : Prop :=
  ∀ n, P5656099305783510325.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P5534377444843833441

`A055642(A336772(2*n+1))-1`
-/

namespace A356852.P5534377444843833441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 (A336772 (2 * n + 1)).toNat - 1

end

end A356852.P5534377444843833441

namespace A356852

/-- `A055642(A336772(2*n+1))-1` -/
def P5534377444843833441.Spec : Prop :=
  ∀ n, P5534377444843833441.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P17224147697258626028

`A055642(abs(A000036(n+4)))`
-/

namespace A356852.P17224147697258626028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055642 |A000036 (n + 4)|.toNat

end

end A356852.P17224147697258626028

namespace A356852

/-- `A055642(abs(A000036(n+4)))` -/
def P17224147697258626028.Spec : Prop :=
  ∀ n, P17224147697258626028.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P1504981970936740283

`floor(∑[A135975(n+1)]/(n+2))`
-/

namespace A356852.P1504981970936740283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135975 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (n + 2 : ℚ)⌋

end

end A356852.P1504981970936740283

namespace A356852

/-- `floor(∑[A135975(n+1)]/(n+2))` -/
def P1504981970936740283.Spec : Prop :=
  ∀ n, P1504981970936740283.a n = A356852 (n + 1)

end A356852

/-! ## A356852.P13030083099101651501

`floor(root(p?[A310001(3*n+2)], 7))`
-/

namespace A356852.P13030083099101651501
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310001 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℝ) ^ (1 / (7 : ℝ))⌋

end

end A356852.P13030083099101651501

namespace A356852

/-- `floor(root(p?[A310001(3*n+2)], 7))` -/
def P13030083099101651501.Spec : Prop :=
  ∀ n, P13030083099101651501.a n = A356852 (n + 1)

end A356852

/-!
# A356853: Number of permutations p of [2n+1] such that at most one element of {p(1),...,p(i-1)} is between p(i) and p(i+1) for all i <= 2n and p(2n+1) = n+1.

The programs for A356853, the canonical program `A356853.P18226554371735888883` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356853 has offset 0).

The definition of A356853 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A356692, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356853.P18226554371735888883

`A356692(C(2*n+1, 2)+n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A356853

/-- `A356692(C(2*n+1, 2)+n)` -/
def P18226554371735888883.Spec : Prop :=
  ∀ n, P18226554371735888883.a n = A356853 n

theorem P18226554371735888883.correct : P18226554371735888883.Spec := by
  intro n
  simp only [A356853]

end A356853

/-! ## A356853.P15938988279035864594

`A356692(∑[4*n])`
-/

namespace A356853.P15938988279035864594
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356692 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A356853.P15938988279035864594

namespace A356853

/-- `A356692(∑[4*n])` -/
def P15938988279035864594.Spec : Prop :=
  ∀ n, P15938988279035864594.a n = A356853 n

end A356853

/-!
# A356854: Palindromes that can be written in more than one way as the sum of two distinct palindromic primes.

The programs for A356854, there is no canonical definition to state claims against.
-/

/-! ## A356854.P13267295705824959041

`A356881(A167619(n+2))`
-/

namespace A356854.P13267295705824959041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356881 (A167619 (n + 2)).toNat

end

end A356854.P13267295705824959041

/-! ## A356854.P992134065718939881

`A356881(A064704(n+2))`
-/

namespace A356854.P992134065718939881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356881 (A064704 (n + 2)).toNat

end

end A356854.P992134065718939881

/-! ## A356854.P8201374538170629594

`A356881(A082743(n+1))`
-/

namespace A356854.P8201374538170629594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356881 (A082743 (n + 1)).toNat

end

end A356854.P8201374538170629594

/-!
# A356855: a(n) is the least number m such that u defined by u(i) = bigomega(m + 2i) satisfies u(i) = u(0) for 0 <= i < n and u(n) != u(0), or -1 if no such number exists.

The programs for A356855, there is no canonical definition to state claims against.
-/

/-! ## A356855.P5543251620644812926

`A113457(n+1)+A063725(A059316(n+1))`
-/

namespace A356855.P5543251620644812926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113457 (n + 1) + A063725 (A059316 (n + 1)).toNat

end

end A356855.P5543251620644812926

/-! ## A356855.P1043834010973904854

`A113457(n+1)+A034968(A239446(2*n+1))`
-/

namespace A356855.P1043834010973904854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113457 (n + 1) + A034968 (A239446 (2 * n + 1)).toNat

end

end A356855.P1043834010973904854

/-!
# A356856: Primes p such that the least positive primitive root of p (A001918) divides p-1.

The programs for A356856, there is no canonical definition to state claims against.
-/

/-! ## A356856.P4445626778700203194

`eq[A003415(n), A130823(A343662(n+1))]`
-/

namespace A356856.P4445626778700203194
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130823 (A343662 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356856.P4445626778700203194

/-! ## A356856.P16365529560400370988

`A000040(comp[A308968(3*n+4)+1]+1)`
-/

namespace A356856.P16365529560400370988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308968 (3 * n + 4) + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1)

end

end A356856.P16365529560400370988

/-! ## A356856.P16609620425091645415

`p?[record[A194978(n+1)-1]]`
-/

namespace A356856.P16609620425091645415
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194978 (n + 1) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A356856.P16609620425091645415

/-! ## A356856.P10122526692244314944

`A123318(A065385(n+1))`
-/

namespace A356856.P10122526692244314944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123318 (A065385 (n + 1)).toNat

end

end A356856.P10122526692244314944

/-!
# A356858: a(n) is the product of the first n numbers not divisible by 5.

The programs for A356858, there is no canonical definition to state claims against.
-/

/-! ## A356858.P8046543949673430529

`abs(∏[round((3-5*n)/4)])`
-/

namespace A356858.P8046543949673430529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((3 - (5 * n : ℤ) : ℚ) / 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∏ j ∈ Finset.range (n + 1), f1 j|

end

end A356858.P8046543949673430529

/-! ## A356858.P5654788451767511225

`∏[∑[(C(n, 3)-n)%2+1]]`
-/

namespace A356858.P5654788451767511225
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.choose n 3 : ℤ) - (n : ℤ)) 2 + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A356858.P5654788451767511225

/-! ## A356858.P12959562209244155762

`∏[a(n-4)+5]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=3, a(4)=4`
-/

namespace A356858.P12959562209244155762
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 3, 4] fun n f1 =>
  f1 (n - 4) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A356858.P12959562209244155762

/-! ## A356858.P17738319847590118549

`comp[5*(n+1)]*a(n-1)` with `a(0)=1`
-/

namespace A356858.P17738319847590118549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n * a (n - 1)

end

end A356858.P17738319847590118549

/-! ## A356858.P6809916098164423929

`a(n-1)*A047201(n)` with `a(0)=1`
-/

namespace A356858.P6809916098164423929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A047201 n

end

end A356858.P6809916098164423929

/-! ## A356858.P4289196432025468538

`a(n-1)*A330002(n)` with `a(0)=1`
-/

namespace A356858.P4289196432025468538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * A330002 n

end

end A356858.P4289196432025468538

/-! ## A356858.P15178611882232153625

`a(n-1)*A217562(n)/2` with `a(0)=1`
-/

namespace A356858.P15178611882232153625
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) * (A217562 n : ℚ) / 2

end

end A356858.P15178611882232153625

/-!
# A356859: a(n) is the number of zero digits in the product of the first n numbers not divisible by 5.

The programs for A356859, there is no canonical definition to state claims against.
-/

/-! ## A356859.P3435038554639221309

`A356860(n)-A356861(n)`
-/

namespace A356859.P3435038554639221309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356860 n - A356861 n

end

end A356859.P3435038554639221309

/-! ## A356859.P13565357630341955065

`A356860(n)+A001478(A356861(n)+1)+1`
-/

namespace A356859.P13565357630341955065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356860 n + (A001478 (A356861 n + 1).toNat + 1)

end

end A356859.P13565357630341955065

/-! ## A356859.P18230774004140039596

`∑{digits}[A356858(n), A000007(#)]`
-/

namespace A356859.P18230774004140039596
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000007 x).sum

end

end A356859.P18230774004140039596

/-! ## A356859.P14074464287201932975

`∑{digits}[A356858(n), A055641(#)]`
-/

namespace A356859.P14074464287201932975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055641 x).sum

end

end A356859.P14074464287201932975

/-! ## A356859.P425076754826046063

`A083025(A320922(n+1)*A341143(n))`
-/

namespace A356859.P425076754826046063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083025 (A320922 (n + 1) * A341143 (n + 22)).toNat

end

end A356859.P425076754826046063

/-!
# A356860: a(n) is the number of digits in the product of the first n numbers not divisible by 5.

The programs for A356860, there is no canonical definition to state claims against.
-/

/-! ## A356860.P16542957610102088643

`A356861(n)+A356859(n)`
-/

namespace A356860.P16542957610102088643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356861 n + A356859 n

end

end A356860.P16542957610102088643

/-! ## A356860.P1501768264162248970

`A356861(n)+∑{digits}[A356858(n), A000007(#)]`
-/

namespace A356860.P1501768264162248970
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356861 n + ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000007 x).sum

end

end A356860.P1501768264162248970

/-! ## A356860.P4369672051548589675

`A356861(n)+∑{digits}[A356858(n), A055641(#)]`
-/

namespace A356860.P4369672051548589675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356861 n + ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055641 x).sum

end

end A356860.P4369672051548589675

/-! ## A356860.P4212854304456189705

`A356859(n)+∑{digits}[A356858(n), 1-A000007(#)]`
-/

namespace A356860.P4212854304456189705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356859 n + ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - A000007 x).sum

end

end A356860.P4212854304456189705

/-! ## A356860.P18033011447224212534

`A356859(n)+∑{digits}[A356858(n), 1-A055641(#)]`
-/

namespace A356860.P18033011447224212534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356859 n + ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - A055641 x).sum

end

end A356860.P18033011447224212534

/-!
# A356861: a(n) is the number of nonzero digits in the product of the first n numbers not divisible by 5.

The programs for A356861, there is no canonical definition to state claims against.
-/

/-! ## A356861.P4845919068477962515

`A356860(n)-A356859(n)`
-/

namespace A356861.P4845919068477962515
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356860 n - A356859 n

end

end A356861.P4845919068477962515

/-! ## A356861.P8907022790446244043

`∑{digits}[A356858(n), A055640(#)]`
-/

namespace A356861.P8907022790446244043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A055640 x).sum

end

end A356861.P8907022790446244043

/-! ## A356861.P8605476073561380469

`∑{digits}[A356858(n), 1-A000007(#)]`
-/

namespace A356861.P8605476073561380469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - A000007 x).sum

end

end A356861.P8605476073561380469

/-! ## A356861.P5730241320875911696

`∑{digits}[A356858(n), 1-A055641(#)]`
-/

namespace A356861.P5730241320875911696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356858 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - A055641 x).sum

end

end A356861.P5730241320875911696

/-! ## A356861.P13190880620172738625

`A217869(A005711(2*n+1))+A005711(n+1)`
-/

namespace A356861.P13190880620172738625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217869 (A005711 (2 * n + 1)).toNat + A005711 (n + 1)

end

end A356861.P13190880620172738625

/-!
# A356862: Numbers with a unique largest prime exponent.

The programs for A356862, the canonical program `A356862.P5126583695026879254` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356862 has offset 1).

The definition of A356862 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 4889 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356862.P1997914957571962096

`comp[A362605(n+1)-2]+2`
-/

namespace A356862.P1997914957571962096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362605 (n + 1) - 2

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 2

end

end A356862.P1997914957571962096

namespace A356862

/-- `comp[A362605(n+1)-2]+2` -/
def P1997914957571962096.Spec : Prop :=
  ∀ n, (P1997914957571962096.a n : ℤ) = A356862 (n + 1)

end A356862

/-! ## A356862.P5242712380433462324

`eq[1, A362611(1+n)]+1`
-/

namespace A356862.P5242712380433462324
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362611 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356862.P5242712380433462324

namespace A356862

/-- `eq[1, A362611(1+n)]+1` -/
def P5242712380433462324.Spec : Prop :=
  ∀ n, (P5242712380433462324.a n : ℤ) = A356862 (n + 1)

end A356862

/-! ## A356862.P11060893463611507143

`eq[1, A362611(A028310(n))]`
-/

namespace A356862.P11060893463611507143
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362611 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356862.P11060893463611507143

namespace A356862

/-- `eq[1, A362611(A028310(n))]` -/
def P11060893463611507143.Spec : Prop :=
  ∀ n, (P11060893463611507143.a n : ℤ) = A356862 (n + 1)

end A356862

/-! ## A356862.P2301221696525854868

`eq[6, A214028(a(A362611(n)))]` with `a(0)=3, a(1)=10`
-/

namespace A356862.P2301221696525854868
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.rec [3, 10] fun n f2 =>
  A214028 (f2 (A362611 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356862.P2301221696525854868

namespace A356862

/-- `eq[6, A214028(a(A362611(n)))]` -/
def P2301221696525854868.Spec : Prop :=
  ∀ n, (P2301221696525854868.a n : ℤ) = A356862 (n + 1)

end A356862

/-! ## A356862.P5126583695026879254

`eq[1, A001221(A261969(n+1))]+1`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356862

/-- `eq[1, A001221(A261969(n+1))]+1` -/
def P5126583695026879254.Spec : Prop :=
  ∀ n, (P5126583695026879254.a n : ℤ) = A356862 (n + 1)

theorem P5126583695026879254.correct : P5126583695026879254.Spec := by
  intro n
  simp only [A356862, Nat.add_sub_cancel]

end A356862

/-! ## A356862.P16310419060879745661

`eq[2, A020639(A238745(n+1))]+1`
-/

namespace A356862.P16310419060879745661
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A238745 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356862.P16310419060879745661

namespace A356862

/-- `eq[2, A020639(A238745(n+1))]+1` -/
def P16310419060879745661.Spec : Prop :=
  ∀ n, (P16310419060879745661.a n : ℤ) = A356862 (n + 1)

end A356862

/-! ## A356862.P15499690587531012936

`eq[1, A195181(n)^val(A238745(n+1)+1, 2)]+1`
-/

namespace A356862.P15499690587531012936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195181 n ^ SequenceMachineLib.valuation (A238745 (n + 1) + 1).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A356862.P15499690587531012936

namespace A356862

/-- `eq[1, A195181(n)^val(A238745(n+1)+1, 2)]+1` -/
def P15499690587531012936.Spec : Prop :=
  ∀ n, (P15499690587531012936.a n : ℤ) = A356862 (n + 1)

end A356862

/-! ## A356862.P11892228842274750277

`A319161(n+2)`
-/

namespace A356862.P11892228842274750277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319161 (n + 2)

end

end A356862.P11892228842274750277

namespace A356862

/-- `A319161(n+2)` -/
def P11892228842274750277.Spec : Prop :=
  ∀ n, P11892228842274750277.a n = A356862 (n + 1)

end A356862

/-! ## A356862.P14367098782198860336

`lt[0, A136566(A242420(n+1))]+1`
-/

namespace A356862.P14367098782198860336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136566 (A242420 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A356862.P14367098782198860336

namespace A356862

/-- `lt[0, A136566(A242420(n+1))]+1` -/
def P14367098782198860336.Spec : Prop :=
  ∀ n, (P14367098782198860336.a n : ℤ) = A356862 (n + 1)

end A356862

/-!
# A356867: For n >= 1, write n = 3^m + k, where m >= 0 is the greatest power of 3 <= n, and k is in the range 0 <= k < 3^(m+1) - 3^m, then for n such that k=0, a(n)=n, and for n such that k > 0, a(n) is the smallest prime multiple p*a(k), p != 3, that is not already a term.

The programs for A356867, there is no canonical definition to state claims against.
-/

/-! ## A356867.P3648429798126975169

`A365462(1+n)+1+n`
-/

namespace A356867.P3648429798126975169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365462 (1 + n) + (1 + n : ℤ)

end

end A356867.P3648429798126975169

/-! ## A356867.P2032709483152731729

`A365463(n+1)*A365465(n+1)`
-/

namespace A356867.P2032709483152731729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365463 (n + 1) * A365465 (n + 1)

end

end A356867.P2032709483152731729

/-! ## A356867.P10267289355323063990

`(n+1)/A365464(n+1)*A365465(n+1)`
-/

namespace A356867.P10267289355323063990
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A365464 (n + 1) : ℚ) * (A365465 (n + 1) : ℚ)

end

end A356867.P10267289355323063990

/-! ## A356867.P4512149552924159860

`fo[A365390(n+1)-1]+1`
-/

namespace A356867.P4512149552924159860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365390 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A356867.P4512149552924159860

/-! ## A356867.P17491968841419643937

`fo[A365389(n+1)]+1`
-/

namespace A356867.P17491968841419643937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365389 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A356867.P17491968841419643937

/-!
# A356868: a(n) = n^2 * prime(n).

The programs for A356868, the canonical program `A356868.P3374517036359758124` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356868 has offset 1).

The definition of A356868 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)²*A000040(n+1)` (program `A356868.P3374517036359758124`, by `A356868.P3374517036359758124.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356868.P3374517036359758124

`(n+1)²*A000040(n+1)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A356868

/-- `(n+1)²*A000040(n+1)` -/
def P3374517036359758124.Spec : Prop :=
  ∀ n, P3374517036359758124.a n = A356868 (n + 1)

theorem P3374517036359758124.correct : P3374517036359758124.Spec := by
  intro n
  simp only [A356868, Nat.add_sub_cancel]

end A356868

/-! ## A356868.P13740031003831188103

`(1+n)*A033286(1+n)`
-/

namespace A356868.P13740031003831188103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * A033286 (1 + n)

end

end A356868.P13740031003831188103

namespace A356868

/-- `(1+n)*A033286(1+n)` -/
def P13740031003831188103.Spec : Prop :=
  ∀ n, P13740031003831188103.a n = A356868 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13740031003831188103.correct : P13740031003831188103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356868] [A356868.P13740031003831188103.a, A356868.P3374517036359758124.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A033286, A033286.P2794343547372572705.a]

end A356868

/-! ## A356868.P3817645957083553351

`(n+1)²*Δ[A007504(n)]`
-/

namespace A356868.P3817645957083553351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * (f1 (n + 1) - f1 n)

end

end A356868.P3817645957083553351

namespace A356868

/-- `(n+1)²*Δ[A007504(n)]` -/
def P3817645957083553351.Spec : Prop :=
  ∀ n, P3817645957083553351.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P14444493633673096766

`(n+1)*∑[A090942(n+1)]`
-/

namespace A356868.P14444493633673096766
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A356868.P14444493633673096766

namespace A356868

/-- `(n+1)*∑[A090942(n+1)]` -/
def P14444493633673096766.Spec : Prop :=
  ∀ n, P14444493633673096766.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P12527652323632538602

`(n+1)*(A083723(n+1)-n)`
-/

namespace A356868.P12527652323632538602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A083723 (n + 1) - (n : ℤ))

end

end A356868.P12527652323632538602

namespace A356868

/-- `(n+1)*(A083723(n+1)-n)` -/
def P12527652323632538602.Spec : Prop :=
  ∀ n, P12527652323632538602.a n = A356868 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12527652323632538602.correct : P12527652323632538602.Spec := by
  intro n
  simp only [A356868, Nat.add_sub_cancel, A356868.P12527652323632538602.a, A356868.P3374517036359758124.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A083723, A083723.P11482542915640984710.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356868

/-! ## A356868.P14875045057117690481

`(n+1)²*∑[A054541(n+1)]`
-/

namespace A356868.P14875045057117690481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A356868.P14875045057117690481

namespace A356868

/-- `(n+1)²*∑[A054541(n+1)]` -/
def P14875045057117690481.Spec : Prop :=
  ∀ n, P14875045057117690481.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P3295244867016112206

`(n+1)²+(n+1)²*A006093(n+1)`
-/

namespace A356868.P3295244867016112206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) + ((n + 1) ^ 2 : ℤ) * A006093 (n + 1)

end

end A356868.P3295244867016112206

namespace A356868

/-- `(n+1)²+(n+1)²*A006093(n+1)` -/
def P3295244867016112206.Spec : Prop :=
  ∀ n, P3295244867016112206.a n = A356868 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3295244867016112206.correct : P3295244867016112206.Spec := by
  intro n
  simp only [A356868, Nat.add_sub_cancel, A356868.P3295244867016112206.a, A356868.P3374517036359758124.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A006093, A006093.P2906174024863549003.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356868

/-! ## A356868.P3964864078096261978

`A000040(n+1)*A000290(n+1)`
-/

namespace A356868.P3964864078096261978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A000290 (n + 1)

end

end A356868.P3964864078096261978

namespace A356868

/-- `A000040(n+1)*A000290(n+1)` -/
def P3964864078096261978.Spec : Prop :=
  ∀ n, P3964864078096261978.a n = A356868 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P3964864078096261978.correct : P3964864078096261978.Spec := by
  intro n
  simp only [A356868, Nat.add_sub_cancel, A356868.P3964864078096261978.a, A356868.P3374517036359758124.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000290, A000290.P12206242496348924484.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356868

/-! ## A356868.P10315841194637727774

`lcm(A000040(n+1), A162395(n+1))`
-/

namespace A356868.P10315841194637727774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A000040 (n + 1)) (A162395 (n + 1))

end

end A356868.P10315841194637727774

namespace A356868

/-- `lcm(A000040(n+1), A162395(n+1))` -/
def P10315841194637727774.Spec : Prop :=
  ∀ n, (P10315841194637727774.a n : ℤ) = A356868 (n + 1)

end A356868

/-! ## A356868.P1184813804364269310

`(n+1)²*A247665(A248387(n+1))`
-/

namespace A356868.P1184813804364269310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A247665 (A248387 (n + 1)).toNat

end

end A356868.P1184813804364269310

namespace A356868

/-- `(n+1)²*A247665(A248387(n+1))` -/
def P1184813804364269310.Spec : Prop :=
  ∀ n, P1184813804364269310.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P3074966664938720401

`(A007504(n+1)-A007504(n))*(n+1)²`
-/

namespace A356868.P3074966664938720401
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A007504 (n + 1) - A007504 n) * ((n + 1) ^ 2 : ℤ)

end

end A356868.P3074966664938720401

namespace A356868

/-- `(A007504(n+1)-A007504(n))*(n+1)²` -/
def P3074966664938720401.Spec : Prop :=
  ∀ n, P3074966664938720401.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P4660498043048424786

`A000040(n+1)+A000040(n+1)*A005563(n)`
-/

namespace A356868.P4660498043048424786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + A000040 (n + 1) * A005563 n

end

end A356868.P4660498043048424786

namespace A356868

/-- `A000040(n+1)+A000040(n+1)*A005563(n)` -/
def P4660498043048424786.Spec : Prop :=
  ∀ n, P4660498043048424786.a n = A356868 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P4660498043048424786.correct : P4660498043048424786.Spec := by
  intro n
  simp only [A356868, Nat.add_sub_cancel, A356868.P4660498043048424786.a, A356868.P3374517036359758124.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A005563, A005563.P13300161655551567421.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356868

/-! ## A356868.P13348685469565114427

`(n+1)²*A008578(n+2)`
-/

namespace A356868.P13348685469565114427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A008578 (n + 2)

end

end A356868.P13348685469565114427

namespace A356868

/-- `(n+1)²*A008578(n+2)` -/
def P13348685469565114427.Spec : Prop :=
  ∀ n, P13348685469565114427.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P8560766431448026468

`A008578(n+2)*A253909(n+1)`
-/

namespace A356868.P8560766431448026468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 2) * A253909 (n + 1)

end

end A356868.P8560766431448026468

namespace A356868

/-- `A008578(n+2)*A253909(n+1)` -/
def P8560766431448026468.Spec : Prop :=
  ∀ n, P8560766431448026468.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P15901643144427195324

`(A014284(n+2)-A014284(n+1))*(n+1)²`
-/

namespace A356868.P15901643144427195324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A014284 (n + 2) - A014284 (n + 1)) * ((n + 1) ^ 2 : ℤ)

end

end A356868.P15901643144427195324

namespace A356868

/-- `(A014284(n+2)-A014284(n+1))*(n+1)²` -/
def P15901643144427195324.Spec : Prop :=
  ∀ n, P15901643144427195324.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P2331831082494209793

`lcm((n+1)², p?[abs(xor(n, -2))])`
-/

namespace A356868.P2331831082494209793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n + 1) ^ 2 : ℤ) (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A356868.P2331831082494209793

namespace A356868

/-- `lcm((n+1)², p?[abs(xor(n, -2))])` -/
def P2331831082494209793.Spec : Prop :=
  ∀ n, (P2331831082494209793.a n : ℤ) = A356868 (n + 1)

end A356868

/-! ## A356868.P8960757213308505593

`∏{d}[p?[abs(xor(n, -2))], #*(n+1)]`
-/

namespace A356868.P8960757213308505593
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (n : ℤ) (-2)|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, d * (n + 1)

end

end A356868.P8960757213308505593

namespace A356868

/-- `∏{d}[p?[abs(xor(n, -2))], #*(n+1)]` -/
def P8960757213308505593.Spec : Prop :=
  ∀ n, (P8960757213308505593.a n : ℤ) = A356868 (n + 1)

end A356868

/-! ## A356868.P12918305891447633928

`(n+1)²*A005117(A071403(n+1))`
-/

namespace A356868.P12918305891447633928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) ^ 2 : ℤ) * A005117 (A071403 (n + 1)).toNat

end

end A356868.P12918305891447633928

namespace A356868

/-- `(n+1)²*A005117(A071403(n+1))` -/
def P12918305891447633928.Spec : Prop :=
  ∀ n, P12918305891447633928.a n = A356868 (n + 1)

end A356868

/-! ## A356868.P12013228140297447927

`A000040(n+1)*A000463(2*(n+1))`
-/

namespace A356868.P12013228140297447927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A000463 (2 * (n + 1))

end

end A356868.P12013228140297447927

namespace A356868

/-- `A000040(n+1)*A000463(2*(n+1))` -/
def P12013228140297447927.Spec : Prop :=
  ∀ n, P12013228140297447927.a n = A356868 (n + 1)

end A356868

/-!
# A356870: a(n) = (A005132(2*n-1) + A005132(2*n))/4.

The programs for A356870, there is no canonical definition to state claims against.
-/

/-! ## A356870.P10693716942675202859

`(A005132(2*(n+1)-1)+A005132(2*(n+1)))/4`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A356870.P10693716942675202859
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005132 (2 * (n + 1) - 1) + A005132 (2 * (n + 1)) : ℚ) / 4

end

end A356870.P10693716942675202859

/-! ## A356870.P5426580400253055864

`Δ[A065056(2*n)/4]`
-/

namespace A356870.P5426580400253055864
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065056 (2 * n) : ℚ) / 4

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A356870.P5426580400253055864

/-!
# A356871: Primitive coreful abundant numbers (second definition): coreful abundant numbers (A308053) that are powerful numbers (A001694).

The programs for A356871, there is no canonical definition to state claims against.
-/

/-! ## A356871.P4817188766469222104

`∩[A001694(n+1), A308053(n+1)]`
-/

namespace A356871.P4817188766469222104
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308053 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356871.P4817188766469222104

/-! ## A356871.P15569265316129766673

`∩[A192636(n+1), A308053(n+1)]`
-/

namespace A356871.P15569265316129766673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192636 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308053 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356871.P15569265316129766673

/-! ## A356871.P6730124005924259413

`∩[A286708(n+1), A308053(n+1)]`
-/

namespace A356871.P6730124005924259413
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286708 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308053 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356871.P6730124005924259413

/-! ## A356871.P2494336922741918080

`∩[A308053(n+1), A363169(n+1)]`
-/

namespace A356871.P2494336922741918080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308053 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A363169 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A356871.P2494336922741918080

/-! ## A356871.P17683890950771163419

`∩[∪[(n+1)², A320966(n+1)], A308053(n+1)]`
-/

namespace A356871.P17683890950771163419
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320966 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = (x : ℤ)) n

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308053 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f4 j = (x : ℤ)) n

end

end A356871.P17683890950771163419

/-! ## A356871.P13944219753040839051

`record[A057521(A308053(n+1))]`
-/

namespace A356871.P13944219753040839051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (A308053 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356871.P13944219753040839051

/-! ## A356871.P9425861572069206720

`filter[A308053(n+1), A112526(#)]`
-/

namespace A356871.P9425861572069206720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308053 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A112526 (f1 j).toNat = 1) n)

end

end A356871.P9425861572069206720

/-!
# A356872: a(n) = k is the smallest number such that 3*k+1 contains n distinct prime factors.

The programs for A356872, there is no canonical definition to state claims against.
-/

/-! ## A356872.P15350497993154045363

`∑[A008330(A005258(n))-A258649(n)]`
-/

namespace A356872.P15350497993154045363
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008330 (A005258 n).toNat - A258649 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356872.P15350497993154045363

/-!
# A356873: a(n) is the smallest number k such that 2^k+1 has at least n distinct prime factors.

The programs for A356873, there is no canonical definition to state claims against.
-/

/-! ## A356873.P16073403266307047882

`fp[A046799(n)]`
-/

namespace A356873.P16073403266307047882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046799 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A356873.P16073403266307047882

/-!
# A356874: Write n as Sum_{i in S} 2^(i-1), where S is a set of positive integers, then a(n) = Sum_{i in S} F_i, where F_i is the i-th Fibonacci number, A000045(i).

The programs for A356874, the canonical program `A356874.P17454228626820474634` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356874 has offset 0).

The definition of A356874 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356874.P17454228626820474634

`a(floor(n/2))+a(floor(n/4))+n%2` with `a(0)=0`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356874

/-- `a(floor(n/2))+a(floor(n/4))+n%2` -/
def P17454228626820474634.Spec : Prop :=
  ∀ n, (P17454228626820474634.a n : ℤ) = A356874 n

theorem P17454228626820474634.correct : P17454228626820474634.Spec := by
  intro n
  simp only [A356874]

end A356874

/-! ## A356874.P18178772394013461668

`floor((A022290(n)+1)/ϕ)`
-/

namespace A356874.P18178772394013461668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A022290 n + 1 : ℝ) / Real.goldenRatio⌋

end

end A356874.P18178772394013461668

namespace A356874

/-- `floor((A022290(n)+1)/ϕ)` -/
def P18178772394013461668.Spec : Prop :=
  ∀ n, P18178772394013461668.a n = A356874 n

end A356874

/-! ## A356874.P11019340297861550802

`A022290(floor(n/2))+n%2`
-/

namespace A356874.P11019340297861550802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022290 ⌊(n : ℚ) / 2⌋.toNat + ((n % 2 : ℕ) : ℤ)

end

end A356874.P11019340297861550802

namespace A356874

/-- `A022290(floor(n/2))+n%2` -/
def P11019340297861550802.Spec : Prop :=
  ∀ n, P11019340297861550802.a n = A356874 n

end A356874

/-! ## A356874.P13389390490207459095

`A005206(A022290(n))`
-/

namespace A356874.P13389390490207459095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (A022290 n).toNat

end

end A356874.P13389390490207459095

namespace A356874

/-- `A005206(A022290(n))` -/
def P13389390490207459095.Spec : Prop :=
  ∀ n, P13389390490207459095.a n = A356874 n

end A356874

/-! ## A356874.P16951919427931997664

`A060143(A022290(n)+1)`
-/

namespace A356874.P16951919427931997664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060143 (A022290 n + 1).toNat

end

end A356874.P16951919427931997664

namespace A356874

/-- `A060143(A022290(n)+1)` -/
def P16951919427931997664.Spec : Prop :=
  ∀ n, P16951919427931997664.a n = A356874 n

end A356874

/-! ## A356874.P178788253514102803

`∑[1-A000045(a(n-1)*A007814(n))]` with `a(0)=0`
-/

namespace A356874.P178788253514102803
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  1 - A000045 (f1 (n - 1) * A007814 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A356874.P178788253514102803

namespace A356874

/-- `∑[1-A000045(a(n-1)*A007814(n))]` -/
def P178788253514102803.Spec : Prop :=
  ∀ n, P178788253514102803.a n = A356874 n

end A356874

/-! ## A356874.P13190003489263251972

`A022290(2*n)-A022290(n)`
-/

namespace A356874.P13190003489263251972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022290 (2 * n) - A022290 n

end

end A356874.P13190003489263251972

namespace A356874

/-- `A022290(2*n)-A022290(n)` -/
def P13190003489263251972.Spec : Prop :=
  ∀ n, P13190003489263251972.a n = A356874 n

end A356874

/-! ## A356874.P14841397764357316084

`∑{digits}[A063013(n), A000045(#)]`
-/

namespace A356874.P14841397764357316084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063013 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A356874.P14841397764357316084

namespace A356874

/-- `∑{digits}[A063013(n), A000045(#)]` -/
def P14841397764357316084.Spec : Prop :=
  ∀ n, P14841397764357316084.a n = A356874 n

end A356874

/-! ## A356874.P1612761034855292376

`∑{digits}[A086068(2*n+1), A000045(#)]`
-/

namespace A356874.P1612761034855292376
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086068 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A000045 x).sum

end

end A356874.P1612761034855292376

namespace A356874

/-- `∑{digits}[A086068(2*n+1), A000045(#)]` -/
def P1612761034855292376.Spec : Prop :=
  ∀ n, P1612761034855292376.a n = A356874 n

end A356874

/-!
# A356875: Square array, n >= 0, k >= 0, read by descending antidiagonals. A(n,k) = A022341(n)*2^k.

The programs for A356875, the canonical program `A356875.P6583603256105203401` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356875 has offset 0).

The definition of A356875 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A022341, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356875.P6583603256105203401

`A022341(col(n))*2^(row(n)-col(n))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A356875

/-- `A022341(col(n))*2^(row(n)-col(n))` -/
def P6583603256105203401.Spec : Prop :=
  ∀ n, P6583603256105203401.a n = (A356875 n : ℚ)

end A356875

/-! ## A356875.P17753285802861975202

`A003714(A035513(1+n))`
-/

namespace A356875.P17753285802861975202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003714 (A035513 (1 + n)).toNat

end

end A356875.P17753285802861975202

namespace A356875

/-- `A003714(A035513(1+n))` -/
def P17753285802861975202.Spec : Prop :=
  ∀ n, P17753285802861975202.a n = A356875 n

end A356875

/-! ## A356875.P6688393255865420509

`A022340(A035513(n+1))/2`
-/

namespace A356875.P6688393255865420509
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022340 (A035513 (n + 1)).toNat : ℚ) / 2

end

end A356875.P6688393255865420509

namespace A356875

/-- `A022340(A035513(n+1))/2` -/
def P6688393255865420509.Spec : Prop :=
  ∀ n, P6688393255865420509.a n = (A356875 n : ℚ)

end A356875

/-! ## A356875.P1930080504817884234

`A277335(A287870(n+1)+A287869(n+1))/3`
-/

namespace A356875.P1930080504817884234
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A277335 (A287870 (n + 1) + A287869 (n + 1)).toNat : ℚ) / 3

end

end A356875.P1930080504817884234

namespace A356875

/-- `A277335(A287870(n+1)+A287869(n+1))/3` -/
def P1930080504817884234.Spec : Prop :=
  ∀ n, P1930080504817884234.a n = (A356875 n : ℚ)

end A356875

/-! ## A356875.P1770373109856811007

`A054582(C(row(n)-col(n)+(A022341(col(n))-1)/2+1, 2)+(A022341(col(n))-1)/2)`
-/

namespace A356875.P1770373109856811007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054582 (SequenceMachineLib.roundAway ((Nat.choose (SequenceMachineLib.roundAway (((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℚ) + (A022341 (SequenceMachineLib.triCol n) - 1 : ℚ) / 2 + 1)).toNat 2 : ℚ) + (A022341 (SequenceMachineLib.triCol n) - 1 : ℚ) / 2)).toNat

end

end A356875.P1770373109856811007

namespace A356875

/-- `A054582(C(row(n)-col(n)+(A022341(col(n))-1)/2+1, 2)+(A022341(col(n))-1)/2)` -/
def P1770373109856811007.Spec : Prop :=
  ∀ n, P1770373109856811007.a n = A356875 n

end A356875

/-! ## A356875.P13051594466244311360

`A022340(A094608(n+1)+A175004(n+1)-A094607(n+1))/2`
-/

namespace A356875.P13051594466244311360
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A022340 (A094608 (n + 1) + (A175004 (n + 1) - A094607 (n + 1))).toNat : ℚ) / 2

end

end A356875.P13051594466244311360

namespace A356875

/-- `A022340(A094608(n+1)+A175004(n+1)-A094607(n+1))/2` -/
def P13051594466244311360.Spec : Prop :=
  ∀ n, P13051594466244311360.a n = (A356875 n : ℚ)

end A356875

/-!
# A356876: Binary weight of the composite numbers (A002808).

The programs for A356876, the canonical program `A356876.P10198726897312415874` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356876 has offset 1).

The definition of A356876 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356876.P10198726897312415874

`A000120(A002808(n+1))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A356876

/-- `A000120(A002808(n+1))` -/
def P10198726897312415874.Spec : Prop :=
  ∀ n, P10198726897312415874.a n = A356876 (n + 1)

theorem P10198726897312415874.correct : P10198726897312415874.Spec := by
  intro n
  simp only [A356876, Nat.add_sub_cancel]

end A356876

/-! ## A356876.P3279860542839087400

`∑{digits}[A115454(1+n), #]`
-/

namespace A356876.P3279860542839087400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115454 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A356876.P3279860542839087400

namespace A356876

/-- `∑{digits}[A115454(1+n), #]` -/
def P3279860542839087400.Spec : Prop :=
  ∀ n, (P3279860542839087400.a n : ℤ) = A356876 (n + 1)

end A356876

/-! ## A356876.P16231489623903628599

`A048881(lt[A033879(n+1), n])+1`
-/

namespace A356876.P16231489623903628599
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n) + 1

end

end A356876.P16231489623903628599

namespace A356876

/-- `A048881(lt[A033879(n+1), n])+1` -/
def P16231489623903628599.Spec : Prop :=
  ∀ n, P16231489623903628599.a n = A356876 (n + 1)

end A356876

/-! ## A356876.P8221093667373329654

`A000120(Δ[A053767(n)])`
-/

namespace A356876.P8221093667373329654
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053767 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (f1 (n + 1) - f1 n).toNat

end

end A356876.P8221093667373329654

namespace A356876

/-- `A000120(Δ[A053767(n)])` -/
def P8221093667373329654.Spec : Prop :=
  ∀ n, P8221093667373329654.a n = A356876 (n + 1)

end A356876

/-! ## A356876.P9105457685179337402

`A048881(A282671(n+1))`
-/

namespace A356876.P9105457685179337402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048881 (A282671 (n + 1)).toNat

end

end A356876.P9105457685179337402

namespace A356876

/-- `A048881(A282671(n+1))` -/
def P9105457685179337402.Spec : Prop :=
  ∀ n, P9105457685179337402.a n = A356876 (n + 1)

end A356876

/-! ## A356876.P2086460876402571131

`A325121(A088982(n+1))`
-/

namespace A356876.P2086460876402571131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325121 (A088982 (n + 1)).toNat

end

end A356876.P2086460876402571131

namespace A356876

/-- `A325121(A088982(n+1))` -/
def P2086460876402571131.Spec : Prop :=
  ∀ n, P2086460876402571131.a n = A356876 (n + 1)

end A356876

/-! ## A356876.P2737749687227408589

`A101080(A324600(n+2))`
-/

namespace A356876.P2737749687227408589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101080 (A324600 (n + 2)).toNat

end

end A356876.P2737749687227408589

namespace A356876

/-- `A101080(A324600(n+2))` -/
def P2737749687227408589.Spec : Prop :=
  ∀ n, P2737749687227408589.a n = A356876 (n + 1)

end A356876

/-! ## A356876.P3378056521870111289

`A001221(A289272(A018252(n+2)))`
-/

namespace A356876.P3378056521870111289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A289272 (A018252 (n + 2)).toNat).toNat

end

end A356876.P3378056521870111289

namespace A356876

/-- `A001221(A289272(A018252(n+2)))` -/
def P3378056521870111289.Spec : Prop :=
  ∀ n, P3378056521870111289.a n = A356876 (n + 1)

end A356876

/-!
# A356877: a(n) is the least number k such that (the binary weight of k) - (the binary weight of k^2) = n.

The programs for A356877, there is no canonical definition to state claims against.
-/

/-! ## A356877.P6822226192347096467

`A260986(n+1)%A260948(3*n)²`
-/

namespace A356877.P6822226192347096467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A260986 (n + 1)) (A260948 (3 * n) ^ 2)

end

end A356877.P6822226192347096467

/-! ## A356877.P1129334390672211301

`A260986(n+1)-A000007(A001076(n))`
-/

namespace A356877.P1129334390672211301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260986 (n + 1) - A000007 (A001076 n).toNat

end

end A356877.P1129334390672211301

/-! ## A356877.P4256192199962637072

`A260986(n+1)-A008683(A004009(n))`
-/

namespace A356877.P4256192199962637072
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260986 (n + 1) - A008683 (A004009 n).toNat

end

end A356877.P4256192199962637072

/-! ## A356877.P11996289264882137577

`A260986(n+1)-A048298(A000752(n))`
-/

namespace A356877.P11996289264882137577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260986 (n + 1) - A048298 (A000752 n).toNat

end

end A356877.P11996289264882137577

/-!
# A356878: a(n) is the least number of binary zeros of squares with binary weight n.

The programs for A356878, there is no canonical definition to state claims against.
-/

/-! ## A356878.P8641536060139243215

`A214560(A231897(n))`
-/

namespace A356878.P8641536060139243215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214560 (A231897 n).toNat

end

end A356878.P8641536060139243215

/-!
# A356879: Numbers k such that the sum k^x + k^y can be a square with {x, y} >= 0.

The programs for A356879, there is no canonical definition to state claims against.
-/

/-! ## A356879.P6229499015049824221

`∪[2*n², (n+2)*n]`
-/

namespace A356879.P6229499015049824221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n ^ 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n

end

end A356879.P6229499015049824221

/-! ## A356879.P14442611242461176242

`sqrt(∪[4*n^4, (n*(n+2))^2])`
-/

namespace A356879.P14442611242461176242
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n ^ 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n * (n + 2)) ^ 2

open Classical in
def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = x) n : ℝ)

end

end A356879.P14442611242461176242

/-! ## A356879.P17284815626632221966

`∪[(1+n)², A058331(n)]-1`
-/

namespace A356879.P17284815626632221966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058331 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A356879.P17284815626632221966

/-! ## A356879.P4672249663101271914

`lt[Δ[A010052(2*n)], A010052(n+1)]`
-/

namespace A356879.P4672249663101271914
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010052 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A356879.P4672249663101271914

/-! ## A356879.P11566419246765973546

`lt[A173517(n+1), Δ[A173517(2*n)]]`
-/

namespace A356879.P11566419246765973546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173517 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173517 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356879.P11566419246765973546

/-! ## A356879.P14345624375910175677

`lt[tan(A000122(2*n)), A000122(n+1)]`
-/

namespace A356879.P14345624375910175677
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tan (A000122 (2 * n) : ℝ)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000122 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℝ)) n

end

end A356879.P14345624375910175677

/-! ## A356879.P3773385799155547698

`lt[1, A056926(2*n)+A000122(n+1)]`
-/

namespace A356879.P3773385799155547698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (2 * n) + A000122 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356879.P3773385799155547698

/-! ## A356879.P6558169964927657175

`lt[A169695(2*n), A037213(n+1)+2]`
-/

namespace A356879.P6558169964927657175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169695 (2 * n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037213 (n + 1) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356879.P6558169964927657175

/-! ## A356879.P4010905007425421451

`lt[A000035(A056926(2*n)), A056926(n+1)]`
-/

namespace A356879.P4010905007425421451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (A056926 (2 * n)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A356879.P4010905007425421451

/-!
# A356880: Squares that can be expressed as the sum of two powers of two (2^x + 2^y).

The programs for A356880, the canonical program `A356880.P8649345660940387553` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356880 has offset 1).

The definition of A356880 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A356880.P5296477467168967365

`ogf((4+9x)/(1-4x^2))`
-/

namespace A356880.P5296477467168967365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 9] [1, 0, -4] n

end

end A356880.P5296477467168967365

namespace A356880

/-- `ogf((4+9x)/(1-4x^2))` -/
def P5296477467168967365.Spec : Prop :=
  ∀ n, P5296477467168967365.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5296477467168967365.correct : P5296477467168967365.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P5296477467168967365.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P8649345660940387553

`A029744(n+2)²`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A356880

/-- `A029744(n+2)²` -/
def P8649345660940387553.Spec : Prop :=
  ∀ n, P8649345660940387553.a n = A356880 (n + 1)

theorem P8649345660940387553.correct : P8649345660940387553.Spec := by
  intro n
  simp only [A356880, Nat.add_sub_cancel]

end A356880

/-! ## A356880.P7204443946851554096

`record[4*T(n-1,k-1)]` with `a(0)=4, a(1)=9`
-/

namespace A356880.P7204443946851554096
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 9] fun n f1 =>
  4 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356880.P7204443946851554096

namespace A356880

/-- `record[4*T(n-1,k-1)]` -/
def P7204443946851554096.Spec : Prop :=
  ∀ n, (P7204443946851554096.a n : ℤ) = A356880 (n + 1)

end A356880

/-! ## A356880.P5142857278019991264

`record[4*T(n-1,k)]` with `a(0)=4, a(1)=9, a(2)=16`
-/

namespace A356880.P5142857278019991264
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 9, 16] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356880.P5142857278019991264

namespace A356880

/-- `record[4*T(n-1,k)]` -/
def P5142857278019991264.Spec : Prop :=
  ∀ n, (P5142857278019991264.a n : ℤ) = A356880 (n + 1)

end A356880

/-! ## A356880.P12909618364977146096

`4*a(n-2)` with `a(0)=4, a(1)=9`
-/

namespace A356880.P12909618364977146096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4, 9] fun n a =>
  4 * a (n - 2)

end

end A356880.P12909618364977146096

namespace A356880

/-- `4*a(n-2)` -/
def P12909618364977146096.Spec : Prop :=
  ∀ n, (P12909618364977146096.a n : ℤ) = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12909618364977146096.correct : P12909618364977146096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P12909618364977146096.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P12265606746217262672

`a(n-2)/(1/2)²` with `a(0)=4, a(1)=9`
-/

namespace A356880.P12265606746217262672
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [4, 9] fun n a =>
  a (n - 2) / ((1 : ℚ) / 2) ^ 2

end

end A356880.P12265606746217262672

namespace A356880

/-- `a(n-2)/(1/2)²` -/
def P12265606746217262672.Spec : Prop :=
  ∀ n, P12265606746217262672.a n = (A356880 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P12265606746217262672.correct : P12265606746217262672.Spec := by
  sequence_tactic Tactics.window7_closers_references [A356880] [A356880.P12265606746217262672.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P3554541627962521450

`(n%2/2+4)*2^n`
-/

namespace A356880.P3554541627962521450
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n % 2 : ℕ) : ℚ) / 2 + 4) * (2 ^ n : ℚ)

end

end A356880.P3554541627962521450

namespace A356880

/-- `(n%2/2+4)*2^n` -/
def P3554541627962521450.Spec : Prop :=
  ∀ n, P3554541627962521450.a n = (A356880 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3554541627962521450.correct : P3554541627962521450.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P3554541627962521450.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P10886000623105945376

`(10-gcd(2, n))*2^(n-1)`
-/

namespace A356880.P10886000623105945376
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (10 - (Nat.gcd 2 n : ℤ) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A356880.P10886000623105945376

namespace A356880

/-- `(10-gcd(2, n))*2^(n-1)` -/
def P10886000623105945376.Spec : Prop :=
  ∀ n, P10886000623105945376.a n = (A356880 (n + 1) : ℚ)

end A356880

/-! ## A356880.P1368703429389559946

`∑[a(n-2)+a(n-2)]²` with `a(0)=2, a(1)=1, a(2)=1`
-/

namespace A356880.P1368703429389559946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 1] fun n f1 =>
  f1 (n - 2) + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) ^ 2

end

end A356880.P1368703429389559946

namespace A356880

/-- `∑[a(n-2)+a(n-2)]²` -/
def P1368703429389559946.Spec : Prop :=
  ∀ n, (P1368703429389559946.a n : ℤ) = A356880 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1368703429389559946.correct : P1368703429389559946.Spec := by
  sequence_tactic Tactics.window7_closers_references [A356880] [A356880.P1368703429389559946.f1, A356880.P1368703429389559946.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P14645560483078286878

`Δ[a(n-2)+a(n-2)-1]²` with `a(0)=0, a(1)=2`
-/

namespace A356880.P14645560483078286878
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A356880.P14645560483078286878

namespace A356880

/-- `Δ[a(n-2)+a(n-2)-1]²` -/
def P14645560483078286878.Spec : Prop :=
  ∀ n, P14645560483078286878.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14645560483078286878.correct : P14645560483078286878.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P14645560483078286878.f1, A356880.P14645560483078286878.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P16796588050477595698

`Δ[a(n-2)-(1-a(n-2))]²` with `a(0)=0, a(1)=2`
-/

namespace A356880.P16796588050477595698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n f1 =>
  f1 (n - 2) - (1 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A356880.P16796588050477595698

namespace A356880

/-- `Δ[a(n-2)-(1-a(n-2))]²` -/
def P16796588050477595698.Spec : Prop :=
  ∀ n, P16796588050477595698.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16796588050477595698.correct : P16796588050477595698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P16796588050477595698.f1, A356880.P16796588050477595698.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P633562160908323752

`Δ[A010737(n)]²`
-/

namespace A356880.P633562160908323752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010737 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A356880.P633562160908323752

namespace A356880

/-- `Δ[A010737(n)]²` -/
def P633562160908323752.Spec : Prop :=
  ∀ n, P633562160908323752.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P633562160908323752.correct : P633562160908323752.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P633562160908323752.f1, A356880.P633562160908323752.a, A356880.P8649345660940387553.a] [A010737, A010737.P13777477745647551937.a, A029744, A029744.P1115822501332250061.a]

end A356880

/-! ## A356880.P12776009543799729707

`Δ[A070875(n)]²`
-/

namespace A356880.P12776009543799729707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070875 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A356880.P12776009543799729707

namespace A356880

/-- `Δ[A070875(n)]²` -/
def P12776009543799729707.Spec : Prop :=
  ∀ n, P12776009543799729707.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12776009543799729707.correct : P12776009543799729707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P12776009543799729707.f1, A356880.P12776009543799729707.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A070875, A070875.P5163810030028047106.a]

end A356880

/-! ## A356880.P1070881851615308287

`(A052955(n)+1)²`
-/

namespace A356880.P1070881851615308287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A052955 n + 1) ^ 2

end

end A356880.P1070881851615308287

namespace A356880

/-- `(A052955(n)+1)²` -/
def P1070881851615308287.Spec : Prop :=
  ∀ n, P1070881851615308287.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1070881851615308287.correct : P1070881851615308287.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P1070881851615308287.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A052955, A052955.P5313474801376957548.a]

end A356880

/-! ## A356880.P17725865763750068749

`A164090(n+1)²`
-/

namespace A356880.P17725865763750068749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164090 (n + 1) ^ 2

end

end A356880.P17725865763750068749

namespace A356880

/-- `A164090(n+1)²` -/
def P17725865763750068749.Spec : Prop :=
  ∀ n, P17725865763750068749.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17725865763750068749.correct : P17725865763750068749.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P17725865763750068749.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A164090, A164090.P6257059095248151761.a]

end A356880

/-! ## A356880.P11627983638052705991

`Δ[A063920(n)/2]²`
-/

namespace A356880.P11627983638052705991
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063920 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A356880.P11627983638052705991

namespace A356880

/-- `Δ[A063920(n)/2]²` -/
def P11627983638052705991.Spec : Prop :=
  ∀ n, P11627983638052705991.a n = (A356880 (n + 1) : ℚ)

end A356880

/-! ## A356880.P18402251526365990849

`Δ[A200678(Δ[n²])]²`
-/

namespace A356880.P18402251526365990849
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200678 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) ^ 2

end

end A356880.P18402251526365990849

namespace A356880

/-- `Δ[A200678(Δ[n²])]²` -/
def P18402251526365990849.Spec : Prop :=
  ∀ n, P18402251526365990849.a n = A356880 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P18402251526365990849.correct : P18402251526365990849.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A356880] [A356880.P18402251526365990849.f2, A356880.P18402251526365990849.f1, A356880.P18402251526365990849.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A200678, A200678.P18426392645393721190.a]

end A356880

/-! ## A356880.P8324269083717840949

`(1-A209721(n+1))²`
-/

namespace A356880.P8324269083717840949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A209721 (n + 1)) ^ 2

end

end A356880.P8324269083717840949

namespace A356880

/-- `(1-A209721(n+1))²` -/
def P8324269083717840949.Spec : Prop :=
  ∀ n, P8324269083717840949.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8324269083717840949.correct : P8324269083717840949.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P8324269083717840949.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A209721, A209721.P2895894640332789596.a]

end A356880

/-! ## A356880.P17177316343288240830

`(2-A209722(n+1))²`
-/

namespace A356880.P17177316343288240830
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A209722 (n + 1)) ^ 2

end

end A356880.P17177316343288240830

namespace A356880

/-- `(2-A209722(n+1))²` -/
def P17177316343288240830.Spec : Prop :=
  ∀ n, P17177316343288240830.a n = A356880 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17177316343288240830.correct : P17177316343288240830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P17177316343288240830.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A209722, A209722.P13005166823701892613.a]

end A356880

/-! ## A356880.P13217489181924886968

`(A090989(n+1)/2)²`
-/

namespace A356880.P13217489181924886968
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A090989 (n + 1) : ℚ) / 2) ^ 2

end

end A356880.P13217489181924886968

namespace A356880

/-- `(A090989(n+1)/2)²` -/
def P13217489181924886968.Spec : Prop :=
  ∀ n, P13217489181924886968.a n = (A356880 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13217489181924886968.correct : P13217489181924886968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A356880] [A356880.P13217489181924886968.a, A356880.P8649345660940387553.a] [A029744, A029744.P1115822501332250061.a, A090989, A090989.P6882462002057921049.a]

end A356880

/-!
# A356882: E.g.f. satisfies: A(x) * log(A(x)) = x * (exp(x*A(x)) - 1).

The programs for A356882, there is no canonical definition to state claims against.
-/

/-! ## A356882.P6646447040751547826

`n^floor((3/2)^a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A356882.P6646447040751547826
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  (n : ℚ) ^ (⌊((3 : ℚ) / 2 : ℝ) ^ (a (n - 2) : ℝ)⌋ : ℤ)

end

end A356882.P6646447040751547826

/-! ## A356882.P4912120509457392307

`n^A000041(a(n-2))` with `a(0)=1, a(1)=0`
-/

namespace A356882.P4912120509457392307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 0] fun n a =>
  (n : ℚ) ^ (A000041 (SequenceMachineLib.roundAway (a (n - 2))).toNat : ℤ)

end

end A356882.P4912120509457392307

/-!
# A356884: E.g.f. satisfies A(x)^A(x) = 1/(1 - x*A(x))^x.

The programs for A356884, there is no canonical definition to state claims against.
-/

/-! ## A356884.P11652314572301117354

`A057367(xor(A019537(n+1), A056239(2*(n+2))))`
-/

namespace A356884.P11652314572301117354
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057367 (Int.xor (A019537 (n + 1)) (A056239 (2 * (n + 2)))).toNat

end

end A356884.P11652314572301117354

/-! ## A356884.P16772998194807692859

`n*A156247(a(n-1))` with `a(0)=1, a(1)=0, a(2)=2, a(3)=3`
-/

namespace A356884.P16772998194807692859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 2, 3] fun n a =>
  (n : ℤ) * A156247 (a (n - 1)).toNat

end

end A356884.P16772998194807692859

/-!
# A356888: a(n) = ((n-1)^2 + 2)*2^(n-2).

The programs for A356888, the canonical program `A356888.P7741469810626382481` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356888 has offset 1).

The definition of A356888 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A356888.anchor (n : ℕ) : (A356888 (n + 1) : ℚ) = (n ^ 2 + 2 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)` in `Proof.A356.A356888`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356888.P7741469810626382481

`(n²+2)*2^(n-1)`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356888

/-- `(n²+2)*2^(n-1)` -/
def P7741469810626382481.Spec : Prop :=
  ∀ n, P7741469810626382481.a n = (A356888 (n + 1) : ℚ)

end A356888

/-! ## A356888.P4268719719784985091

`ogf((1-3x+6x^2)/(1-6x+12x^2-8x^3))`
-/

namespace A356888.P4268719719784985091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 6] [1, -6, 12, -8] n

end

end A356888.P4268719719784985091

namespace A356888

/-- `ogf((1-3x+6x^2)/(1-6x+12x^2-8x^3))` -/
def P4268719719784985091.Spec : Prop :=
  ∀ n, P4268719719784985091.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P1687470495444233876

`6*a(n-1)-12*a(n-2)+8*a(n-3)` with `a(0)=1, a(1)=3, a(2)=12`
-/

namespace A356888.P1687470495444233876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 12] fun n a =>
  6 * a (n - 1) - 12 * a (n - 2) + 8 * a (n - 3)

end

end A356888.P1687470495444233876

namespace A356888

/-- `6*a(n-1)-12*a(n-2)+8*a(n-3)` -/
def P1687470495444233876.Spec : Prop :=
  ∀ n, P1687470495444233876.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P12527584725217853886

`A217527(n+2)/2`
-/

namespace A356888.P12527584725217853886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A217527 (n + 2) : ℚ) / 2

end

end A356888.P12527584725217853886

namespace A356888

/-- `A217527(n+2)/2` -/
def P12527584725217853886.Spec : Prop :=
  ∀ n, P12527584725217853886.a n = (A356888 (n + 1) : ℚ)

end A356888

/-! ## A356888.P8042035907539871425

`∑{#}[1, 2^(n-#)*C(n, #)²]`
-/

namespace A356888.P8042035907539871425
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.choose n k ^ 2 : ℚ)

end

end A356888.P8042035907539871425

namespace A356888

/-- `∑{#}[1, 2^(n-#)*C(n, #)²]` -/
def P8042035907539871425.Spec : Prop :=
  ∀ n, P8042035907539871425.a n = (A356888 (n + 1) : ℚ)

end A356888

/-! ## A356888.P17105810042847588231

`floor(2^(n-1)*(n%(n+1)*n+2))`
-/

namespace A356888.P17105810042847588231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) * ((n % (n + 1) * n + 2 : ℕ) : ℚ)⌋

end

end A356888.P17105810042847588231

namespace A356888

/-- `floor(2^(n-1)*(n%(n+1)*n+2))` -/
def P17105810042847588231.Spec : Prop :=
  ∀ n, P17105810042847588231.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P9595444371697503676

`2*a(n-1)+(2*n-1)*2^(n-1)` with `a(0)=1`
-/

namespace A356888.P9595444371697503676
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + ((2 * n : ℤ) - 1 : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ)

end

end A356888.P9595444371697503676

namespace A356888

/-- `2*a(n-1)+(2*n-1)*2^(n-1)` -/
def P9595444371697503676.Spec : Prop :=
  ∀ n, P9595444371697503676.a n = (A356888 (n + 1) : ℚ)

end A356888

/-! ## A356888.P13736938510210225768

`2^n+n*2^(n-1)+C(n, 2)*2^n`
-/

namespace A356888.P13736938510210225768
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℚ) + (n : ℚ) * (2 : ℚ) ^ ((n : ℤ) - 1 : ℤ) + (Nat.choose n 2 * 2 ^ n : ℚ)

end

end A356888.P13736938510210225768

namespace A356888

/-- `2^n+n*2^(n-1)+C(n, 2)*2^n` -/
def P13736938510210225768.Spec : Prop :=
  ∀ n, P13736938510210225768.a n = (A356888 (n + 1) : ℚ)

end A356888

/-! ## A356888.P14568187683571604609

`2^n+n*A001787(n)`
-/

namespace A356888.P14568187683571604609
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) + (n : ℤ) * A001787 n

end

end A356888.P14568187683571604609

namespace A356888

/-- `2^n+n*A001787(n)` -/
def P14568187683571604609.Spec : Prop :=
  ∀ n, P14568187683571604609.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P15858996324665993549

`A052481(n)+A001787(n)`
-/

namespace A356888.P15858996324665993549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052481 n + A001787 n

end

end A356888.P15858996324665993549

namespace A356888

/-- `A052481(n)+A001787(n)` -/
def P15858996324665993549.Spec : Prop :=
  ∀ n, P15858996324665993549.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P3103939251445609582

`A053730(n)+A001788(n)`
-/

namespace A356888.P3103939251445609582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053730 n + A001788 n

end

end A356888.P3103939251445609582

namespace A356888

/-- `A053730(n)+A001788(n)` -/
def P3103939251445609582.Spec : Prop :=
  ∀ n, P3103939251445609582.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P14843070255154134068

`A053545(n)+A048506(n)`
-/

namespace A356888.P14843070255154134068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053545 n + A048506 n

end

end A356888.P14843070255154134068

namespace A356888

/-- `A053545(n)+A048506(n)` -/
def P14843070255154134068.Spec : Prop :=
  ∀ n, P14843070255154134068.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P15045591434694987608

`A100381(n)+A001792(n)`
-/

namespace A356888.P15045591434694987608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100381 n + A001792 n

end

end A356888.P15045591434694987608

namespace A356888

/-- `A100381(n)+A001792(n)` -/
def P15045591434694987608.Spec : Prop :=
  ∀ n, P15045591434694987608.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P9294156052227386751

`A276289(n)+A081908(n)`
-/

namespace A356888.P9294156052227386751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276289 n + A081908 n

end

end A356888.P9294156052227386751

namespace A356888

/-- `A276289(n)+A081908(n)` -/
def P9294156052227386751.Spec : Prop :=
  ∀ n, P9294156052227386751.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P4480616648239102606

`A084850(n)-A036289(n)`
-/

namespace A356888.P4480616648239102606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084850 n - A036289 n

end

end A356888.P4480616648239102606

namespace A356888

/-- `A084850(n)-A036289(n)` -/
def P4480616648239102606.Spec : Prop :=
  ∀ n, P4480616648239102606.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P5046312920909140551

`A340257(n)-A001787(n)`
-/

namespace A356888.P5046312920909140551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340257 n - A001787 n

end

end A356888.P5046312920909140551

namespace A356888

/-- `A340257(n)-A001787(n)` -/
def P5046312920909140551.Spec : Prop :=
  ∀ n, P5046312920909140551.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P14158796813202788700

`lcm(A010000(n), A164111(n))`
-/

namespace A356888.P14158796813202788700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A010000 n) (A164111 n)

end

end A356888.P14158796813202788700

namespace A356888

/-- `lcm(A010000(n), A164111(n))` -/
def P14158796813202788700.Spec : Prop :=
  ∀ n, (P14158796813202788700.a n : ℤ) = A356888 (n + 1)

end A356888

/-! ## A356888.P9963552781912898538

`A104270(n+1)+A001815(n)`
-/

namespace A356888.P9963552781912898538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104270 (n + 1) + A001815 n

end

end A356888.P9963552781912898538

namespace A356888

/-- `A104270(n+1)+A001815(n)` -/
def P9963552781912898538.Spec : Prop :=
  ∀ n, P9963552781912898538.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P12825779510461310981

`A178987(n)+A007466(n+1)`
-/

namespace A356888.P12825779510461310981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178987 n + A007466 (n + 1)

end

end A356888.P12825779510461310981

namespace A356888

/-- `A178987(n)+A007466(n+1)` -/
def P12825779510461310981.Spec : Prop :=
  ∀ n, P12825779510461310981.a n = A356888 (n + 1)

end A356888

/-! ## A356888.P17421380408707354251

`A053730(n+1)-A001792(n)`
-/

namespace A356888.P17421380408707354251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053730 (n + 1) - A001792 n

end

end A356888.P17421380408707354251

namespace A356888

/-- `A053730(n+1)-A001792(n)` -/
def P17421380408707354251.Spec : Prop :=
  ∀ n, P17421380408707354251.a n = A356888 (n + 1)

end A356888

/-!
# A356889: a(n) = (n^2 + 3*n + 10/3)*4^(n-3) - 1/3.

The programs for A356889, the canonical program `A356889.P10222270756503778039` is in `Seq.B000.C048`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356889 has offset 2).

The definition of A356889 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `((n+2)²+3*(n+2)+10/3)*4^(n-1)-1/3` (program `A356889.P15084963466485852326`, by `A356889.P15084963466485852326.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A356889.P15084963466485852326

`((n+2)²+3*(n+2)+10/3)*4^(n-1)-1/3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A356889.P15084963466485852326
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n + 2) ^ 2 + 3 * (n + 2) : ℚ) + (10 : ℚ) / 3) * (4 : ℚ) ^ ((n : ℤ) - 1 : ℤ) - (1 : ℚ) / 3

end

end A356889.P15084963466485852326

namespace A356889

/-- `((n+2)²+3*(n+2)+10/3)*4^(n-1)-1/3` -/
def P15084963466485852326.Spec : Prop :=
  ∀ n, P15084963466485852326.a n = (A356889 (n + 2) : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P15084963466485852326.correct : P15084963466485852326.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A356889, Nat.add_sub_cancel, A356889.P15084963466485852326.a, A356889.P10222270756503778039.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A356889, Nat.add_sub_cancel, A356889.P15084963466485852326.a, A356889.P10222270756503778039.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A356889

/-! ## A356889.P8942659803064226556

`ogf((3-18x+32x^2-8x^3)/(1-13x+60x^2-112x^3+64x^4))`
-/

namespace A356889.P8942659803064226556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, -18, 32, -8] [1, -13, 60, -112, 64] n

end

end A356889.P8942659803064226556

namespace A356889

/-- `ogf((3-18x+32x^2-8x^3)/(1-13x+60x^2-112x^3+64x^4))` -/
def P8942659803064226556.Spec : Prop :=
  ∀ n, P8942659803064226556.a n = A356889 (n + 2)

/-- Found by the tactic `generating_function`. -/
theorem P8942659803064226556.correct : P8942659803064226556.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A356889, Nat.add_sub_cancel, A356889.P8942659803064226556.a, A356889.P10222270756503778039.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A356889

/-! ## A356889.P10222270756503778039

`13*a(n-1)-60*a(n-2)+112*a(n-3)-64*a(n-4)` with `a(0)=3, a(1)=21, a(2)=125, a(3)=693`

The canonical program, it is in `Seq.B000.C048`.
-/

namespace A356889

/-- `13*a(n-1)-60*a(n-2)+112*a(n-3)-64*a(n-4)` -/
def P10222270756503778039.Spec : Prop :=
  ∀ n, P10222270756503778039.a n = A356889 (n + 2)

theorem P10222270756503778039.correct : P10222270756503778039.Spec := by
  intro n
  simp only [A356889, Nat.add_sub_cancel]

end A356889

/-!
# A356894: a(n) is the number of 0's in the maximal tribonacci representation of n (A352103).

The programs for A356894, the canonical program `A356894.P3548736647204316849` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356894 has offset 0).

The definition of A356894 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356894.P13989046307727169346

`A356895(n)-A352104(n)`
-/

namespace A356894.P13989046307727169346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356895 n - A352104 n

end

end A356894.P13989046307727169346

namespace A356894

/-- `A356895(n)-A352104(n)` -/
def P13989046307727169346.Spec : Prop :=
  ∀ n, P13989046307727169346.a n = A356894 n

/-- Found by the tactic `unfold_references`. -/
theorem P13989046307727169346.correct : P13989046307727169346.Spec := by
  intro n
  simp only [A356894, Nat.add_sub_cancel, A356894.P13989046307727169346.a, A356894.P3548736647204316849.f1, A356894.P3548736647204316849.a, A352103, A352103.P9753175658429631275.a, A352104, A352104.P4259153123948201544.a, A356895, A356895.P6293809667426970279.a, A003796, A003796.P430726989961333611.f1, A003796.P430726989961333611.f2, A003796.P430726989961333611.a, A007088, A007088.P12432121332583687413.a, A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A056974, A056974.P14269005406388105579.a, A097256, A097256.P15554420871632320681.a, A014082, A014082.P16446960074050354385.a, A035327, A035327.P258997810375859489.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A356894

/-! ## A356894.P3548736647204316849

`∑{digits}[A352103(n), 1-#]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A356894

/-- `∑{digits}[A352103(n), 1-#]` -/
def P3548736647204316849.Spec : Prop :=
  ∀ n, P3548736647204316849.a n = A356894 n

theorem P3548736647204316849.correct : P3548736647204316849.Spec := by
  intro n
  simp only [A356894]

end A356894

/-! ## A356894.P16062870620380034249

`∑{digits}[A352103(n)+2, A023416(#)]`
-/

namespace A356894.P16062870620380034249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A023416 x).sum

end

end A356894.P16062870620380034249

namespace A356894

/-- `∑{digits}[A352103(n)+2, A023416(#)]` -/
def P16062870620380034249.Spec : Prop :=
  ∀ n, P16062870620380034249.a n = A356894 n

end A356894

/-! ## A356894.P15211422395588964965

`∑{digits}[A352103(n)+2, A117479(#)]`
-/

namespace A356894.P15211422395588964965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A117479 x).sum

end

end A356894.P15211422395588964965

namespace A356894

/-- `∑{digits}[A352103(n)+2, A117479(#)]` -/
def P15211422395588964965.Spec : Prop :=
  ∀ n, P15211422395588964965.a n = A356894 n

end A356894

/-! ## A356894.P2063279044133838486

`∑{digits}[A352103(n)+2, A278042(#)]`
-/

namespace A356894.P2063279044133838486
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A278042 x).sum

end

end A356894.P2063279044133838486

namespace A356894

/-- `∑{digits}[A352103(n)+2, A278042(#)]` -/
def P2063279044133838486.Spec : Prop :=
  ∀ n, P2063279044133838486.a n = A356894 n

end A356894

/-! ## A356894.P1152104055371696097

`∑{digits}[A007088(A003796(n+1)), 1-#]`
-/

namespace A356894.P1152104055371696097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007088 (A003796 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => 1 - (x : ℤ)).sum

end

end A356894.P1152104055371696097

namespace A356894

/-- `∑{digits}[A007088(A003796(n+1)), 1-#]` -/
def P1152104055371696097.Spec : Prop :=
  ∀ n, P1152104055371696097.a n = A356894 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1152104055371696097.correct : P1152104055371696097.Spec := by
  sequence_tactic Tactics.offset_window_closers [A356894] [A356894.P1152104055371696097.f1, A356894.P1152104055371696097.a, A356894.P3548736647204316849.f1, A356894.P3548736647204316849.a] []

end A356894

/-! ## A356894.P8508858998450485508

`A023416(A003796(n+1))`
-/

namespace A356894.P8508858998450485508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (A003796 (n + 1)).toNat

end

end A356894.P8508858998450485508

namespace A356894

/-- `A023416(A003796(n+1))` -/
def P8508858998450485508.Spec : Prop :=
  ∀ n, P8508858998450485508.a n = A356894 n

end A356894

/-!
# A356895: a(n) is the length of the maximal tribonacci representation of n (A352103).

The programs for A356895, the canonical program `A356895.P6293809667426970279` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356895 has offset 0).

The definition of A356895 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A352104, A356894, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A356895.P6293809667426970279

`A352104(n)+A356894(n)`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A356895

/-- `A352104(n)+A356894(n)` -/
def P6293809667426970279.Spec : Prop :=
  ∀ n, P6293809667426970279.a n = A356895 n

theorem P6293809667426970279.correct : P6293809667426970279.Spec := by
  intro n
  simp only [A356895]

end A356895

/-! ## A356895.P6712566277845990027

`∑{digits}[A352103(n), #!]`
-/

namespace A356895.P6712566277845990027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => Nat.factorial x).sum

end

end A356895.P6712566277845990027

namespace A356895

/-- `∑{digits}[A352103(n), #!]` -/
def P6712566277845990027.Spec : Prop :=
  ∀ n, (P6712566277845990027.a n : ℤ) = A356895 n

end A356895

/-! ## A356895.P8994738571677465276

`∑[char[A008937(2+n)]]+1`
-/

namespace A356895.P8994738571677465276
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008937 (2 + n)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A356895.P8994738571677465276

namespace A356895

/-- `∑[char[A008937(2+n)]]+1` -/
def P8994738571677465276.Spec : Prop :=
  ∀ n, (P8994738571677465276.a n : ℤ) = A356895 n

end A356895

/-! ## A356895.P2997132482370716489

`1+a(A140098(n)-n)` with `a(0)=1, a(1)=1`
-/

namespace A356895.P2997132482370716489
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  1 + a (A140098 n - (n : ℤ)).toNat

end

end A356895.P2997132482370716489

namespace A356895

/-- `1+a(A140098(n)-n)` -/
def P2997132482370716489.Spec : Prop :=
  ∀ n, (P2997132482370716489.a n : ℤ) = A356895 n

end A356895

/-! ## A356895.P11723765494967590011

`fp[A027084(n+2)+1]+1`
-/

namespace A356895.P11723765494967590011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027084 (n + 2) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A356895.P11723765494967590011

namespace A356895

/-- `fp[A027084(n+2)+1]+1` -/
def P11723765494967590011.Spec : Prop :=
  ∀ n, (P11723765494967590011.a n : ℤ) = A356895 n

end A356895

/-! ## A356895.P11819866927422716546

`∑{digits}[A352103(n), A070939(#)]`
-/

namespace A356895.P11819866927422716546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A070939 x).sum

end

end A356895.P11819866927422716546

namespace A356895

/-- `∑{digits}[A352103(n), A070939(#)]` -/
def P11819866927422716546.Spec : Prop :=
  ∀ n, P11819866927422716546.a n = A356895 n

end A356895

/-! ## A356895.P260202615494338195

`∑{digits}[A352103(n), A095791(#)]`
-/

namespace A356895.P260202615494338195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A095791 x).sum

end

end A356895.P260202615494338195

namespace A356895

/-- `∑{digits}[A352103(n), A095791(#)]` -/
def P260202615494338195.Spec : Prop :=
  ∀ n, P260202615494338195.a n = A356895 n

end A356895

/-! ## A356895.P17899346285668879242

`∑{digits}[A352103(n), A278044(#)]`
-/

namespace A356895.P17899346285668879242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A278044 x).sum

end

end A356895.P17899346285668879242

namespace A356895

/-- `∑{digits}[A352103(n), A278044(#)]` -/
def P17899346285668879242.Spec : Prop :=
  ∀ n, P17899346285668879242.a n = A356895 n

end A356895

/-! ## A356895.P8387866956481621921

`∑{digits}[2*A352103(n), A023416(#)]`
-/

namespace A356895.P8387866956481621921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A352103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A023416 x).sum

end

end A356895.P8387866956481621921

namespace A356895

/-- `∑{digits}[2*A352103(n), A023416(#)]` -/
def P8387866956481621921.Spec : Prop :=
  ∀ n, P8387866956481621921.a n = A356895 n

end A356895

/-! ## A356895.P2014124058178328224

`∑{digits}[2*A352103(n), A117479(#)]`
-/

namespace A356895.P2014124058178328224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A352103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A117479 x).sum

end

end A356895.P2014124058178328224

namespace A356895

/-- `∑{digits}[2*A352103(n), A117479(#)]` -/
def P2014124058178328224.Spec : Prop :=
  ∀ n, P2014124058178328224.a n = A356895 n

end A356895

/-! ## A356895.P7087145089540553405

`∑{digits}[2*A352103(n), A278042(#)]`
-/

namespace A356895.P7087145089540553405
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A352103 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => A278042 x).sum

end

end A356895.P7087145089540553405

namespace A356895

/-- `∑{digits}[2*A352103(n), A278042(#)]` -/
def P7087145089540553405.Spec : Prop :=
  ∀ n, P7087145089540553405.a n = A356895 n

end A356895

/-! ## A356895.P7801749270830260778

`A070939(A003796(n+1))`
-/

namespace A356895.P7801749270830260778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A003796 (n + 1)).toNat

end

end A356895.P7801749270830260778

namespace A356895

/-- `A070939(A003796(n+1))` -/
def P7801749270830260778.Spec : Prop :=
  ∀ n, P7801749270830260778.a n = A356895 n

end A356895

/-!
# A356896: Nonnegative numbers whose maximal tribonacci representation (A352103) ends in an even number of 1's.

The programs for A356896, the canonical program `A356896.P3337663924638691116` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356896 has offset 1).

The definition of A356896 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 6479 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356896.P6870178003540756514

`comp[A356897(1+n)]`
-/

namespace A356896.P6870178003540756514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356897 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356896.P6870178003540756514

namespace A356896

/-- `comp[A356897(1+n)]` -/
def P6870178003540756514.Spec : Prop :=
  ∀ n, (P6870178003540756514.a n : ℤ) = A356896 (n + 1)

end A356896

/-! ## A356896.P8174544506841068430

`comp[record[A356897(A329048(n))]]`
-/

namespace A356896.P8174544506841068430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356897 (A329048 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356896.P8174544506841068430

namespace A356896

/-- `comp[record[A356897(A329048(n))]]` -/
def P8174544506841068430.Spec : Prop :=
  ∀ n, (P8174544506841068430.a n : ℤ) = A356896 (n + 1)

end A356896

/-! ## A356896.P8475668461271264018

`comp[record[A356897(A106466(n))]]`
-/

namespace A356896.P8475668461271264018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356897 (A106466 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A356896.P8475668461271264018

namespace A356896

/-- `comp[record[A356897(A106466(n))]]` -/
def P8475668461271264018.Spec : Prop :=
  ∀ n, (P8475668461271264018.a n : ℤ) = A356896 (n + 1)

end A356896

/-! ## A356896.P3337663924638691116

`eq[0, A356898(n)%2]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A356896

/-- `eq[0, A356898(n)%2]` -/
def P3337663924638691116.Spec : Prop :=
  ∀ n, (P3337663924638691116.a n : ℤ) = A356896 (n + 1)

theorem P3337663924638691116.correct : P3337663924638691116.Spec := by
  intro n
  simp only [A356896, Nat.add_sub_cancel]

end A356896

/-! ## A356896.P4423661278603824343

`eq[1, A000034(A356898(n))]`
-/

namespace A356896.P4423661278603824343
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A356898 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356896.P4423661278603824343

namespace A356896

/-- `eq[1, A000034(A356898(n))]` -/
def P4423661278603824343.Spec : Prop :=
  ∀ n, (P4423661278603824343.a n : ℤ) = A356896 (n + 1)

end A356896

/-! ## A356896.P13257404710197498136

`eq[1, A040001(A356898(n)+1)]`
-/

namespace A356896.P13257404710197498136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A356898 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356896.P13257404710197498136

namespace A356896

/-- `eq[1, A040001(A356898(n)+1)]` -/
def P13257404710197498136.Spec : Prop :=
  ∀ n, (P13257404710197498136.a n : ℤ) = A356896 (n + 1)

end A356896

/-!
# A356897: Nonnegative numbers whose maximal tribonacci representation (A352103) ends in an odd number of 1's.

The programs for A356897, the canonical program `A356897.P11529986444036747187` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356897 has offset 1).

The definition of A356897 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5440 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356897.P11529986444036747187

`comp[A356896(1+n)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A356897

/-- `comp[A356896(1+n)]` -/
def P11529986444036747187.Spec : Prop :=
  ∀ n, (P11529986444036747187.a n : ℤ) = A356897 (n + 1)

theorem P11529986444036747187.correct : P11529986444036747187.Spec := by
  intro n
  simp only [A356897, Nat.add_sub_cancel]

end A356897

/-! ## A356897.P6349056105043916114

`lt[0, A356898(n)%2]`
-/

namespace A356897.P6349056105043916114
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A356898 n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A356897.P6349056105043916114

namespace A356897

/-- `lt[0, A356898(n)%2]` -/
def P6349056105043916114.Spec : Prop :=
  ∀ n, (P6349056105043916114.a n : ℤ) = A356897 (n + 1)

end A356897

/-! ## A356897.P737488379931505520

`eq[2, A000034(A356898(n))]`
-/

namespace A356897.P737488379931505520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A356898 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356897.P737488379931505520

namespace A356897

/-- `eq[2, A000034(A356898(n))]` -/
def P737488379931505520.Spec : Prop :=
  ∀ n, (P737488379931505520.a n : ℤ) = A356897 (n + 1)

end A356897

/-! ## A356897.P13309517040513600

`eq[1, A040001(A356898(n)+2)]`
-/

namespace A356897.P13309517040513600
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (A356898 n + 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356897.P13309517040513600

namespace A356897

/-- `eq[1, A040001(A356898(n)+2)]` -/
def P13309517040513600.Spec : Prop :=
  ∀ n, (P13309517040513600.a n : ℤ) = A356897 (n + 1)

end A356897

/-! ## A356897.P18074093142318824243

`lt[A356908(A356898(n)+1), 1]`
-/

namespace A356897.P18074093142318824243
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356908 (A356898 n + 1).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A356897.P18074093142318824243

namespace A356897

/-- `lt[A356908(A356898(n)+1), 1]` -/
def P18074093142318824243.Spec : Prop :=
  ∀ n, (P18074093142318824243.a n : ℤ) = A356897 (n + 1)

end A356897

/-! ## A356897.P15766422627374015290

`eq[1, val(A003796(n+2)+1, 2)%2]+1`
-/

namespace A356897.P15766422627374015290
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A003796 (n + 2) + 1).toNat 2 % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A356897.P15766422627374015290

namespace A356897

/-- `eq[1, val(A003796(n+2)+1, 2)%2]+1` -/
def P15766422627374015290.Spec : Prop :=
  ∀ n, (P15766422627374015290.a n : ℤ) = A356897 (n + 1)

end A356897

/-!
# A356898: a(n) is the number of trailing 1's in the maximal tribonacci representation of n (A352103).

The programs for A356898, the canonical program `A356898.P16091136273710875746` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356898 has offset 0).

The definition of A356898 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356898.P16091136273710875746

`val(A003796(1+n)+1, 2)`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A356898

/-- `val(A003796(1+n)+1, 2)` -/
def P16091136273710875746.Spec : Prop :=
  ∀ n, (P16091136273710875746.a n : ℤ) = A356898 n

theorem P16091136273710875746.correct : P16091136273710875746.Spec := by
  intro n
  simp only [A356898]

end A356898

/-! ## A356898.P5808167857671058314

`val(lt[A087117(n), 3]+1, 2)`
-/

namespace A356898.P5808167857671058314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) 2

end

end A356898.P5808167857671058314

namespace A356898

/-- `val(lt[A087117(n), 3]+1, 2)` -/
def P5808167857671058314.Spec : Prop :=
  ∀ n, (P5808167857671058314.a n : ℤ) = A356898 n

end A356898

/-! ## A356898.P1411104382665718088

`A007814(A003796(n+1)+1)`
-/

namespace A356898.P1411104382665718088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007814 (A003796 (n + 1) + 1).toNat

end

end A356898.P1411104382665718088

namespace A356898

/-- `A007814(A003796(n+1)+1)` -/
def P1411104382665718088.Spec : Prop :=
  ∀ n, P1411104382665718088.a n = A356898 n

end A356898

/-! ## A356898.P7948946553362930233

`A001511(A003796(n+1)+1)-1`
-/

namespace A356898.P7948946553362930233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A003796 (n + 1) + 1).toNat - 1

end

end A356898.P7948946553362930233

namespace A356898

/-- `A001511(A003796(n+1)+1)-1` -/
def P7948946553362930233.Spec : Prop :=
  ∀ n, P7948946553362930233.a n = A356898 n

end A356898

/-! ## A356898.P1575840368125832333

`A050603(2*A003796(n+1))-1`
-/

namespace A356898.P1575840368125832333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050603 (2 * A003796 (n + 1)).toNat - 1

end

end A356898.P1575840368125832333

namespace A356898

/-- `A050603(2*A003796(n+1))-1` -/
def P1575840368125832333.Spec : Prop :=
  ∀ n, P1575840368125832333.a n = A356898 n

end A356898

/-!
# A356899: Nonnegative numbers whose minimal and maximal tribonacci representations are the same.

The programs for A356899, the canonical program `A356899.P11987798286801387555` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A356899 has offset 1).

The definition of A356899 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2350 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A356899.P5338777445740209541

`record[A356965(n)]`
-/

namespace A356899.P5338777445740209541
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356965 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A356899.P5338777445740209541

namespace A356899

/-- `record[A356965(n)]` -/
def P5338777445740209541.Spec : Prop :=
  ∀ n, P5338777445740209541.a n = A356899 (n + 1)

end A356899

/-! ## A356899.P18256358911360597480

`eq[1, A117546(n)]`
-/

namespace A356899.P18256358911360597480
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117546 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356899.P18256358911360597480

namespace A356899

/-- `eq[1, A117546(n)]` -/
def P18256358911360597480.Spec : Prop :=
  ∀ n, (P18256358911360597480.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P13492716067437379094

`eq[A278043(n), A352104(n)]`
-/

namespace A356899.P13492716067437379094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278043 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352104 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356899.P13492716067437379094

namespace A356899

/-- `eq[A278043(n), A352104(n)]` -/
def P13492716067437379094.Spec : Prop :=
  ∀ n, (P13492716067437379094.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P173815147301322625

`eq[A278042(n), A356894(n)]`
-/

namespace A356899.P173815147301322625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278042 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356894 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356899.P173815147301322625

namespace A356899

/-- `eq[A278042(n), A356894(n)]` -/
def P173815147301322625.Spec : Prop :=
  ∀ n, (P173815147301322625.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P11987798286801387555

`lt[A003726(n+1)-A003796(n+1), 1]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A356899

/-- `lt[A003726(n+1)-A003796(n+1), 1]` -/
def P11987798286801387555.Spec : Prop :=
  ∀ n, (P11987798286801387555.a n : ℤ) = A356899 (n + 1)

theorem P11987798286801387555.correct : P11987798286801387555.Spec := by
  intro n
  simp only [A356899, Nat.add_sub_cancel]

end A356899

/-! ## A356899.P8908158118709821080

`eq[0, A014082(A003796(n+1))]`
-/

namespace A356899.P8908158118709821080
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014082 (A003796 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A356899.P8908158118709821080

namespace A356899

/-- `eq[0, A014082(A003796(n+1))]` -/
def P8908158118709821080.Spec : Prop :=
  ∀ n, (P8908158118709821080.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P16524043812196014391

`lt[A087117(A003726(n+1)), 3]`
-/

namespace A356899.P16524043812196014391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087117 (A003726 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A356899.P16524043812196014391

namespace A356899

/-- `lt[A087117(A003726(n+1)), 3]` -/
def P16524043812196014391.Spec : Prop :=
  ∀ n, (P16524043812196014391.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P14464707123053178902

`A356964(A063037(n+1))`
-/

namespace A356899.P14464707123053178902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356964 (A063037 (n + 1)).toNat

end

end A356899.P14464707123053178902

namespace A356899

/-- `A356964(A063037(n+1))` -/
def P14464707123053178902.Spec : Prop :=
  ∀ n, P14464707123053178902.a n = A356899 (n + 1)

end A356899

/-! ## A356899.P13473359818225238744

`lt[A329720(2*A003796(n+1)), 2]`
-/

namespace A356899.P13473359818225238744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329720 (2 * A003796 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A356899.P13473359818225238744

namespace A356899

/-- `lt[A329720(2*A003796(n+1)), 2]` -/
def P13473359818225238744.Spec : Prop :=
  ∀ n, (P13473359818225238744.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P8281510484158653342

`eq[A258071(n+1), A356965(n)]`
-/

namespace A356899.P8281510484158653342
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258071 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356965 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356899.P8281510484158653342

namespace A356899

/-- `eq[A258071(n+1), A356965(n)]` -/
def P8281510484158653342.Spec : Prop :=
  ∀ n, (P8281510484158653342.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P4906940759822267876

`eq[A136602(n+1), A356965(n)]`
-/

namespace A356899.P4906940759822267876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136602 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356965 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356899.P4906940759822267876

namespace A356899

/-- `eq[A136602(n+1), A356965(n)]` -/
def P4906940759822267876.Spec : Prop :=
  ∀ n, (P4906940759822267876.a n : ℤ) = A356899 (n + 1)

end A356899

/-! ## A356899.P9049161653490839636

`eq[A258070(n+1), A356965(n)]`
-/

namespace A356899.P9049161653490839636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258070 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356965 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A356899.P9049161653490839636

namespace A356899

/-- `eq[A258070(n+1), A356965(n)]` -/
def P9049161653490839636.Spec : Prop :=
  ∀ n, (P9049161653490839636.a n : ℤ) = A356899 (n + 1)

end A356899

