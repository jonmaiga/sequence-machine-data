import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C002
import Seq.B000.C006
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C032
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C010
import Seq.B002.C006
import Seq.B003.C000
import Seq.B004.C000
import Seq.B004.C001
import Seq.B005.C000
import Seq.B005.C001
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.Opaque.C001
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C006
import Seq.Opaque.C010
import Seq.Opaque.C012
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C024

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A400000: The city-building sequence: a(n) = the height h of the shortest building which can see exactly h earlier buildings.

The programs for A400000, there is no canonical definition to state claims against.
-/

/-! ## A400000.P6304832898555001872

`n-A400110(1+n)`
-/

namespace A400000.P6304832898555001872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - A400110 (1 + n)

end

end A400000.P6304832898555001872

/-! ## A400000.P16446025705005347749

`Δ[A397740(round(sqrt(n²+1)))]`
-/

namespace A400000.P16446025705005347749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397740 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A400000.P16446025705005347749

/-! ## A400000.P11372428810903712828

`Δ[A397740(n)+a((n+1)%2)]` with `a(0)=0`
-/

namespace A400000.P11372428810903712828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A397740 n + f1 ((n + 1) % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A400000.P11372428810903712828

/-! ## A400000.P13573663474291626136

`A001489(A400110(n+1))+n`
-/

namespace A400000.P13573663474291626136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A400110 (n + 1)).toNat + (n : ℤ)

end

end A400000.P13573663474291626136

/-! ## A400000.P13603725135522253887

`A397740(1+n)-A397740(A028310(n))`
-/

namespace A400000.P13603725135522253887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A397740 (1 + n) - A397740 (A028310 n).toNat

end

end A400000.P13603725135522253887

/-! ## A400000.P16919202494172768949

`A401750(∑[n+1])`
-/

namespace A400000.P16919202494172768949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A401750 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A400000.P16919202494172768949

/-!
# A400002: Start with a set of two adjacent points in a hexagonal lattice. At each iteration, add to the set the lattice points which are adjacent to exactly two points already in the set, but only if those two points are adjacent to each other. The sequence gives the number of points in the set after n iterations.

The programs for A400002, there is no canonical definition to state claims against.
-/

/-! ## A400002.P4063952983037125515

`∑[A000005(4+A116485(n))]`
-/

namespace A400002.P4063952983037125515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (4 + A116485 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P4063952983037125515

/-! ## A400002.P11028392231177489284

`∑[A109129(A191469(n+1)²)]`
-/

namespace A400002.P11028392231177489284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109129 (A191469 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P11028392231177489284

/-! ## A400002.P913042513648386668

`∑[A061389(A022894(n+2)+1)]`
-/

namespace A400002.P913042513648386668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061389 (A022894 (n + 2) + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P913042513648386668

/-! ## A400002.P10568031932547031855

`∑[A000005(1+A133847(3*n+5))]`
-/

namespace A400002.P10568031932547031855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (1 + A133847 (3 * n + 5)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P10568031932547031855

/-! ## A400002.P8553710340136552336

`∑[A000005(A010904(n)-A109417(n+1))]`
-/

namespace A400002.P8553710340136552336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A010904 n - A109417 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A400002.P8553710340136552336

/-!
# A400003: The sequence of binary decisions that defines the unique infinite path in the base-10 comma child graph.

The programs for A400003, there is no canonical definition to state claims against.
-/

/-! ## A400003.P15346841906014837869

`A267113(A339769(n+3)+A001358(n+1))`
-/

namespace A400003.P15346841906014837869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267113 (A339769 (n + 3) + A001358 (n + 1)).toNat

end

end A400003.P15346841906014837869

/-! ## A400003.P15868608790378501780

`A189723(A274154(n+1))`
-/

namespace A400003.P15868608790378501780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189723 (A274154 (n + 1)).toNat

end

end A400003.P15868608790378501780

/-! ## A400003.P6120629288292370102

`A284505(A072520(n+2)%A367346(n+4))`
-/

namespace A400003.P6120629288292370102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284505 (Int.tmod (A072520 (n + 2)) (A367346 (n + 4))).toNat

end

end A400003.P6120629288292370102

/-! ## A400003.P7923253815409206886

`A284505(A072520(n+2))`
-/

namespace A400003.P7923253815409206886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284505 (A072520 (n + 2)).toNat

end

end A400003.P7923253815409206886

/-! ## A400003.P16841564050011885249

`A030308(A211644(n)+A001222(n+1))`
-/

namespace A400003.P16841564050011885249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A211644 n + A001222 (n + 1)).toNat

end

end A400003.P16841564050011885249

/-!
# A400004: Half the minimum surface area of a rectangular box with positive integer side lengths and volume at least n.

The programs for A400004, there is no canonical definition to state claims against.
-/

/-! ## A400004.P7270930384138994041

`fp[A355880(2*n+1)]`
-/

namespace A400004.P7270930384138994041
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355880 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A400004.P7270930384138994041

/-!
# A400005: Consider the square spiral with its cells numbered starting at 0. Three players, Red, Green and Blue, take turns and place knights at the smallest unoccupied cell not attacked by an existing knight of a different color. Sequence lists squares occupied by a Red knight.

The programs for A400005, there is no canonical definition to state claims against.
-/

/-! ## A400005.P7557246517625559431

`comp[∪[∪[A395646(n+1), A395647(n+1)], A395648(n+1)]]`
-/

namespace A400005.P7557246517625559431
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395646 (n + 1)

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395647 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f3 j = (x : ℤ)) ∨ ∃ j, f4 j = (x : ℤ)) n

def f5 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A395648 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f5 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A400005.P7557246517625559431

/-! ## A400005.P3368151612275957175

`lt[A049347(A395649(n)), 0]`
-/

namespace A400005.P3368151612275957175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A395649 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A400005.P3368151612275957175

/-! ## A400005.P1020064138424296620

`eq[0, A049347(A395649(n))+2-A060576(n)]`
-/

namespace A400005.P1020064138424296620
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A395649 n).toNat + 2 - A060576 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A400005.P1020064138424296620

/-! ## A400005.P8281393000967266707

`A334108(A400511(n+1))+A130483(2*n)`
-/

namespace A400005.P8281393000967266707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334108 (A400511 (n + 1)).toNat + A130483 (2 * n)

end

end A400005.P8281393000967266707

/-!
# A400043: Maximum number of unit-cube interiors intersected by a plane in an n X n X n subdivision of a cube.

The programs for A400043, the canonical program `A400043.P585359248345907106` is in `Seq.B000.C053`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A400043 has offset 1).

The definition of A400043 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A400043.P585359248345907106

`ogf((1+5x+5x^2-x^3-x^5)/(1-2x+2x^3-x^4))`

The canonical program, it is in `Seq.B000.C053`.
-/

namespace A400043

/-- `ogf((1+5x+5x^2-x^3-x^5)/(1-2x+2x^3-x^4))` -/
def P585359248345907106.Spec : Prop :=
  ∀ n, P585359248345907106.a n = A400043 (n + 1)

theorem P585359248345907106.correct : P585359248345907106.Spec := by
  intro n
  simp only [A400043, Nat.add_sub_cancel]

end A400043

/-! ## A400043.P6821962599184074169

`2*a(n-1)-2*a(n-3)+a(n-4)` with `a(0)=1, a(1)=7, a(2)=19, a(3)=35, a(4)=57, a(5)=82`
-/

namespace A400043.P6821962599184074169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 19, 35, 57, 82] fun n a =>
  2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)

end

end A400043.P6821962599184074169

namespace A400043

/-- `2*a(n-1)-2*a(n-3)+a(n-4)` -/
def P6821962599184074169.Spec : Prop :=
  ∀ n, P6821962599184074169.a n = A400043 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6821962599184074169.correct : P6821962599184074169.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A400043, Nat.add_sub_cancel, A400043.P6821962599184074169.a, A400043.P585359248345907106.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A400043

/-! ## A400043.P3580965493242106793

`A242094(A247428((n+1)²))`
-/

namespace A400043.P3580965493242106793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242094 (A247428 ((n + 1) ^ 2)).toNat

end

end A400043.P3580965493242106793

namespace A400043

/-- `A242094(A247428((n+1)²))` -/
def P3580965493242106793.Spec : Prop :=
  ∀ n, P3580965493242106793.a n = A400043 (n + 1)

end A400043

/-!
# A400055: Product of the prime bases of the prime powers strictly between prime(n) and prime(n+1).

The programs for A400055, there is no canonical definition to state claims against.
-/

/-! ## A400055.P38024259987588252

`A099795(n+2)/A056604(n+1)`
-/

namespace A400055.P38024259987588252
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099795 (n + 2) : ℚ) / (A056604 (n + 1) : ℚ)

end

end A400055.P38024259987588252

/-! ## A400055.P9412127490059134500

`A006254(n+1)*A109923(n+2)/A056604(n+1)`
-/

namespace A400055.P9412127490059134500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006254 (n + 1) * A109923 (n + 2) : ℚ) / (A056604 (n + 1) : ℚ)

end

end A400055.P9412127490059134500

/-! ## A400055.P187375804686790725

`A099795(n+2)/(A000040(n+1)*A099795(n+1))`
-/

namespace A400055.P187375804686790725
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099795 (n + 2) : ℚ) / (A000040 (n + 1) * A099795 (n + 1) : ℚ)

end

end A400055.P187375804686790725

