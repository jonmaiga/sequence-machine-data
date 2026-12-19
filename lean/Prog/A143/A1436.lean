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
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C005
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B009.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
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
# A143600: E.g.f. satisfies: A(x) = exp(x*A(x)/A(-x)).

The programs for A143600, there is no canonical definition to state claims against.
-/

/-! ## A143600.P221766408019337907

`A005408(A064657(n)*A226506(n))`
-/

namespace A143600.P221766408019337907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A064657 n * A226506 n).toNat

end

end A143600.P221766408019337907

/-! ## A143600.P10416959382447289875

`A103832(A064657(n)*A226506(n))`
-/

namespace A143600.P10416959382447289875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103832 (A064657 n * A226506 n).toNat

end

end A143600.P10416959382447289875

/-!
# A143601: Number of labeled odd-degree trees with 2n+1 nodes.

The programs for A143601, there is no canonical definition to state claims against.
-/

/-! ## A143601.P7514933070237894095

`A058014(2*n)`
-/

namespace A143601.P7514933070237894095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058014 (2 * n)

end

end A143601.P7514933070237894095

/-! ## A143601.P11064642568685608708

`A036778(n)/Δ[n²]`
-/

namespace A143601.P11064642568685608708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A036778 n : ℚ) / ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ)

end

end A143601.P11064642568685608708

/-! ## A143601.P2011104970526072560

`∑{#}[n, A370430(C(n+1, 2)+#)]`
-/

namespace A143601.P2011104970526072560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370430 (Nat.choose (n + 1) 2 + k)

end

end A143601.P2011104970526072560

/-! ## A143601.P6420944982579330940

`∑{#}[n, A370432(C(n+1, 2)+#)]`
-/

namespace A143601.P6420944982579330940
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370432 (Nat.choose (n + 1) 2 + k)

end

end A143601.P6420944982579330940

/-!
# A143603: Triangle, read by rows, such that the g.f. of column k = G(x)^(2k+1) where G(x) = 1 + x*G(x)^3 is the g.f. of A001764 (ternary trees).

The programs for A143603, the canonical program `A143603.P15760752056093343933` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143603 has offset 1).

The definition of A143603 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143603.P15760752056093343933

`C(3*row(n)-col(n), row(n)-col(n))*(2*col(n)+1)/(2*row(n)+1)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143603

/-- `C(3*row(n)-col(n), row(n)-col(n))*(2*col(n)+1)/(2*row(n)+1)` -/
def P15760752056093343933.Spec : Prop :=
  ∀ n, P15760752056093343933.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P16117651889630575398

`A092276(n+1)-A092276(n+2)%A092276(n+1)`
-/

namespace A143603.P16117651889630575398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092276 (n + 1) - Int.tmod (A092276 (n + 2)) (A092276 (n + 1))

end

end A143603.P16117651889630575398

namespace A143603

/-- `A092276(n+1)-A092276(n+2)%A092276(n+1)` -/
def P16117651889630575398.Spec : Prop :=
  ∀ n, P16117651889630575398.a n = A143603 (n + 1)

end A143603

/-! ## A143603.P3166252035659506940

`A124305(A185869(1+n))`
-/

namespace A143603.P3166252035659506940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124305 (A185869 (1 + n)).toNat

end

end A143603.P3166252035659506940

namespace A143603

/-- `A124305(A185869(1+n))` -/
def P3166252035659506940.Spec : Prop :=
  ∀ n, P3166252035659506940.a n = A143603 (n + 1)

end A143603

/-! ## A143603.P697677411323690817

`gcd(Δ[A092276(n+1)], A112295(n))`
-/

namespace A143603.P697677411323690817
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092276 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A112295 n)

end

end A143603.P697677411323690817

namespace A143603

/-- `gcd(Δ[A092276(n+1)], A112295(n))` -/
def P697677411323690817.Spec : Prop :=
  ∀ n, (P697677411323690817.a n : ℤ) = A143603 (n + 1)

end A143603

/-! ## A143603.P16257506277969389692

`A101401(n+1)/(1-C(∑[char[∑[n]]], 2)+n)`
-/

namespace A143603.P16257506277969389692
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (1 - (Nat.choose (∑ j ∈ Finset.range (n + 1), f1 j) 2 : ℤ) + (n : ℤ) : ℚ)

end

end A143603.P16257506277969389692

namespace A143603

/-- `A101401(n+1)/(1-C(∑[char[∑[n]]], 2)+n)` -/
def P16257506277969389692.Spec : Prop :=
  ∀ n, P16257506277969389692.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P2778372628549454749

`A101401(n+1)/A002260(n+1)`
-/

namespace A143603.P2778372628549454749
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A002260 (n + 1) : ℚ)

end

end A143603.P2778372628549454749

namespace A143603

/-- `A101401(n+1)/A002260(n+1)` -/
def P2778372628549454749.Spec : Prop :=
  ∀ n, P2778372628549454749.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P14743706169290213767

`A101401(n+1)/(A002262(n)+1)`
-/

namespace A143603.P14743706169290213767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A002262 n + 1 : ℚ)

end

end A143603.P14743706169290213767

namespace A143603

/-- `A101401(n+1)/(A002262(n)+1)` -/
def P14743706169290213767.Spec : Prop :=
  ∀ n, P14743706169290213767.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P11224301787034835914

`A101401(n+1)/A097285(A005408(n))`
-/

namespace A143603.P11224301787034835914
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A097285 (A005408 n).toNat : ℚ)

end

end A143603.P11224301787034835914

namespace A143603

/-- `A101401(n+1)/A097285(A005408(n))` -/
def P11224301787034835914.Spec : Prop :=
  ∀ n, P11224301787034835914.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P1267634775302282022

`A101401(n+1)/A000720(A037126(n+1))`
-/

namespace A143603.P1267634775302282022
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A000720 (A037126 (n + 1)).toNat : ℚ)

end

end A143603.P1267634775302282022

namespace A143603

/-- `A101401(n+1)/A000720(A037126(n+1))` -/
def P1267634775302282022.Spec : Prop :=
  ∀ n, P1267634775302282022.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P7188984878947313608

`A101401(n+1)/A004736(A038722(n+1))`
-/

namespace A143603.P7188984878947313608
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A004736 (A038722 (n + 1)).toNat : ℚ)

end

end A143603.P7188984878947313608

namespace A143603

/-- `A101401(n+1)/A004736(A038722(n+1))` -/
def P7188984878947313608.Spec : Prop :=
  ∀ n, P7188984878947313608.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P6495970001388595400

`A101401(n+1)/A097285(A317107(n+1))`
-/

namespace A143603.P6495970001388595400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A097285 (A317107 (n + 1)).toNat : ℚ)

end

end A143603.P6495970001388595400

namespace A143603

/-- `A101401(n+1)/A097285(A317107(n+1))` -/
def P6495970001388595400.Spec : Prop :=
  ∀ n, P6495970001388595400.a n = (A143603 (n + 1) : ℚ)

end A143603

/-! ## A143603.P15262805900526023382

`A101401(n+1)/A000005(A059268(n))`
-/

namespace A143603.P15262805900526023382
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A101401 (n + 1) : ℚ) / (A000005 (A059268 n).toNat : ℚ)

end

end A143603.P15262805900526023382

namespace A143603

/-- `A101401(n+1)/A000005(A059268(n))` -/
def P15262805900526023382.Spec : Prop :=
  ∀ n, P15262805900526023382.a n = (A143603 (n + 1) : ℚ)

end A143603

/-!
# A143606: Expansion of x/(1+x-x^3-x^5-x^6-x^7-x^9+x^11+x^12).

The programs for A143606, the canonical program `A143606.P4308449090528026381` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143606 has offset 1).

The definition of A143606 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+x-x^3-x^5-x^6-x^7-x^9+x^11+x^12))` (program `A143606.P4308449090528026381`, by `A143606.P4308449090528026381.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143606.P4308449090528026381

`ogf(1/(1+x-x^3-x^5-x^6-x^7-x^9+x^11+x^12))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143606

/-- `ogf(1/(1+x-x^3-x^5-x^6-x^7-x^9+x^11+x^12))` -/
def P4308449090528026381.Spec : Prop :=
  ∀ n, P4308449090528026381.a n = A143606 (n + 1)

theorem P4308449090528026381.correct : P4308449090528026381.Spec := by
  intro n
  simp only [A143606, Nat.add_sub_cancel]

end A143606

/-!
# A143607: Numerators of principal and intermediate convergents to 2^(1/2).

The programs for A143607, the canonical program `A143607.P7330589250483350144` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143607 has offset 1).

The definition of A143607 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143607.P3529680911807352865

`ogf((1+3x+2x^2+x^3+x^4)/(1-2x^2-x^4))`
-/

namespace A143607.P3529680911807352865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 2, 1, 1] [1, 0, -2, 0, -1] n

end

end A143607.P3529680911807352865

namespace A143607

/-- `ogf((1+3x+2x^2+x^3+x^4)/(1-2x^2-x^4))` -/
def P3529680911807352865.Spec : Prop :=
  ∀ n, P3529680911807352865.a n = A143607 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P3529680911807352865.correct : P3529680911807352865.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143607, Nat.add_sub_cancel, A143607.P3529680911807352865.a, A143607.P7330589250483350144.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A143607

/-! ## A143607.P7330589250483350144

`2*a(n-2)+a(n-4)` with `a(0)=1, a(1)=3, a(2)=4, a(3)=7, a(4)=10`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143607

/-- `2*a(n-2)+a(n-4)` -/
def P7330589250483350144.Spec : Prop :=
  ∀ n, (P7330589250483350144.a n : ℤ) = A143607 (n + 1)

theorem P7330589250483350144.correct : P7330589250483350144.Spec := by
  intro n
  simp only [A143607, Nat.add_sub_cancel]

end A143607

/-! ## A143607.P15491063809532672091

`a(n-1)+a(and(n-1, -2)-1)` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A143607.P15491063809532672091
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  a (n - 1) + a (Int.land ((n : ℤ) - 1) (-2) - 1).toNat

end

end A143607.P15491063809532672091

namespace A143607

/-- `a(n-1)+a(and(n-1, -2)-1)` -/
def P15491063809532672091.Spec : Prop :=
  ∀ n, (P15491063809532672091.a n : ℤ) = A143607 (n + 1)

end A143607

/-! ## A143607.P14799456713109199986

`record[A097564(4+n)]`
-/

namespace A143607.P14799456713109199986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (4 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143607.P14799456713109199986

namespace A143607

/-- `record[A097564(4+n)]` -/
def P14799456713109199986.Spec : Prop :=
  ∀ n, P14799456713109199986.a n = A143607 (n + 1)

end A143607

/-! ## A143607.P6790743640610753840

`A152113(n)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A143607.P6790743640610753840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A152113 n + a (n - 1)

end

end A143607.P6790743640610753840

namespace A143607

/-- `A152113(n)+a(n-1)` -/
def P6790743640610753840.Spec : Prop :=
  ∀ n, P6790743640610753840.a n = A143607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6790743640610753840.correct : P6790743640610753840.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143607] [A143607.P6790743640610753840.a, A143607.P7330589250483350144.a] [A152113, A152113.P8080247494691833911.a]

end A143607

/-! ## A143607.P13231110974072819952

`∑[A002965(or(1, n+1))+char[1]]`
-/

namespace A143607.P13231110974072819952
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002965 (Nat.lor 1 (n + 1)) + ((if ∃ j, f2 j = n then 1 else 0 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143607.P13231110974072819952

namespace A143607

/-- `∑[A002965(or(1, n+1))+char[1]]` -/
def P13231110974072819952.Spec : Prop :=
  ∀ n, P13231110974072819952.a n = A143607 (n + 1)

end A143607

/-! ## A143607.P18085915395600481277

`a(n-2-char[A004275(n)])+a(n-1)` with `a(0)=1, a(1)=3, a(2)=4`
-/

namespace A143607.P18085915395600481277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4] fun n a =>
  a ((n : ℤ) - 2 - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)).toNat + a (n - 1)

end

end A143607.P18085915395600481277

namespace A143607

/-- `a(n-2-char[A004275(n)])+a(n-1)` -/
def P18085915395600481277.Spec : Prop :=
  ∀ n, (P18085915395600481277.a n : ℤ) = A143607 (n + 1)

end A143607

/-! ## A143607.P11164285429592313205

`A097564(A049636(n))`
-/

namespace A143607.P11164285429592313205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (A049636 n).toNat

end

end A143607.P11164285429592313205

namespace A143607

/-- `A097564(A049636(n))` -/
def P11164285429592313205.Spec : Prop :=
  ∀ n, P11164285429592313205.a n = A143607 (n + 1)

end A143607

/-! ## A143607.P6408019891386092263

`A082766(A171463(n+1))`
-/

namespace A143607.P6408019891386092263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 (A171463 (n + 1)).toNat

end

end A143607.P6408019891386092263

namespace A143607

/-- `A082766(A171463(n+1))` -/
def P6408019891386092263.Spec : Prop :=
  ∀ n, P6408019891386092263.a n = A143607 (n + 1)

end A143607

/-! ## A143607.P5247784254901436539

`A119016(A087156(n+1)+2)`
-/

namespace A143607.P5247784254901436539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (A087156 (n + 1) + 2).toNat

end

end A143607.P5247784254901436539

namespace A143607

/-- `A119016(A087156(n+1)+2)` -/
def P5247784254901436539.Spec : Prop :=
  ∀ n, P5247784254901436539.a n = A143607 (n + 1)

end A143607

/-! ## A143607.P1946081239620527536

`A249576(lt[A347633(2*n+1), n])`
-/

namespace A143607.P1946081239620527536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347633 (2 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A143607.P1946081239620527536

namespace A143607

/-- `A249576(lt[A347633(2*n+1), n])` -/
def P1946081239620527536.Spec : Prop :=
  ∀ n, P1946081239620527536.a n = A143607 (n + 1)

end A143607

/-! ## A143607.P16722795833889409896

`A152113(n+1)+A152113(n+2)-A082766(n+1)`
-/

namespace A143607.P16722795833889409896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152113 (n + 1) + (A152113 (n + 2) - A082766 (n + 1))

end

end A143607.P16722795833889409896

namespace A143607

/-- `A152113(n+1)+A152113(n+2)-A082766(n+1)` -/
def P16722795833889409896.Spec : Prop :=
  ∀ n, P16722795833889409896.a n = A143607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16722795833889409896.correct : P16722795833889409896.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143607] [A143607.P16722795833889409896.a, A143607.P7330589250483350144.a] [A082766, A082766.P396328281695764804.a, A152113, A152113.P8080247494691833911.a]

end A143607

/-! ## A143607.P1557672131169885751

`A135246(n+1)-a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A143607.P1557672131169885751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A135246 (n + 1) - a (n - 1)

end

end A143607.P1557672131169885751

namespace A143607

/-- `A135246(n+1)-a(n-1)` -/
def P1557672131169885751.Spec : Prop :=
  ∀ n, P1557672131169885751.a n = A143607 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1557672131169885751.correct : P1557672131169885751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143607] [A143607.P1557672131169885751.a, A143607.P7330589250483350144.a] [A135246, A135246.P2869966664397965136.a]

end A143607

/-!
# A143608: A005319 and A002315 interleaved.

The programs for A143608, the canonical program `A143608.P14849968275609373896` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143608 has offset 0).

The definition of A143608 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143608.P4579421070428576009

`ogf((x+4x^2+x^3)/(1-6x^2+x^4))`
-/

namespace A143608.P4579421070428576009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 4, 1] [1, 0, -6, 0, 1] n

end

end A143608.P4579421070428576009

namespace A143608

/-- `ogf((x+4x^2+x^3)/(1-6x^2+x^4))` -/
def P4579421070428576009.Spec : Prop :=
  ∀ n, P4579421070428576009.a n = A143608 n

/-- Found by the tactic `generating_function`. -/
theorem P4579421070428576009.correct : P4579421070428576009.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143608, Nat.add_sub_cancel, A143608.P4579421070428576009.a, A143608.P14849968275609373896.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143608

/-! ## A143608.P14849968275609373896

`6*a(n-2)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=4, a(3)=7`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143608

/-- `6*a(n-2)-a(n-4)` -/
def P14849968275609373896.Spec : Prop :=
  ∀ n, P14849968275609373896.a n = A143608 n

theorem P14849968275609373896.correct : P14849968275609373896.Spec := by
  intro n
  simp only [A143608]

end A143608

/-! ## A143608.P11336132175183698139

`A084068(n+1)-A079496(n)`
-/

namespace A143608.P11336132175183698139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) - A079496 n

end

end A143608.P11336132175183698139

namespace A143608

/-- `A084068(n+1)-A079496(n)` -/
def P11336132175183698139.Spec : Prop :=
  ∀ n, P11336132175183698139.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11336132175183698139.correct : P11336132175183698139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P11336132175183698139.a, A143608.P14849968275609373896.a] [A079496, A079496.P13642259077477733113.a, A084068, A084068.P4389367764895456955.a]

end A143608

/-! ## A143608.P14167525225786128807

`A227972(3*n+2)`
-/

namespace A143608.P14167525225786128807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227972 (3 * n + 2)

end

end A143608.P14167525225786128807

namespace A143608

/-- `A227972(3*n+2)` -/
def P14167525225786128807.Spec : Prop :=
  ∀ n, P14167525225786128807.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14167525225786128807.correct : P14167525225786128807.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P14167525225786128807.a, A143608.P14849968275609373896.a] [A227972, A227972.P12248958388698070839.a]

end A143608

/-! ## A143608.P2390158670577478593

`A119016(or(1, n)+n)`
-/

namespace A143608.P2390158670577478593
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (Nat.lor 1 n + n)

end

end A143608.P2390158670577478593

namespace A143608

/-- `A119016(or(1, n)+n)` -/
def P2390158670577478593.Spec : Prop :=
  ∀ n, P2390158670577478593.a n = A143608 n

end A143608

/-! ## A143608.P5365911837669492205

`A249576(2*comp[3*n])`
-/

namespace A143608.P5365911837669492205
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (2 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A143608.P5365911837669492205

namespace A143608

/-- `A249576(2*comp[3*n])` -/
def P5365911837669492205.Spec : Prop :=
  ∀ n, P5365911837669492205.a n = A143608 n

end A143608

/-! ## A143608.P6910102615816930930

`A097564(A047233(n+1))`
-/

namespace A143608.P6910102615816930930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (A047233 (n + 1)).toNat

end

end A143608.P6910102615816930930

namespace A143608

/-- `A097564(A047233(n+1))` -/
def P6910102615816930930.Spec : Prop :=
  ∀ n, P6910102615816930930.a n = A143608 n

end A143608

/-! ## A143608.P13501234228650627243

`A143609(n+1)-2*A079496(n)`
-/

namespace A143608.P13501234228650627243
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143609 (n + 1) - 2 * A079496 n

end

end A143608.P13501234228650627243

namespace A143608

/-- `A143609(n+1)-2*A079496(n)` -/
def P13501234228650627243.Spec : Prop :=
  ∀ n, P13501234228650627243.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13501234228650627243.correct : P13501234228650627243.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P13501234228650627243.a, A143608.P14849968275609373896.a] [A079496, A079496.P13642259077477733113.a, A143609, A143609.P8190246402705195611.a]

end A143608

/-! ## A143608.P15671744383755302249

`A077442(n)%A077985(n)`
-/

namespace A143608.P15671744383755302249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077442 n) (A077985 n)

end

end A143608.P15671744383755302249

namespace A143608

/-- `A077442(n)%A077985(n)` -/
def P15671744383755302249.Spec : Prop :=
  ∀ n, P15671744383755302249.a n = A143608 n

end A143608

/-! ## A143608.P684309094389902569

`A077442(n)-A000129(n+1)`
-/

namespace A143608.P684309094389902569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077442 n - A000129 (n + 1)

end

end A143608.P684309094389902569

namespace A143608

/-- `A077442(n)-A000129(n+1)` -/
def P684309094389902569.Spec : Prop :=
  ∀ n, P684309094389902569.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P684309094389902569.correct : P684309094389902569.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P684309094389902569.a, A143608.P14849968275609373896.a] [A000129, A000129.P3563729298025900801.a, A077442, A077442.P5365725196135431376.a]

end A143608

/-! ## A143608.P459465671381354823

`A176981(n+2)+A077442(n)`
-/

namespace A143608.P459465671381354823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176981 (n + 2) + A077442 n

end

end A143608.P459465671381354823

namespace A143608

/-- `A176981(n+2)+A077442(n)` -/
def P459465671381354823.Spec : Prop :=
  ∀ n, P459465671381354823.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P459465671381354823.correct : P459465671381354823.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P459465671381354823.a, A143608.P14849968275609373896.a] [A077442, A077442.P5365725196135431376.a, A176981, A176981.P6976193817335462170.a]

end A143608

/-! ## A143608.P17902048820197208021

`A077446(n+1)%A084068(n+1)`
-/

namespace A143608.P17902048820197208021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A077446 (n + 1)) (A084068 (n + 1))

end

end A143608.P17902048820197208021

namespace A143608

/-- `A077446(n+1)%A084068(n+1)` -/
def P17902048820197208021.Spec : Prop :=
  ∀ n, P17902048820197208021.a n = A143608 n

end A143608

/-! ## A143608.P18221767920705662051

`A006451(n+1)-(A124124(n+1)+A000129(n+1))`
-/

namespace A143608.P18221767920705662051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 (n + 1) - (A124124 (n + 1) + A000129 (n + 1))

end

end A143608.P18221767920705662051

namespace A143608

/-- `A006451(n+1)-(A124124(n+1)+A000129(n+1))` -/
def P18221767920705662051.Spec : Prop :=
  ∀ n, P18221767920705662051.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18221767920705662051.correct : P18221767920705662051.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P18221767920705662051.a, A143608.P14849968275609373896.a] [A000129, A000129.P3563729298025900801.a, A006451, A006451.P9202226410721621247.a, A124124, A124124.P2045263938805169186.a]

end A143608

/-! ## A143608.P10531542131418309301

`A084068(n+1)+A084068(n+1)-A143609(n+1)`
-/

namespace A143608.P10531542131418309301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) + A084068 (n + 1) - A143609 (n + 1)

end

end A143608.P10531542131418309301

namespace A143608

/-- `A084068(n+1)+A084068(n+1)-A143609(n+1)` -/
def P10531542131418309301.Spec : Prop :=
  ∀ n, P10531542131418309301.a n = A143608 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10531542131418309301.correct : P10531542131418309301.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143608] [A143608.P10531542131418309301.a, A143608.P14849968275609373896.a] [A084068, A084068.P4389367764895456955.a, A143609, A143609.P8190246402705195611.a]

end A143608

/-! ## A143608.P3125361121361003211

`A060995(n+1)/A060546(n)`
-/

namespace A143608.P3125361121361003211
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060995 (n + 1) : ℚ) / (A060546 n : ℚ)

end

end A143608.P3125361121361003211

namespace A143608

/-- `A060995(n+1)/A060546(n)` -/
def P3125361121361003211.Spec : Prop :=
  ∀ n, P3125361121361003211.a n = (A143608 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3125361121361003211.correct : P3125361121361003211.Spec := by
  sequence_tactic Tactics.window7_closers_references [A143608] [A143608.P3125361121361003211.a, A143608.P14849968275609373896.a] [A060546, A060546.P1654444225821562750.a, A060995, A060995.P18033901739238950703.a, A016116, A016116.P661627231399665482.a]

end A143608

/-! ## A143608.P13793616510609137587

`A060995(n+1)/A016116(n+1)`
-/

namespace A143608.P13793616510609137587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060995 (n + 1) : ℚ) / (A016116 (n + 1) : ℚ)

end

end A143608.P13793616510609137587

namespace A143608

/-- `A060995(n+1)/A016116(n+1)` -/
def P13793616510609137587.Spec : Prop :=
  ∀ n, P13793616510609137587.a n = (A143608 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13793616510609137587.correct : P13793616510609137587.Spec := by
  sequence_tactic Tactics.window7_closers_references [A143608] [A143608.P13793616510609137587.a, A143608.P14849968275609373896.a] [A016116, A016116.P661627231399665482.a, A060995, A060995.P18033901739238950703.a]

end A143608

/-! ## A143608.P6877611270916562197

`A062507(A114113(n+2))`
-/

namespace A143608.P6877611270916562197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062507 (A114113 (n + 2)).toNat

end

end A143608.P6877611270916562197

namespace A143608

/-- `A062507(A114113(n+2))` -/
def P6877611270916562197.Spec : Prop :=
  ∀ n, P6877611270916562197.a n = A143608 n

end A143608

/-! ## A143608.P8885089847308352240

`A001652(n)/A079496(n+1)`
-/

namespace A143608.P8885089847308352240
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001652 n : ℚ) / (A079496 (n + 1) : ℚ)

end

end A143608.P8885089847308352240

namespace A143608

/-- `A001652(n)/A079496(n+1)` -/
def P8885089847308352240.Spec : Prop :=
  ∀ n, P8885089847308352240.a n = (A143608 n : ℚ)

end A143608

/-! ## A143608.P1215219106548595734

`(A001542(n)+A001108(n))/A079496(n+1)`
-/

namespace A143608.P1215219106548595734
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001542 n + A001108 n : ℚ) / (A079496 (n + 1) : ℚ)

end

end A143608.P1215219106548595734

namespace A143608

/-- `(A001542(n)+A001108(n))/A079496(n+1)` -/
def P1215219106548595734.Spec : Prop :=
  ∀ n, P1215219106548595734.a n = (A143608 n : ℚ)

end A143608

/-! ## A143608.P15927149113467755104

`A001652(n)/(A216134(n+1)-A216134(n))`
-/

namespace A143608.P15927149113467755104
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001652 n : ℚ) / (A216134 (n + 1) - A216134 n : ℚ)

end

end A143608.P15927149113467755104

namespace A143608

/-- `A001652(n)/(A216134(n+1)-A216134(n))` -/
def P15927149113467755104.Spec : Prop :=
  ∀ n, P15927149113467755104.a n = (A143608 n : ℚ)

end A143608

/-!
# A143609: Numerators of the upper principal and intermediate convergents to 2^(1/2).

The programs for A143609, the canonical program `A143609.P8190246402705195611` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143609 has offset 1).

The definition of A143609 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143609.P7042740457533514700

`ogf((2+3x-2x^2-x^3)/(1-6x^2+x^4))`
-/

namespace A143609.P7042740457533514700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 3, -2, -1] [1, 0, -6, 0, 1] n

end

end A143609.P7042740457533514700

namespace A143609

/-- `ogf((2+3x-2x^2-x^3)/(1-6x^2+x^4))` -/
def P7042740457533514700.Spec : Prop :=
  ∀ n, P7042740457533514700.a n = A143609 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P7042740457533514700.correct : P7042740457533514700.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143609, Nat.add_sub_cancel, A143609.P7042740457533514700.a, A143609.P8190246402705195611.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143609

/-! ## A143609.P8190246402705195611

`6*a(n-2)-a(n-4)` with `a(0)=2, a(1)=3, a(2)=10, a(3)=17`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143609

/-- `6*a(n-2)-a(n-4)` -/
def P8190246402705195611.Spec : Prop :=
  ∀ n, P8190246402705195611.a n = A143609 (n + 1)

theorem P8190246402705195611.correct : P8190246402705195611.Spec := by
  intro n
  simp only [A143609, Nat.add_sub_cancel]

end A143609

/-! ## A143609.P64101836995174138

`∑[A001333(or(1, n))]+1`
-/

namespace A143609.P64101836995174138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (Nat.lor 1 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A143609.P64101836995174138

namespace A143609

/-- `∑[A001333(or(1, n))]+1` -/
def P64101836995174138.Spec : Prop :=
  ∀ n, P64101836995174138.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P12111122653760701981

`gcd(2, n)*A079496(n+1)`
-/

namespace A143609.P12111122653760701981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A079496 (n + 1)

end

end A143609.P12111122653760701981

namespace A143609

/-- `gcd(2, n)*A079496(n+1)` -/
def P12111122653760701981.Spec : Prop :=
  ∀ n, P12111122653760701981.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P3387883962337823946

`∑[A002315(floor(n/2))]+1`
-/

namespace A143609.P3387883962337823946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002315 ⌊(n : ℚ) / 2⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A143609.P3387883962337823946

namespace A143609

/-- `∑[A002315(floor(n/2))]+1` -/
def P3387883962337823946.Spec : Prop :=
  ∀ n, P3387883962337823946.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P11540687930887959042

`A097564(record[xor(2, n)+1]+n)`
-/

namespace A143609.P11540687930887959042
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + n)

end

end A143609.P11540687930887959042

namespace A143609

/-- `A097564(record[xor(2, n)+1]+n)` -/
def P11540687930887959042.Spec : Prop :=
  ∀ n, P11540687930887959042.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P13271804589731268089

`A082766(2*n-n%2+3)`
-/

namespace A143609.P13271804589731268089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082766 ((2 * n : ℤ) - ((n % 2 : ℕ) : ℤ) + 3).toNat

end

end A143609.P13271804589731268089

namespace A143609

/-- `A082766(2*n-n%2+3)` -/
def P13271804589731268089.Spec : Prop :=
  ∀ n, P13271804589731268089.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P16756840404919189049

`record[A097564(1+and(-2, abs(1-n)+1))]`
-/

namespace A143609.P16756840404919189049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (1 + Int.land (-2) (|1 - (n : ℤ)| + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143609.P16756840404919189049

namespace A143609

/-- `record[A097564(1+and(-2, abs(1-n)+1))]` -/
def P16756840404919189049.Spec : Prop :=
  ∀ n, P16756840404919189049.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P4040527168338246279

`A119016(A154708(n+1))`
-/

namespace A143609.P4040527168338246279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (A154708 (n + 1)).toNat

end

end A143609.P4040527168338246279

namespace A143609

/-- `A119016(A154708(n+1))` -/
def P4040527168338246279.Spec : Prop :=
  ∀ n, P4040527168338246279.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P8689242095043992218

`A249576(A007310(n+2))`
-/

namespace A143609.P8689242095043992218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249576 (A007310 (n + 2)).toNat

end

end A143609.P8689242095043992218

namespace A143609

/-- `A249576(A007310(n+2))` -/
def P8689242095043992218.Spec : Prop :=
  ∀ n, P8689242095043992218.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P18088214813345126642

`A077241(n)+A006452(n)`
-/

namespace A143609.P18088214813345126642
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077241 n + A006452 n

end

end A143609.P18088214813345126642

namespace A143609

/-- `A077241(n)+A006452(n)` -/
def P18088214813345126642.Spec : Prop :=
  ∀ n, P18088214813345126642.a n = A143609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18088214813345126642.correct : P18088214813345126642.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143609] [A143609.P18088214813345126642.a, A143609.P8190246402705195611.a] [A006452, A006452.P10442096349668342578.a, A077241, A077241.P9167837334375106320.a]

end A143609

/-! ## A143609.P12476163136607754433

`A117719(n)+A041011(n)`
-/

namespace A143609.P12476163136607754433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117719 n + A041011 n

end

end A143609.P12476163136607754433

namespace A143609

/-- `A117719(n)+A041011(n)` -/
def P12476163136607754433.Spec : Prop :=
  ∀ n, P12476163136607754433.a n = A143609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12476163136607754433.correct : P12476163136607754433.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143609] [A143609.P12476163136607754433.a, A143609.P8190246402705195611.a] [A041011, A041011.P18331514441097382032.a, A117719, A117719.P11140686744471862090.a]

end A143609

/-! ## A143609.P405459254991096500

`∑[A001333(A109613(n))]+1`
-/

namespace A143609.P405459254991096500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 (A109613 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A143609.P405459254991096500

namespace A143609

/-- `∑[A001333(A109613(n))]+1` -/
def P405459254991096500.Spec : Prop :=
  ∀ n, P405459254991096500.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P18297983256587885937

`A084068(n+1)+A079496(n)`
-/

namespace A143609.P18297983256587885937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084068 (n + 1) + A079496 n

end

end A143609.P18297983256587885937

namespace A143609

/-- `A084068(n+1)+A079496(n)` -/
def P18297983256587885937.Spec : Prop :=
  ∀ n, P18297983256587885937.a n = A143609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18297983256587885937.correct : P18297983256587885937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143609] [A143609.P18297983256587885937.a, A143609.P8190246402705195611.a] [A079496, A079496.P13642259077477733113.a, A084068, A084068.P4389367764895456955.a]

end A143609

/-! ## A143609.P15235902366303017698

`A000129(A109613(n))+A000129(n+1)`
-/

namespace A143609.P15235902366303017698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (A109613 n).toNat + A000129 (n + 1)

end

end A143609.P15235902366303017698

namespace A143609

/-- `A000129(A109613(n))+A000129(n+1)` -/
def P15235902366303017698.Spec : Prop :=
  ∀ n, P15235902366303017698.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P2738300666765773025

`A143608(n)+A079496(n)+A079496(n)`
-/

namespace A143609.P2738300666765773025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143608 n + A079496 n + A079496 n

end

end A143609.P2738300666765773025

namespace A143609

/-- `A143608(n)+A079496(n)+A079496(n)` -/
def P2738300666765773025.Spec : Prop :=
  ∀ n, P2738300666765773025.a n = A143609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2738300666765773025.correct : P2738300666765773025.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143609] [A143609.P2738300666765773025.a, A143609.P8190246402705195611.a] [A079496, A079496.P13642259077477733113.a, A143608, A143608.P14849968275609373896.a]

end A143609

/-! ## A143609.P14424953486941839314

`lcm(4, a(n-1))-a(n-2)` with `a(0)=2, a(1)=3`
-/

namespace A143609.P14424953486941839314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 3] fun n a =>
  (Int.lcm 4 (a (n - 1)) : ℤ) - a (n - 2)

end

end A143609.P14424953486941839314

namespace A143609

/-- `lcm(4, a(n-1))-a(n-2)` -/
def P14424953486941839314.Spec : Prop :=
  ∀ n, P14424953486941839314.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P14261672189973322475

`Δ[A006451(n)]`
-/

namespace A143609.P14261672189973322475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006451 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143609.P14261672189973322475

namespace A143609

/-- `Δ[A006451(n)]` -/
def P14261672189973322475.Spec : Prop :=
  ∀ n, P14261672189973322475.a n = A143609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14261672189973322475.correct : P14261672189973322475.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143609] [A143609.P14261672189973322475.f1, A143609.P14261672189973322475.a, A143609.P8190246402705195611.a] [A006451, A006451.P9202226410721621247.a]

end A143609

/-! ## A143609.P15905860735375348668

`record[A249577(n)]`
-/

namespace A143609.P15905860735375348668
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249577 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143609.P15905860735375348668

namespace A143609

/-- `record[A249577(n)]` -/
def P15905860735375348668.Spec : Prop :=
  ∀ n, P15905860735375348668.a n = A143609 (n + 1)

end A143609

/-! ## A143609.P2069821744622312239

`Δ[A364319(n+1)]`
-/

namespace A143609.P2069821744622312239
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364319 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143609.P2069821744622312239

namespace A143609

/-- `Δ[A364319(n+1)]` -/
def P2069821744622312239.Spec : Prop :=
  ∀ n, P2069821744622312239.a n = A143609 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2069821744622312239.correct : P2069821744622312239.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143609] [A143609.P2069821744622312239.f1, A143609.P2069821744622312239.a, A143609.P8190246402705195611.a] [A364319, A364319.P2477563347350556282.a]

end A143609

/-!
# A143610: Numbers of the form p^2 * q^3, where p,q are distinct primes.

The programs for A143610, there is no canonical definition to state claims against.
-/

/-! ## A143610.P12155409433814010741

`∩[A216417(n+1), A272191(n+1)]`
-/

namespace A143610.P12155409433814010741
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P12155409433814010741

/-! ## A143610.P10381115829280418042

`∩[A216417(n+1), A375073(n+1)]`
-/

namespace A143610.P10381115829280418042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P10381115829280418042

/-! ## A143610.P2768302541593961524

`∩[A272191(n+1), A375073(n+1)]`
-/

namespace A143610.P2768302541593961524
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P2768302541593961524

/-! ## A143610.P10202323577407200173

`∩[A272191(n+1), A375143(n+1)]`
-/

namespace A143610.P10202323577407200173
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375143 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P10202323577407200173

/-! ## A143610.P10858444153212699947

`∩[A216417(n+1), A355462(n+1)]`
-/

namespace A143610.P10858444153212699947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P10858444153212699947

/-! ## A143610.P12928897877413724165

`∩[A272191(n+1), A355462(n+1)]`
-/

namespace A143610.P12928897877413724165
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P12928897877413724165

/-! ## A143610.P3974318784458606084

`∩[A355462(n+1), A375073(n+1)]`
-/

namespace A143610.P3974318784458606084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355462 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375073 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P3974318784458606084

/-! ## A143610.P11611029268115523927

`∩[A272191(n+1), A377820(n+1)]`
-/

namespace A143610.P11611029268115523927
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377820 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P11611029268115523927

/-! ## A143610.P348522976031104475

`∩[A272191(n+1), A370786(n+1)]`
-/

namespace A143610.P348522976031104475
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370786 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P348522976031104475

/-! ## A143610.P9301321799531544182

`∩[A272191(n+1), A376171(n+1)]`
-/

namespace A143610.P9301321799531544182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376171 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P9301321799531544182

/-! ## A143610.P12692727017779323733

`∩[A390539(n+1), A272191(n+1)]`
-/

namespace A143610.P12692727017779323733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390539 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P12692727017779323733

/-! ## A143610.P1698911313204255863

`∩[A052486(n+1), A216417(n+1)]`
-/

namespace A143610.P1698911313204255863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P1698911313204255863

/-! ## A143610.P5785555508873049263

`∩[A052486(n+1), A272191(n+1)]`
-/

namespace A143610.P5785555508873049263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052486 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P5785555508873049263

/-! ## A143610.P4523764827401105164

`∩[A102834(n+1), A272191(n+1)]`
-/

namespace A143610.P4523764827401105164
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102834 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P4523764827401105164

/-! ## A143610.P13869634075676556511

`∩[A216417(n+1), A338325(n+1)]`
-/

namespace A143610.P13869634075676556511
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P13869634075676556511

/-! ## A143610.P9935987333775274271

`∩[A272191(n+1), A338325(n+1)]`
-/

namespace A143610.P9935987333775274271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338325 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P9935987333775274271

/-! ## A143610.P3528672447608341690

`∩[A216417(n+1), A216426(n+1)]`
-/

namespace A143610.P3528672447608341690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216426 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P3528672447608341690

/-! ## A143610.P8885686955464665509

`∩[A056166(n+1), A272191(n+1)]`
-/

namespace A143610.P8885686955464665509
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056166 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P8885686955464665509

/-! ## A143610.P13285738417904261079

`∩[A216417(n+1), A359280(n+1)]`
-/

namespace A143610.P13285738417904261079
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216417 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P13285738417904261079

/-! ## A143610.P10286988369165550319

`∩[A272191(n+1), A359280(n+1)]`
-/

namespace A143610.P10286988369165550319
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359280 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A143610.P10286988369165550319

/-!
# A143611: Expansion of x/((1-x)^2(1+x-x^3-x^4-x^5-x^6-x^7+x^9+x^10)).

The programs for A143611, the canonical program `A143611.P8180141663135370054` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143611 has offset 1).

The definition of A143611 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-x-x^2+x^4+x^8-x^10-x^11+x^12))` (program `A143611.P8180141663135370054`, by `A143611.P8180141663135370054.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143611.P8180141663135370054

`ogf(1/(1-x-x^2+x^4+x^8-x^10-x^11+x^12))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143611

/-- `ogf(1/(1-x-x^2+x^4+x^8-x^10-x^11+x^12))` -/
def P8180141663135370054.Spec : Prop :=
  ∀ n, P8180141663135370054.a n = A143611 (n + 1)

theorem P8180141663135370054.correct : P8180141663135370054.Spec := by
  intro n
  simp only [A143611, Nat.add_sub_cancel]

end A143611

/-! ## A143611.P16023667259481309949

`∑[∑[A029826(n)]]`
-/

namespace A143611.P16023667259481309949
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029826 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143611.P16023667259481309949

namespace A143611

/-- `∑[∑[A029826(n)]]` -/
def P16023667259481309949.Spec : Prop :=
  ∀ n, P16023667259481309949.a n = A143611 (n + 1)

end A143611

/-! ## A143611.P15283390351035497942

`∑[A125950(n+10)-1]`
-/

namespace A143611.P15283390351035497942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125950 (n + 10) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143611.P15283390351035497942

namespace A143611

/-- `∑[A125950(n+10)-1]` -/
def P15283390351035497942.Spec : Prop :=
  ∀ n, P15283390351035497942.a n = A143611 (n + 1)

end A143611

/-! ## A143611.P2780890515978968392

`∑[A023443(A125950(n+10))]`
-/

namespace A143611.P2780890515978968392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A125950 (n + 10)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143611.P2780890515978968392

namespace A143611

/-- `∑[A023443(A125950(n+10))]` -/
def P2780890515978968392.Spec : Prop :=
  ∀ n, P2780890515978968392.a n = A143611 (n + 1)

end A143611

/-!
# A143613: Triangle read by rows: A051731 * A127368.

The programs for A143613, there is no canonical definition to state claims against.
-/

/-! ## A143613.P3780656745939620086

`(col(n)+1)*A127371(n+1)`
-/

namespace A143613.P3780656745939620086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A127371 (n + 1)

end

end A143613.P3780656745939620086

/-! ## A143613.P8756737829695541828

`A127371(1+n)*A128227(n)`
-/

namespace A143613.P8756737829695541828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127371 (1 + n) * A128227 n

end

end A143613.P8756737829695541828

/-! ## A143613.P2617186867098291471

`A127371(1+n)*A193738(n)`
-/

namespace A143613.P2617186867098291471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127371 (1 + n) * A193738 n

end

end A143613.P2617186867098291471

/-! ## A143613.P4896892984783810516

`A002260(1+n)*A127371(n+1)`
-/

namespace A143613.P4896892984783810516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (1 + n) * A127371 (n + 1)

end

end A143613.P4896892984783810516

/-! ## A143613.P17530745741014286210

`A080511(n+1)*A127371(n+1)`
-/

namespace A143613.P17530745741014286210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080511 (n + 1) * A127371 (n + 1)

end

end A143613.P17530745741014286210

/-! ## A143613.P3253296056569461857

`A080818(n+1)*A127371(n+1)`
-/

namespace A143613.P3253296056569461857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080818 (n + 1) * A127371 (n + 1)

end

end A143613.P3253296056569461857

/-! ## A143613.P12479998026017156157

`A127371(n+1)*A128077(n+1)`
-/

namespace A143613.P12479998026017156157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127371 (n + 1) * A128077 (n + 1)

end

end A143613.P12479998026017156157

/-! ## A143613.P15562267384014447518

`A002260(n+1)/A002024(n+1)*A127447(n+1)`
-/

namespace A143613.P15562267384014447518
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002260 (n + 1) : ℚ) / (A002024 (n + 1) : ℚ) * (A127447 (n + 1) : ℚ)

end

end A143613.P15562267384014447518

/-! ## A143613.P14507050323981991714

`A081517(n+1)*A127371(n+1)`
-/

namespace A143613.P14507050323981991714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081517 (n + 1) * A127371 (n + 1)

end

end A143613.P14507050323981991714

/-! ## A143613.P171958065781868500

`A080508(n+1)*A127371(n+1)`
-/

namespace A143613.P171958065781868500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080508 (n + 1) * A127371 (n + 1)

end

end A143613.P171958065781868500

/-!
# A143614: Triangle read by rows: A054521 * A051731 as infinite lower triangular matrices.

The programs for A143614, there is no canonical definition to state claims against.
-/

/-! ## A143614.P7934439542808945508

`A127476(1+n)/A054526(n+1)`
-/

namespace A143614.P7934439542808945508
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (1 + n) : ℚ) / (A054526 (n + 1) : ℚ)

end

end A143614.P7934439542808945508

/-! ## A143614.P14356237620503562448

`A127476(n+1)/A181538(n+1)`
-/

namespace A143614.P14356237620503562448
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (n + 1) : ℚ) / (A181538 (n + 1) : ℚ)

end

end A143614.P14356237620503562448

/-! ## A143614.P7207944730860518583

`A127476(1+n)/A000010(A193738(n))`
-/

namespace A143614.P7207944730860518583
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (1 + n) : ℚ) / (A000010 (A193738 n).toNat : ℚ)

end

end A143614.P7207944730860518583

/-! ## A143614.P5197485808011909522

`A127476(n+1)/A000010(A002260(n+1))`
-/

namespace A143614.P5197485808011909522
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (n + 1) : ℚ) / (A000010 (A002260 (n + 1)).toNat : ℚ)

end

end A143614.P5197485808011909522

/-! ## A143614.P5916894174132937886

`A127476(n+1)/A000010(A080511(n+1))`
-/

namespace A143614.P5916894174132937886
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (n + 1) : ℚ) / (A000010 (A080511 (n + 1)).toNat : ℚ)

end

end A143614.P5916894174132937886

/-! ## A143614.P7367015382493724860

`A127476(n+1)/A000010(A134868(n+1))`
-/

namespace A143614.P7367015382493724860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (n + 1) : ℚ) / (A000010 (A134868 (n + 1)).toNat : ℚ)

end

end A143614.P7367015382493724860

/-! ## A143614.P13881299621026545130

`A127476(n+1)/A000010(A164306(n+1))`
-/

namespace A143614.P13881299621026545130
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (n + 1) : ℚ) / (A000010 (A164306 (n + 1)).toNat : ℚ)

end

end A143614.P13881299621026545130

/-! ## A143614.P11592351307530137075

`A127476(n+1)/A000010(A226314(n+1))`
-/

namespace A143614.P11592351307530137075
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127476 (n + 1) : ℚ) / (A000010 (A226314 (n + 1)).toNat : ℚ)

end

end A143614.P11592351307530137075

/-!
# A143615: Triangle A054521 * A000005 as a vector.

The programs for A143615, there is no canonical definition to state claims against.
-/

/-! ## A143615.P6921789521083615155

`∑[∏{e}[n+1, #+1]]-A211932(n+1)`
-/

namespace A143615.P6921789521083615155
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - A211932 (n + 1)

end

end A143615.P6921789521083615155

/-! ## A143615.P15935377889450136314

`A006218(1+n)-A211932(n+1)`
-/

namespace A143615.P15935377889450136314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 (1 + n) - A211932 (n + 1)

end

end A143615.P15935377889450136314

/-! ## A143615.P8430554418002667043

`∑[A000005(n+1)]-A211932(n+1)`
-/

namespace A143615.P8430554418002667043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211932 (n + 1)

end

end A143615.P8430554418002667043

/-! ## A143615.P10619415090458140895

`∑[A179941(n+1)]-A211932(n+1)`
-/

namespace A143615.P10619415090458140895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179941 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211932 (n + 1)

end

end A143615.P10619415090458140895

/-! ## A143615.P8158938559578395736

`∑[A179942(n+1)]-A211932(n+1)`
-/

namespace A143615.P8158938559578395736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179942 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211932 (n + 1)

end

end A143615.P8158938559578395736

/-! ## A143615.P18261586818196783803

`∑[sqrt(A035116(n+1))]-A211932(n+1)`
-/

namespace A143615.P18261586818196783803
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A035116 (n + 1) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A211932 (n + 1) : ℝ)

end

end A143615.P18261586818196783803

/-! ## A143615.P6492866327252997555

`∑[A320111(2*(n+1))]-A211932(n+1)`
-/

namespace A143615.P6492866327252997555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211932 (n + 1)

end

end A143615.P6492866327252997555

/-! ## A143615.P14848463734725313552

`∑[∑{d}[n+1, A020639(2*#)]/2]-A211932(n+1)`
-/

namespace A143615.P14848463734725313552
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ d ∈ Nat.divisors (f2 n), A020639 (2 * d) : ℤ) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - (A211932 (n + 1) : ℚ)

end

end A143615.P14848463734725313552

/-! ## A143615.P17181699549605462630

`∑[∑{d}[n+1, 1-A000010(#)]+n+1]-A211932(n+1)`
-/

namespace A143615.P17181699549605462630
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (1 - A000010 d) + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211932 (n + 1)

end

end A143615.P17181699549605462630

/-! ## A143615.P14718752402501643640

`∑[∑{d}[n+1, 1-#]+A000203(n+1)]-A211932(n+1)`
-/

namespace A143615.P14718752402501643640
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), (1 - (d : ℤ)) + A000203 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A211932 (n + 1)

end

end A143615.P14718752402501643640

/-!
# A143616: Record values in A010371.

The programs for A143616, the canonical program `A143616.P9147167077468989061` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143616 has offset 1).

The definition of A143616 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143616.P9147167077468989061

`round(sqrt((n+7)²-10))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143616

/-- `round(sqrt((n+7)²-10))` -/
def P9147167077468989061.Spec : Prop :=
  ∀ n, P9147167077468989061.a n = A143616 (n + 1)

theorem P9147167077468989061.correct : P9147167077468989061.Spec := by
  intro n
  simp only [A143616, Nat.add_sub_cancel]

end A143616

/-!
# A143617: Where record values occur in A010371.

The programs for A143617, the canonical program `A143617.P1999839299975991933` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143617 has offset 1).

The definition of A143617 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143617.P1999839299975991933

`ogf((8x+2x^2+8x^3+2x^4+8x^5+40x^6+20x^7-60x^8+60x^9-68x^10-12x^11)/(1-x-10x^7+10x^8))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143617

/-- `ogf((8x+2x^2+8x^3+2x^4+8x^5+40x^6+20x^7-60x^8+60x^9-68x^10-12x^11)/(1-x-10x^7+10x^8))` -/
def P1999839299975991933.Spec : Prop :=
  ∀ n, P1999839299975991933.a n = A143617 (n + 1)

theorem P1999839299975991933.correct : P1999839299975991933.Spec := by
  intro n
  simp only [A143617, Nat.add_sub_cancel]

end A143617

/-! ## A143617.P9235608591193073475

`A216261(A143616(n+1))`
-/

namespace A143617.P9235608591193073475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216261 (A143616 (n + 1)).toNat

end

end A143617.P9235608591193073475

namespace A143617

/-- `A216261(A143616(n+1))` -/
def P9235608591193073475.Spec : Prop :=
  ∀ n, P9235608591193073475.a n = A143617 (n + 1)

end A143617

/-! ## A143617.P15940340313323076623

`A038619(3+n)*A057427(n)`
-/

namespace A143617.P15940340313323076623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038619 (3 + n) * A057427 n

end

end A143617.P15940340313323076623

namespace A143617

/-- `A038619(3+n)*A057427(n)` -/
def P15940340313323076623.Spec : Prop :=
  ∀ n, P15940340313323076623.a n = A143617 (n + 1)

end A143617

/-! ## A143617.P2562993662370249332

`lcm(A038619(n+3), A062157(n))`
-/

namespace A143617.P2562993662370249332
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A038619 (n + 3)) (A062157 n)

end

end A143617.P2562993662370249332

namespace A143617

/-- `lcm(A038619(n+3), A062157(n))` -/
def P2562993662370249332.Spec : Prop :=
  ∀ n, (P2562993662370249332.a n : ℤ) = A143617 (n + 1)

end A143617

/-! ## A143617.P1781537508221387108

`and(A038619(n+3), A057428(n))`
-/

namespace A143617.P1781537508221387108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A038619 (n + 3)) (A057428 n)

end

end A143617.P1781537508221387108

namespace A143617

/-- `and(A038619(n+3), A057428(n))` -/
def P1781537508221387108.Spec : Prop :=
  ∀ n, P1781537508221387108.a n = A143617 (n + 1)

end A143617

/-! ## A143617.P17380432508641103558

`char[A114327(n)+1+n]*A038619(n+3)`
-/

namespace A143617.P17380432508641103558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 n + 1 + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A038619 (n + 3)

end

end A143617.P17380432508641103558

namespace A143617

/-- `char[A114327(n)+1+n]*A038619(n+3)` -/
def P17380432508641103558.Spec : Prop :=
  ∀ n, P17380432508641103558.a n = A143617 (n + 1)

end A143617

/-! ## A143617.P16505938743574289186

`and(A038619(n+3), A086831(A000040(n+1)))`
-/

namespace A143617.P16505938743574289186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A038619 (n + 3)) (A086831 (A000040 (n + 1)).toNat)

end

end A143617.P16505938743574289186

namespace A143617

/-- `and(A038619(n+3), A086831(A000040(n+1)))` -/
def P16505938743574289186.Spec : Prop :=
  ∀ n, P16505938743574289186.a n = A143617 (n + 1)

end A143617

/-! ## A143617.P2549155575104057232

`A038619(n+3)%A033876(n)`
-/

namespace A143617.P2549155575104057232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A038619 (n + 3)) (A033876 n)

end

end A143617.P2549155575104057232

namespace A143617

/-- `A038619(n+3)%A033876(n)` -/
def P2549155575104057232.Spec : Prop :=
  ∀ n, P2549155575104057232.a n = A143617 (n + 1)

end A143617

/-!
# A143618: Decimal expansion of 127/216.

The programs for A143618, the canonical program `A143618.P2559159887696931591` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143618 has offset 0).

The definition of A143618 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A143618.anchor (n : ℕ) : A143618 n = ((127 * 10 ^ (n + 1) / 216 % 10 : ℕ) : ℤ)` in `Proof.A143.A143618`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143618.P2559159887696931591

`a(n-3)` with `a(0)=5, a(1)=8, a(2)=7, a(3)=9, a(4)=6, a(5)=2`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143618

/-- `a(n-3)` -/
def P2559159887696931591.Spec : Prop :=
  ∀ n, (P2559159887696931591.a n : ℤ) = A143618 n

theorem P2559159887696931591.correct : P2559159887696931591.Spec := by
  intro n
  simp only [A143618]

end A143618

/-!
# A143619: Expansion of 1/(1 - x^2 - x^7 - x^12 + x^14) (a Salem polynomial).

The programs for A143619, the canonical program `A143619.P8856621737221212536` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143619 has offset 0).

The definition of A143619 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143619.P8856621737221212536

`ogf(1/(1-x^2-x^7-x^12+x^14))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143619

/-- `ogf(1/(1-x^2-x^7-x^12+x^14))` -/
def P8856621737221212536.Spec : Prop :=
  ∀ n, P8856621737221212536.a n = A143619 n

theorem P8856621737221212536.correct : P8856621737221212536.Spec := by
  intro n
  simp only [A143619]

end A143619

/-! ## A143619.P5623531398730106206

`A206738(n)-A212619(A289192(n+4))`
-/

namespace A143619.P5623531398730106206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206738 n - A212619 (A289192 (n + 4)).toNat

end

end A143619.P5623531398730106206

namespace A143619

/-- `A206738(n)-A212619(A289192(n+4))` -/
def P5623531398730106206.Spec : Prop :=
  ∀ n, P5623531398730106206.a n = A143619 n

end A143619

/-! ## A143619.P8212987324169816036

`A334377(A049715(n+1))`
-/

namespace A143619.P8212987324169816036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334377 (A049715 (n + 1)).toNat

end

end A143619.P8212987324169816036

namespace A143619

/-- `A334377(A049715(n+1))` -/
def P8212987324169816036.Spec : Prop :=
  ∀ n, P8212987324169816036.a n = A143619 n

end A143619

/-! ## A143619.P5582906276109855171

`A317241(A042531(n))`
-/

namespace A143619.P5582906276109855171
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317241 (A042531 n).toNat

end

end A143619.P5582906276109855171

namespace A143619

/-- `A317241(A042531(n))` -/
def P5582906276109855171.Spec : Prop :=
  ∀ n, P5582906276109855171.a n = A143619 n

end A143619

/-!
# A143620: Triangle read by rows, square of A054521, 1<=k<=n.

The programs for A143620, there is no canonical definition to state claims against.
-/

/-! ## A143620.P13526771242936679714

`ceil(A238707(n)/A333685(n))`
-/

namespace A143620.P13526771242936679714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A238707 n : ℚ) / (A333685 n : ℚ)⌉

end

end A143620.P13526771242936679714

/-! ## A143620.P342731126628332764

`ceil(A238707(n)/A103574(n+1))`
-/

namespace A143620.P342731126628332764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A238707 n : ℚ) / (A103574 (n + 1) : ℚ)⌉

end

end A143620.P342731126628332764

/-! ## A143620.P14842143193647697320

`ceil(A238707(n)/A297540(A074625(n+1)))`
-/

namespace A143620.P14842143193647697320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A238707 n : ℚ) / (A297540 (A074625 (n + 1)).toNat : ℚ)⌉

end

end A143620.P14842143193647697320

/-! ## A143620.P6028416365062519524

`A238707(n*A322281(A322280(n)))`
-/

namespace A143620.P6028416365062519524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238707 ((n : ℤ) * A322281 (A322280 n).toNat).toNat

end

end A143620.P6028416365062519524

/-! ## A143620.P15617698381821218539

`A238707(n)^A322281(A322280(n))`
-/

namespace A143620.P15617698381821218539
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A238707 n : ℚ) ^ (A322281 (A322280 n).toNat : ℤ)

end

end A143620.P15617698381821218539

/-!
# A143621: a(n) = (-1)^binomial(n,4): Periodic sequence 1,1,1,1,-1,-1,-1,-1,... .

The programs for A143621, the canonical program `A143621.P12119797298665009394` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143621 has offset 0).

The definition of A143621 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(-1)^C(n, 4)` (program `A143621.P12119797298665009394`, by `A143621.P12119797298665009394.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143621.P12119797298665009394

`(-1)^C(n, 4)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143621

/-- `(-1)^C(n, 4)` -/
def P12119797298665009394.Spec : Prop :=
  ∀ n, P12119797298665009394.a n = A143621 n

theorem P12119797298665009394.correct : P12119797298665009394.Spec := by
  intro n
  simp only [A143621]

end A143621

/-!
# A143622: a(n) = (-1)^binomial(n,8): Periodic sequence 1,1,1,1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1,... .

The programs for A143622, the canonical program `A143622.P11102468292862419588` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143622 has offset 0).

The definition of A143622 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143622.P11102468292862419588

`(-1)^floor(n/8)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143622

/-- `(-1)^floor(n/8)` -/
def P11102468292862419588.Spec : Prop :=
  ∀ n, P11102468292862419588.a n = (A143622 n : ℚ)

end A143622

/-!
# A143628: Define E(n) = Sum_{k >= 0} (-1)^floor(k/3)*k^n/k! for n = 0,1,2,... . Then E(n) is an integral linear combination of E(0), E(1) and E(2). This sequence lists the coefficients of E(0).

The programs for A143628, there is no canonical definition to state claims against.
-/

/-! ## A143628.P2826534869545973016

`A143629(n)+A000587(n)`
-/

namespace A143628.P2826534869545973016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143629 n + A000587 n

end

end A143628.P2826534869545973016

/-! ## A143628.P8033259422583915461

`A293051(∑[n]+n)+A143629(n)`
-/

namespace A143628.P8033259422583915461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293051 (∑ j ∈ Finset.range (n + 1), f1 j + n) + A143629 n

end

end A143628.P8033259422583915461

/-! ## A143628.P11747891618382372576

`A292861(∑[n+2]-1)+A143629(n)`
-/

namespace A143628.P11747891618382372576
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292861 (∑ j ∈ Finset.range (n + 1), f1 j - 1) + A143629 n

end

end A143628.P11747891618382372576

/-! ## A143628.P13918531651635537937

`A293015(A000096(n))+A143629(n)`
-/

namespace A143628.P13918531651635537937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293015 (A000096 n).toNat + A143629 n

end

end A143628.P13918531651635537937

/-! ## A143628.P10057837582601782408

`A024430(n)+A143629(n)-A024429(n)`
-/

namespace A143628.P10057837582601782408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024430 n + (A143629 n - A024429 n)

end

end A143628.P10057837582601782408

/-!
# A143629: Define E(n) = Sum_{k>=0} (-1)^floor(k/3)*k^n/k! for n = 0,1,2,... . Then E(n) is an integral linear combination of E(0), E(1) and E(2). This sequence lists the coefficients of E(1).

The programs for A143629, there is no canonical definition to state claims against.
-/

/-! ## A143629.P10191321614247960700

`A143628(n)-A000587(n)`
-/

namespace A143629.P10191321614247960700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143628 n - A000587 n

end

end A143629.P10191321614247960700

/-! ## A143629.P14586720347912891997

`A143631(n)-A143630(n)`
-/

namespace A143629.P14586720347912891997
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143631 n - A143630 n

end

end A143629.P14586720347912891997

/-! ## A143629.P12522006148622820791

`A143628(n)-A213953(∑[n])`
-/

namespace A143629.P12522006148622820791
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143628 n - A213953 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143629.P12522006148622820791

/-! ## A143629.P15102614150676539059

`A143628(n)-A247108(∑[n])`
-/

namespace A143629.P15102614150676539059
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143628 n - A247108 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143629.P15102614150676539059

/-! ## A143629.P912420509147913918

`A143628(n)-A293051(∑[n]+n)`
-/

namespace A143629.P912420509147913918
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143628 n - A293051 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A143629.P912420509147913918

/-!
# A143630: Define E(n) = Sum_{k >= 0} (-1)^floor(k/3)*k^n/k! for n = 0,1,2,.... Then E(n) is an integral linear combination of E(0), E(1) and E(2). This sequence lists the coefficients of E(2).

The programs for A143630, there is no canonical definition to state claims against.
-/

/-! ## A143630.P9651374286194993521

`A000587(n)+A143631(n)-A143628(n)`
-/

namespace A143630.P9651374286194993521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000587 n + (A143631 n - A143628 n)

end

end A143630.P9651374286194993521

/-! ## A143630.P2868602947766095611

`A143631(n)-(A143628(n)-A293051(∑[n]+n))`
-/

namespace A143630.P2868602947766095611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143631 n - (A143628 n - A293051 (∑ j ∈ Finset.range (n + 1), f1 j + n))

end

end A143630.P2868602947766095611

/-! ## A143630.P17573815669925158018

`A143631(n)-(A143628(n)-A293015(∑[n]+n))`
-/

namespace A143630.P17573815669925158018
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143631 n - (A143628 n - A293015 (∑ j ∈ Finset.range (n + 1), f1 j + n))

end

end A143630.P17573815669925158018

/-! ## A143630.P9183812794407171262

`A143631(n)-(A143628(n)-A247108(∑[n]))`
-/

namespace A143630.P9183812794407171262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143631 n - (A143628 n - A247108 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A143630.P9183812794407171262

/-! ## A143630.P6529537615749033490

`A143631(n)-A143629(n)`
-/

namespace A143630.P6529537615749033490
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143631 n - A143629 n

end

end A143630.P6529537615749033490

/-!
# A143631: Let A(0) = 1, B(0) = 0 and C(0) = 0. Let A(n+1) = - Sum_{k = 0..n} binomial(n,k)*C(k), B(n+1) = Sum_{k = 0..n} binomial(n,k)*A(k) and C(n+1) = Sum_{k = 0..n} binomial(n,k)*B(k). This entry gives the sequence B(n).

The programs for A143631, there is no canonical definition to state claims against.
-/

/-! ## A143631.P3216220578598964731

`A143629(n)+A143630(n)`
-/

namespace A143631.P3216220578598964731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143629 n + A143630 n

end

end A143631.P3216220578598964731

/-! ## A143631.P10915217610513231758

`A143628(n)+A143630(n)-A000587(n)`
-/

namespace A143631.P10915217610513231758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143628 n + (A143630 n - A000587 n)

end

end A143631.P10915217610513231758

/-! ## A143631.P12428325387619412693

`A143630(n)+A143628(n)-A293051(∑[n]+n)`
-/

namespace A143631.P12428325387619412693
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143630 n + (A143628 n - A293051 (∑ j ∈ Finset.range (n + 1), f1 j + n))

end

end A143631.P12428325387619412693

/-! ## A143631.P13410995198282628817

`A143628(n)+A143630(n)-A293015(A000096(n))`
-/

namespace A143631.P13410995198282628817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143628 n + (A143630 n - A293015 (A000096 n).toNat)

end

end A143631.P13410995198282628817

/-! ## A143631.P9447359008133760768

`A143630(n)+A143628(n)-A247108(∑[n])`
-/

namespace A143631.P9447359008133760768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143630 n + (A143628 n - A247108 (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A143631.P9447359008133760768

/-!
# A143633: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^2-1)/2)).

The programs for A143633, there is no canonical definition to state claims against.
-/

/-! ## A143633.P2003899073082998333

`A143632(∑[3+n])`
-/

namespace A143633.P2003899073082998333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143633.P2003899073082998333

/-!
# A143634: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^3-1)/3)).

The programs for A143634, there is no canonical definition to state claims against.
-/

/-! ## A143634.P2129322637141983772

`A143632(∑[n+3]+n+3)`
-/

namespace A143634.P2129322637141983772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A143634.P2129322637141983772

/-!
# A143635: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^4-1)/4)).

The programs for A143635, there is no canonical definition to state claims against.
-/

/-! ## A143635.P5304334088220544111

`A143632(A052905(n+2))`
-/

namespace A143635.P5304334088220544111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (A052905 (n + 2)).toNat

end

end A143635.P5304334088220544111

/-!
# A143636: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^5-1)/5)).

The programs for A143636, there is no canonical definition to state claims against.
-/

/-! ## A143636.P12196926906532320011

`A143632(A055999(n+3))`
-/

namespace A143636.P12196926906532320011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (A055999 (n + 3)).toNat

end

end A143636.P12196926906532320011

/-!
# A143637: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^6-1)/6)).

The programs for A143637, there is no canonical definition to state claims against.
-/

/-! ## A143637.P10385237631241632336

`A143632(eq[6, A025581(n)])`
-/

namespace A143637.P10385237631241632336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A143637.P10385237631241632336

/-!
# A143638: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^7-1)/7)).

The programs for A143638, there is no canonical definition to state claims against.
-/

/-! ## A143638.P8569243455844100546

`A143632(A155212(n+4))`
-/

namespace A143638.P8569243455844100546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (A155212 (n + 4)).toNat

end

end A143638.P8569243455844100546

/-!
# A143639: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^8-1)/8)).

The programs for A143639, there is no canonical definition to state claims against.
-/

/-! ## A143639.P8969335976929057941

`A143632(eq[8, A025581(n)])`
-/

namespace A143639.P8969335976929057941
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A143639.P8969335976929057941

/-!
# A143640: E.g.f. satisfies: A(x) = exp(x*A(((x+1)^9-1)/9)).

The programs for A143640, there is no canonical definition to state claims against.
-/

/-! ## A143640.P3904987146217365923

`A143632(eq[9, A025581(n)])`
-/

namespace A143640.P3904987146217365923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143632 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A143640.P3904987146217365923

/-!
# A143642: Numerators of principal and intermediate convergents to 3^(1/2).

The programs for A143642, the canonical program `A143642.P14548711916889783629` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143642 has offset 1).

The definition of A143642 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143642.P14548711916889783629

`4*a(n-3)-a(n-6)` with `a(0)=1, a(1)=2, a(2)=3, a(3)=5, a(4)=7, a(5)=12`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143642

/-- `4*a(n-3)-a(n-6)` -/
def P14548711916889783629.Spec : Prop :=
  ∀ n, P14548711916889783629.a n = A143642 (n + 1)

theorem P14548711916889783629.correct : P14548711916889783629.Spec := by
  intro n
  simp only [A143642, Nat.add_sub_cancel]

end A143642

/-! ## A143642.P4185043111984930882

`ogf((1+2x+3x^2+x^3-x^4)/(1-4x^3+x^6))`
-/

namespace A143642.P4185043111984930882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 3, 1, -1] [1, 0, 0, -4, 0, 0, 1] n

end

end A143642.P4185043111984930882

namespace A143642

/-- `ogf((1+2x+3x^2+x^3-x^4)/(1-4x^3+x^6))` -/
def P4185043111984930882.Spec : Prop :=
  ∀ n, P4185043111984930882.a n = A143642 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4185043111984930882.correct : P4185043111984930882.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143642, Nat.add_sub_cancel, A143642.P4185043111984930882.a, A143642.P14548711916889783629.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143642

/-! ## A143642.P13543415337158431189

`∑[A002531(n-ceil(n/3))]`
-/

namespace A143642.P13543415337158431189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 ((n : ℤ) - ⌈(n : ℚ) / 3⌉).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143642.P13543415337158431189

namespace A143642

/-- `∑[A002531(n-ceil(n/3))]` -/
def P13543415337158431189.Spec : Prop :=
  ∀ n, P13543415337158431189.a n = A143642 (n + 1)

end A143642

/-! ## A143642.P8374473302166257262

`A254308(n)+A140827(n)`
-/

namespace A143642.P8374473302166257262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254308 n + A140827 n

end

end A143642.P8374473302166257262

namespace A143642

/-- `A254308(n)+A140827(n)` -/
def P8374473302166257262.Spec : Prop :=
  ∀ n, P8374473302166257262.a n = A143642 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8374473302166257262.correct : P8374473302166257262.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143642] [A143642.P8374473302166257262.a, A143642.P14548711916889783629.a] [A140827, A140827.P16115100538548681983.a, A254308, A254308.P9126393352506779727.a]

end A143642

/-! ## A143642.P16232799811340276355

`∪[A001834(n), A259593(n)]`
-/

namespace A143642.P16232799811340276355
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001834 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259593 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143642.P16232799811340276355

namespace A143642

/-- `∪[A001834(n), A259593(n)]` -/
def P16232799811340276355.Spec : Prop :=
  ∀ n, (P16232799811340276355.a n : ℤ) = A143642 (n + 1)

end A143642

/-! ## A143642.P6655088660142085076

`∪[A001075(n), A143643(n+1)]`
-/

namespace A143642.P6655088660142085076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143643 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143642.P6655088660142085076

namespace A143642

/-- `∪[A001075(n), A143643(n+1)]` -/
def P6655088660142085076.Spec : Prop :=
  ∀ n, (P6655088660142085076.a n : ℤ) = A143642 (n + 1)

end A143642

/-! ## A143642.P1755564147270083274

`∪[A143643(n+1), A259593(n)]`
-/

namespace A143642.P1755564147270083274
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143643 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259593 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143642.P1755564147270083274

namespace A143642

/-- `∪[A143643(n+1), A259593(n)]` -/
def P1755564147270083274.Spec : Prop :=
  ∀ n, (P1755564147270083274.a n : ℤ) = A143642 (n + 1)

end A143642

/-! ## A143642.P12167819791520733892

`∑[A002531(floor(2*n/3))%A000051(n)]`
-/

namespace A143642.P12167819791520733892
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002531 ⌊2 * ((n : ℚ) / 3)⌋.toNat) (A000051 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143642.P12167819791520733892

namespace A143642

/-- `∑[A002531(floor(2*n/3))%A000051(n)]` -/
def P12167819791520733892.Spec : Prop :=
  ∀ n, P12167819791520733892.a n = A143642 (n + 1)

end A143642

/-!
# A143643: Numerators of the lower principal convergents and the lower intermediate convergents to 3^(1/2).

The programs for A143643, the canonical program `A143643.P8174844702871081505` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143643 has offset 1).

The definition of A143643 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143643.P12878771495104243176

`ogf((1+3x+x^2)/(1-4x^2+x^4))`
-/

namespace A143643.P12878771495104243176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 1] [1, 0, -4, 0, 1] n

end

end A143643.P12878771495104243176

namespace A143643

/-- `ogf((1+3x+x^2)/(1-4x^2+x^4))` -/
def P12878771495104243176.Spec : Prop :=
  ∀ n, P12878771495104243176.a n = A143643 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12878771495104243176.correct : P12878771495104243176.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143643, Nat.add_sub_cancel, A143643.P12878771495104243176.a, A143643.P8174844702871081505.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143643

/-! ## A143643.P8174844702871081505

`4*a(n-2)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=5, a(3)=12`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143643

/-- `4*a(n-2)-a(n-4)` -/
def P8174844702871081505.Spec : Prop :=
  ∀ n, P8174844702871081505.a n = A143643 (n + 1)

theorem P8174844702871081505.correct : P8174844702871081505.Spec := by
  intro n
  simp only [A143643, Nat.add_sub_cancel]

end A143643

/-! ## A143643.P16752541870095657109

`∑[A001075(ceil(n/2))]`
-/

namespace A143643.P16752541870095657109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 ⌈(n : ℚ) / 2⌉.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143643.P16752541870095657109

namespace A143643

/-- `∑[A001075(ceil(n/2))]` -/
def P16752541870095657109.Spec : Prop :=
  ∀ n, P16752541870095657109.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P12478132364331943220

`∑[A005246(or(1, n+1))]`
-/

namespace A143643.P12478132364331943220
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (Nat.lor 1 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143643.P12478132364331943220

namespace A143643

/-- `∑[A005246(or(1, n+1))]` -/
def P12478132364331943220.Spec : Prop :=
  ∀ n, P12478132364331943220.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P898993026766705153

`∑[A092184(round(n/2))+1]`
-/

namespace A143643.P898993026766705153
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092184 (SequenceMachineLib.roundAway ((n : ℚ) / 2)).toNat + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143643.P898993026766705153

namespace A143643

/-- `∑[A092184(round(n/2))+1]` -/
def P898993026766705153.Spec : Prop :=
  ∀ n, P898993026766705153.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P12085600319023833599

`∑[A002531(∑[2*n%2])]`
-/

namespace A143643.P12085600319023833599
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n % 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002531 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143643.P12085600319023833599

namespace A143643

/-- `∑[A002531(∑[2*n%2])]` -/
def P12085600319023833599.Spec : Prop :=
  ∀ n, P12085600319023833599.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P11976486658945752120

`(Δ[or(1, n)]+1)*A108412(n)`
-/

namespace A143643.P11976486658945752120
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1) * A108412 n

end

end A143643.P11976486658945752120

namespace A143643

/-- `(Δ[or(1, n)]+1)*A108412(n)` -/
def P11976486658945752120.Spec : Prop :=
  ∀ n, P11976486658945752120.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P7915287891172483061

`A143642(2*n+1-floor(n/2))`
-/

namespace A143643.P7915287891172483061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143642 ((2 * n + 1 : ℤ) - ⌊(n : ℚ) / 2⌋).toNat

end

end A143643.P7915287891172483061

namespace A143643

/-- `A143642(2*n+1-floor(n/2))` -/
def P7915287891172483061.Spec : Prop :=
  ∀ n, P7915287891172483061.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P10168700719238893574

`∑[A003500(∑[1-a(n-1)])/2]` with `a(0)=0`
-/

namespace A143643.P10168700719238893574
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003500 (∑ j ∈ Finset.range (n + 1), f2 j).toNat : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143643.P10168700719238893574

namespace A143643

/-- `∑[A003500(∑[1-a(n-1)])/2]` -/
def P10168700719238893574.Spec : Prop :=
  ∀ n, P10168700719238893574.a n = (A143643 (n + 1) : ℚ)

end A143643

/-! ## A143643.P2832817928112056451

`A010684(n)*A108412(n)`
-/

namespace A143643.P2832817928112056451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A108412 n

end

end A143643.P2832817928112056451

namespace A143643

/-- `A010684(n)*A108412(n)` -/
def P2832817928112056451.Spec : Prop :=
  ∀ n, P2832817928112056451.a n = A143643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2832817928112056451.correct : P2832817928112056451.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143643] [A143643.P2832817928112056451.a, A143643.P8174844702871081505.a] [A010684, A010684.P11440423886746696901.a, A108412, A108412.P3507575666877578854.a]

end A143643

/-! ## A143643.P15524617621067929623

`(2-A033999(n))*A108412(n)`
-/

namespace A143643.P15524617621067929623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A033999 n) * A108412 n

end

end A143643.P15524617621067929623

namespace A143643

/-- `(2-A033999(n))*A108412(n)` -/
def P15524617621067929623.Spec : Prop :=
  ∀ n, P15524617621067929623.a n = A143643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15524617621067929623.correct : P15524617621067929623.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143643] [A143643.P15524617621067929623.a, A143643.P8174844702871081505.a] [A033999, A033999.P17703899380244199787.a, A108412, A108412.P3507575666877578854.a]

end A143643

/-! ## A143643.P18303871360704800988

`A259592(n+1)-A005246(n+1)`
-/

namespace A143643.P18303871360704800988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259592 (n + 1) - A005246 (n + 1)

end

end A143643.P18303871360704800988

namespace A143643

/-- `A259592(n+1)-A005246(n+1)` -/
def P18303871360704800988.Spec : Prop :=
  ∀ n, P18303871360704800988.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P15182547253484314201

`A082630(n+2)-A005246(n+2)`
-/

namespace A143643.P15182547253484314201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082630 (n + 2) - A005246 (n + 2)

end

end A143643.P15182547253484314201

namespace A143643

/-- `A082630(n+2)-A005246(n+2)` -/
def P15182547253484314201.Spec : Prop :=
  ∀ n, P15182547253484314201.a n = A143643 (n + 1)

end A143643

/-! ## A143643.P227171860997192443

`A259593(n)+A259593(n)-A083336(n)`
-/

namespace A143643.P227171860997192443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259593 n + (A259593 n - A083336 n)

end

end A143643.P227171860997192443

namespace A143643

/-- `A259593(n)+A259593(n)-A083336(n)` -/
def P227171860997192443.Spec : Prop :=
  ∀ n, P227171860997192443.a n = A143643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P227171860997192443.correct : P227171860997192443.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143643] [A143643.P227171860997192443.a, A143643.P8174844702871081505.a] [A083336, A083336.P17290330661510506022.a, A259593, A259593.P18165950714788455209.a]

end A143643

/-! ## A143643.P12084657877493187667

`A082630(n+1)+A082630(n+1)-A108412(n)`
-/

namespace A143643.P12084657877493187667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082630 (n + 1) + (A082630 (n + 1) - A108412 n)

end

end A143643.P12084657877493187667

namespace A143643

/-- `A082630(n+1)+A082630(n+1)-A108412(n)` -/
def P12084657877493187667.Spec : Prop :=
  ∀ n, P12084657877493187667.a n = A143643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12084657877493187667.correct : P12084657877493187667.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143643] [A143643.P12084657877493187667.a, A143643.P8174844702871081505.a] [A082630, A082630.P364994285593440055.a, A108412, A108412.P3507575666877578854.a]

end A143643

/-! ## A143643.P681564678620188145

`2*A259593(n)-A083336(n)`
-/

namespace A143643.P681564678620188145
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A259593 n - A083336 n

end

end A143643.P681564678620188145

namespace A143643

/-- `2*A259593(n)-A083336(n)` -/
def P681564678620188145.Spec : Prop :=
  ∀ n, P681564678620188145.a n = A143643 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P681564678620188145.correct : P681564678620188145.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143643] [A143643.P681564678620188145.a, A143643.P8174844702871081505.a] [A083336, A083336.P17290330661510506022.a, A259593, A259593.P18165950714788455209.a]

end A143643

/-! ## A143643.P17790961020620107693

`∪[A259593(2*n+1), A259593(2*n+1)-A259593(2*n)]`
-/

namespace A143643.P17790961020620107693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259593 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259593 (2 * n + 1) - A259593 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143643.P17790961020620107693

namespace A143643

/-- `∪[A259593(2*n+1), A259593(2*n+1)-A259593(2*n)]` -/
def P17790961020620107693.Spec : Prop :=
  ∀ n, (P17790961020620107693.a n : ℤ) = A143643 (n + 1)

end A143643

/-! ## A143643.P6814324412316400260

`A102871(n)/A005246(n+1)`
-/

namespace A143643.P6814324412316400260
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A102871 n : ℚ) / (A005246 (n + 1) : ℚ)

end

end A143643.P6814324412316400260

namespace A143643

/-- `A102871(n)/A005246(n+1)` -/
def P6814324412316400260.Spec : Prop :=
  ∀ n, P6814324412316400260.a n = (A143643 (n + 1) : ℚ)

end A143643

/-! ## A143643.P422537296886078225

`gcd(1-A092184(n), ∑[A001075(n)])`
-/

namespace A143643.P422537296886078225
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001075 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 - A092184 n) (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A143643.P422537296886078225

namespace A143643

/-- `gcd(1-A092184(n), ∑[A001075(n)])` -/
def P422537296886078225.Spec : Prop :=
  ∀ n, (P422537296886078225.a n : ℤ) = A143643 (n + 1)

end A143643

/-! ## A143643.P12179245766890312520

`∑[A005246(2*n+1)]/A005246(n+1)`
-/

namespace A143643.P12179245766890312520
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005246 (2 * n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℤ) : ℚ) / (A005246 (n + 1) : ℚ)

end

end A143643.P12179245766890312520

namespace A143643

/-- `∑[A005246(2*n+1)]/A005246(n+1)` -/
def P12179245766890312520.Spec : Prop :=
  ∀ n, P12179245766890312520.a n = (A143643 (n + 1) : ℚ)

end A143643

/-!
# A143644: Expansion of 1/(1 - x^3 - x^4 + x^7 - x^10 - x^11 + x^14) (a Salem polynomial).

The programs for A143644, the canonical program `A143644.P16643034557483972603` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143644 has offset 0).

The definition of A143644 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143644.P16643034557483972603

`ogf(1/(1-x^3-x^4+x^7-x^10-x^11+x^14))`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143644

/-- `ogf(1/(1-x^3-x^4+x^7-x^10-x^11+x^14))` -/
def P16643034557483972603.Spec : Prop :=
  ∀ n, P16643034557483972603.a n = A143644 n

theorem P16643034557483972603.correct : P16643034557483972603.Spec := by
  intro n
  simp only [A143644]

end A143644

/-! ## A143644.P14663232778513326085

`A000194(Δ[A261104(A279890(n))])`
-/

namespace A143644.P14663232778513326085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 (A279890 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (f1 (n + 1) - f1 n).toNat

end

end A143644.P14663232778513326085

namespace A143644

/-- `A000194(Δ[A261104(A279890(n))])` -/
def P14663232778513326085.Spec : Prop :=
  ∀ n, P14663232778513326085.a n = A143644 n

end A143644

/-! ## A143644.P4046864823408382907

`Δ[A056556(Δ[A332274(n)])]`
-/

namespace A143644.P4046864823408382907
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332274 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056556 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143644.P4046864823408382907

namespace A143644

/-- `Δ[A056556(Δ[A332274(n)])]` -/
def P4046864823408382907.Spec : Prop :=
  ∀ n, P4046864823408382907.a n = A143644 n

end A143644

/-! ## A143644.P13915784447850996291

`A008679(eq[A193517(n+1), A353435(n)])`
-/

namespace A143644.P13915784447850996291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193517 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353435 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008679 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A143644.P13915784447850996291

namespace A143644

/-- `A008679(eq[A193517(n+1), A353435(n)])` -/
def P13915784447850996291.Spec : Prop :=
  ∀ n, P13915784447850996291.a n = A143644 n

end A143644

/-! ## A143644.P8893161324300568407

`A029269(eq[A029229(n), A029242(n+2)])`
-/

namespace A143644.P8893161324300568407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029229 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029242 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029269 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A143644.P8893161324300568407

namespace A143644

/-- `A029269(eq[A029229(n), A029242(n+2)])` -/
def P8893161324300568407.Spec : Prop :=
  ∀ n, P8893161324300568407.a n = A143644 n

end A143644

/-!
# A143645: Aliquot sequence starting at 24.

The programs for A143645, the canonical program `A143645.P16129284712906338068` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143645 has offset 0).

The definition of A143645 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143645.P16129284712906338068

`A001065(A028310(a(n-1)))` with `a(0)=24`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A143645

/-- `A001065(A028310(a(n-1)))` -/
def P16129284712906338068.Spec : Prop :=
  ∀ n, P16129284712906338068.a n = A143645 n

theorem P16129284712906338068.correct : P16129284712906338068.Spec := by
  intro n
  simp only [A143645]

end A143645

/-!
# A143646: Catalan transform of the 3-Fibonacci sequence A006190.

The programs for A143646, there is no canonical definition to state claims against.
-/

/-! ## A143646.P11868443472201184555

`A110654(A151122(n))-A124302(n)`
-/

namespace A143646.P11868443472201184555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A151122 n).toNat - A124302 n

end

end A143646.P11868443472201184555

/-! ## A143646.P307900468217811588

`A172267(A151156(n)-A249576(2*n))`
-/

namespace A143646.P307900468217811588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172267 (A151156 n - A249576 (2 * n)).toNat

end

end A143646.P307900468217811588

/-!
# A143647: a(n) = ((5 + sqrt(3))^n + (5 - sqrt(3))^n)/2.

The programs for A143647, the canonical program `A143647.P14834715568352761673` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143647 has offset 0).

The definition of A143647 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143647.P15781605442303976449

`ogf((1-5x)/(1-10x+22x^2))`
-/

namespace A143647.P15781605442303976449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -5] [1, -10, 22] n

end

end A143647.P15781605442303976449

namespace A143647

/-- `ogf((1-5x)/(1-10x+22x^2))` -/
def P15781605442303976449.Spec : Prop :=
  ∀ n, P15781605442303976449.a n = A143647 n

/-- Found by the tactic `generating_function`. -/
theorem P15781605442303976449.correct : P15781605442303976449.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143647, Nat.add_sub_cancel, A143647.P15781605442303976449.a, A143647.P14834715568352761673.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143647

/-! ## A143647.P14834715568352761673

`10*a(n-1)-22*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143647

/-- `10*a(n-1)-22*a(n-2)` -/
def P14834715568352761673.Spec : Prop :=
  ∀ n, P14834715568352761673.a n = A143647 n

theorem P14834715568352761673.correct : P14834715568352761673.Spec := by
  intro n
  simp only [A143647]

end A143647

/-! ## A143647.P2696840301530256461

`∑{#}[n, A098158(C(n+1, 2)+#)*5^(2*#)*3^(n-#)]/5^n`
-/

namespace A143647.P2696840301530256461
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (A098158 (Nat.choose (n + 1) 2 + k) * (5 ^ (2 * k) : ℤ) : ℚ) * (3 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)) / (5 ^ n : ℚ)

end

end A143647.P2696840301530256461

namespace A143647

/-- `∑{#}[n, A098158(C(n+1, 2)+#)*5^(2*#)*3^(n-#)]/5^n` -/
def P2696840301530256461.Spec : Prop :=
  ∀ n, P2696840301530256461.a n = (A143647 n : ℚ)

end A143647

/-! ## A143647.P3077703094870462053

`∑{#}[n, C(n, #)*A083882(#)]`
-/

namespace A143647.P3077703094870462053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A083882 k

end

end A143647.P3077703094870462053

namespace A143647

/-- `∑{#}[n, C(n, #)*A083882(#)]` -/
def P3077703094870462053.Spec : Prop :=
  ∀ n, P3077703094870462053.a n = A143647 n

end A143647

/-! ## A143647.P7819680543644091801

`((sqrt(3)+5)^n+(5-sqrt(3))^n)/2`
-/

namespace A143647.P7819680543644091801
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((Real.sqrt (3 : ℝ) + 5) ^ n + (5 - Real.sqrt (3 : ℝ)) ^ n) / 2

end

end A143647.P7819680543644091801

namespace A143647

/-- `((sqrt(3)+5)^n+(5-sqrt(3))^n)/2` -/
def P7819680543644091801.Spec : Prop :=
  ∀ n, P7819680543644091801.a n = (A143647 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7819680543644091801.correct : P7819680543644091801.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A143647, Nat.add_sub_cancel, A143647.P7819680543644091801.a, A143647.P14834715568352761673.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A143647, Nat.add_sub_cancel, A143647.P7819680543644091801.a, A143647.P14834715568352761673.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [← h1, ← h2]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A143647

/-! ## A143647.P6594380493790204791

`A162275(n)-A162272(n)`
-/

namespace A143647.P6594380493790204791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162275 n - A162272 n

end

end A143647.P6594380493790204791

namespace A143647

/-- `A162275(n)-A162272(n)` -/
def P6594380493790204791.Spec : Prop :=
  ∀ n, P6594380493790204791.a n = A143647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6594380493790204791.correct : P6594380493790204791.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143647] [A143647.P6594380493790204791.a, A143647.P14834715568352761673.a] [A162272, A162272.P8909762715163668265.a, A162275, A162275.P11378674586530654501.a]

end A143647

/-! ## A143647.P16150467351709554189

`A163471(n)-A162275(n)`
-/

namespace A143647.P16150467351709554189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163471 n - A162275 n

end

end A143647.P16150467351709554189

namespace A143647

/-- `A163471(n)-A162275(n)` -/
def P16150467351709554189.Spec : Prop :=
  ∀ n, P16150467351709554189.a n = A143647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16150467351709554189.correct : P16150467351709554189.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143647] [A143647.P16150467351709554189.a, A143647.P14834715568352761673.a] [A162275, A162275.P11378674586530654501.a, A163471, A163471.P5787975317206011047.a]

end A143647

/-! ## A143647.P5853615655924520476

`A162561(n)-A163471(n)`
-/

namespace A143647.P5853615655924520476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162561 n - A163471 n

end

end A143647.P5853615655924520476

namespace A143647

/-- `A162561(n)-A163471(n)` -/
def P5853615655924520476.Spec : Prop :=
  ∀ n, P5853615655924520476.a n = A143647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5853615655924520476.correct : P5853615655924520476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143647] [A143647.P5853615655924520476.a, A143647.P14834715568352761673.a] [A162561, A162561.P623083873253464604.a, A163471, A163471.P5787975317206011047.a]

end A143647

/-! ## A143647.P4260620852150553380

`A162561(n)-3*A162558(n)`
-/

namespace A143647.P4260620852150553380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162561 n - 3 * A162558 n

end

end A143647.P4260620852150553380

namespace A143647

/-- `A162561(n)-3*A162558(n)` -/
def P4260620852150553380.Spec : Prop :=
  ∀ n, P4260620852150553380.a n = A143647 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4260620852150553380.correct : P4260620852150553380.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143647] [A143647.P4260620852150553380.a, A143647.P14834715568352761673.a] [A162558, A162558.P5986750557205246973.a, A162561, A162561.P623083873253464604.a]

end A143647

/-!
# A143648: a(n) = ((4 + sqrt 6)^n + (4 - sqrt 6)^n)/2.

The programs for A143648, the canonical program `A143648.P10048607322197163001` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143648 has offset 0).

The definition of A143648 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143648.P1589729520410607220

`ogf((1-4x)/(1-8x+10x^2))`
-/

namespace A143648.P1589729520410607220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -8, 10] n

end

end A143648.P1589729520410607220

namespace A143648

/-- `ogf((1-4x)/(1-8x+10x^2))` -/
def P1589729520410607220.Spec : Prop :=
  ∀ n, P1589729520410607220.a n = A143648 n

/-- Found by the tactic `generating_function`. -/
theorem P1589729520410607220.correct : P1589729520410607220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143648, Nat.add_sub_cancel, A143648.P1589729520410607220.a, A143648.P10048607322197163001.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143648

/-! ## A143648.P10048607322197163001

`8*a(n-1)-10*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143648

/-- `8*a(n-1)-10*a(n-2)` -/
def P10048607322197163001.Spec : Prop :=
  ∀ n, P10048607322197163001.a n = A143648 n

theorem P10048607322197163001.correct : P10048607322197163001.Spec := by
  intro n
  simp only [A143648]

end A143648

/-! ## A143648.P6674604429406618489

`∑{#}[n, A098158(C(n+1, 2)+#)*4^(2*#)*6^(n-#)]/4^n`
-/

namespace A143648.P6674604429406618489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1), (A098158 (Nat.choose (n + 1) 2 + k) * (4 ^ (2 * k) : ℤ) : ℚ) * (6 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ)) / (4 ^ n : ℚ)

end

end A143648.P6674604429406618489

namespace A143648

/-- `∑{#}[n, A098158(C(n+1, 2)+#)*4^(2*#)*6^(n-#)]/4^n` -/
def P6674604429406618489.Spec : Prop :=
  ∀ n, P6674604429406618489.a n = (A143648 n : ℚ)

end A143648

/-! ## A143648.P16481809237507083792

`∑{#}[n, C(n, #)*A084120(#)]`
-/

namespace A143648.P16481809237507083792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A084120 k

end

end A143648.P16481809237507083792

namespace A143648

/-- `∑{#}[n, C(n, #)*A084120(#)]` -/
def P16481809237507083792.Spec : Prop :=
  ∀ n, P16481809237507083792.a n = A143648 n

end A143648

/-!
# A143649: Greater of pairs of numbers k <= m such that uphi(k) = uphi(m) = 3*(k*m)^(1/2)/4, where uphi = A047994.

The programs for A143649, there is no canonical definition to state claims against.
-/

/-! ## A143649.P11912647419908013365

`A143650(C(A073491(n+1), n))`
-/

namespace A143649.P11912647419908013365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143650 (Nat.choose (A073491 (n + 1)).toNat n)

end

end A143649.P11912647419908013365

/-! ## A143649.P16296913314485641466

`A143650(n+1)%A143650(2*n+3)`
-/

namespace A143649.P16296913314485641466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A143650 (n + 1)) (A143650 (2 * n + 3))

end

end A143649.P16296913314485641466

/-! ## A143649.P16150226866030963579

`A143650(n+1)+A000038(A114296(n))`
-/

namespace A143649.P16150226866030963579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143650 (n + 1) + A000038 (A114296 n).toNat

end

end A143649.P16150226866030963579

/-! ## A143649.P8788906639646575536

`A049559(A217665(n))*A143650(n+1)`
-/

namespace A143649.P8788906639646575536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049559 (A217665 n).toNat * A143650 (n + 1)

end

end A143649.P8788906639646575536

/-!
# A143652: (0, 1, 2, 3, 2^2, 5, 2*3, 7, 2^3, 3^2, 2*5, 11, 2^2*3, 13, ...) becomes (0^(1+2), 3^(2+2), 5^(2+3), 7^(2+3), 3^(2+2), 5^(11+2), 2^(3+13), ...).

The programs for A143652, there is no canonical definition to state claims against.
-/

/-! ## A143652.P12781050822120266872

`A143653(n+1)^(A143704(n+1)/A143711(n+1))`
-/

namespace A143652.P12781050822120266872
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A143653 (n + 1) : ℝ) ^ ((A143704 (n + 1) : ℚ) / (A143711 (n + 1) : ℚ) : ℝ)

end

end A143652.P12781050822120266872

/-!
# A143654: Array T(n,k) read by rows: number of binary bracelets with n beads, k of them 0, with 00 prohibited, (n >= 2, 0 <= k <= floor(n/2)).

The programs for A143654, there is no canonical definition to state claims against.
-/

/-! ## A143654.P5898564020527076624

`A139039(A064466(n+1))`
-/

namespace A143654.P5898564020527076624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139039 (A064466 (n + 1)).toNat

end

end A143654.P5898564020527076624

/-!
# A143655: Triangle read by rows, primes not dividing n; A054521 * (A061397 * 0^(n-k)), 1<=k<=n.

The programs for A143655, the canonical program `A143655.P7492075378351109814` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143655 has offset 1).

The definition of A143655 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143655.P14494566413727630056

`∑{d}[A173541(n+1), A137851(#)]`
-/

namespace A143655.P14494566413727630056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A137851 d

end

end A143655.P14494566413727630056

namespace A143655

/-- `∑{d}[A173541(n+1), A137851(#)]` -/
def P14494566413727630056.Spec : Prop :=
  ∀ n, P14494566413727630056.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P14046528255866326412

`A127368(1+n)*A143538(n+1)`
-/

namespace A143655.P14046528255866326412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127368 (1 + n) * A143538 (n + 1)

end

end A143655.P14046528255866326412

namespace A143655

/-- `A127368(1+n)*A143538(n+1)` -/
def P14046528255866326412.Spec : Prop :=
  ∀ n, P14046528255866326412.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P15446472221184046245

`A143538(1+n)*A173541(n+1)`
-/

namespace A143655.P15446472221184046245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143538 (1 + n) * A173541 (n + 1)

end

end A143655.P15446472221184046245

namespace A143655

/-- `A143538(1+n)*A173541(n+1)` -/
def P15446472221184046245.Spec : Prop :=
  ∀ n, P15446472221184046245.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P13906234545579862694

`∑{p}[gcd(A007318(n), A154752(n+1)), #]`
-/

namespace A143655.P13906234545579862694
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A007318 n) (A154752 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n), p

end

end A143655.P13906234545579862694

namespace A143655

/-- `∑{p}[gcd(A007318(n), A154752(n+1)), #]` -/
def P13906234545579862694.Spec : Prop :=
  ∀ n, (P13906234545579862694.a n : ℤ) = A143655 (n + 1)

end A143655

/-! ## A143655.P16740984949867677165

`A054521(n+1)*A061397(A193738(n))`
-/

namespace A143655.P16740984949867677165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054521 (n + 1) * A061397 (A193738 n).toNat

end

end A143655.P16740984949867677165

namespace A143655

/-- `A054521(n+1)*A061397(A193738(n))` -/
def P16740984949867677165.Spec : Prop :=
  ∀ n, P16740984949867677165.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P5967685141926160649

`A090302(gcd(A007318(n), A154752(n+1)))`
-/

namespace A143655.P5967685141926160649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090302 (Int.gcd (A007318 n) (A154752 (n + 1)))

end

end A143655.P5967685141926160649

namespace A143655

/-- `A090302(gcd(A007318(n), A154752(n+1)))` -/
def P5967685141926160649.Spec : Prop :=
  ∀ n, P5967685141926160649.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P7492075378351109814

`A054521(n+1)*A061397(A002260(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A143655

/-- `A054521(n+1)*A061397(A002260(n+1))` -/
def P7492075378351109814.Spec : Prop :=
  ∀ n, P7492075378351109814.a n = A143655 (n + 1)

theorem P7492075378351109814.correct : P7492075378351109814.Spec := by
  intro n
  simp only [A143655, Nat.add_sub_cancel]

end A143655

/-! ## A143655.P9276051905145699260

`A010051(A173541(n+1)+A127093(n+1))*A173541(n+1)`
-/

namespace A143655.P9276051905145699260
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (A173541 (n + 1) + A127093 (n + 1)).toNat * A173541 (n + 1)

end

end A143655.P9276051905145699260

namespace A143655

/-- `A010051(A173541(n+1)+A127093(n+1))*A173541(n+1)` -/
def P9276051905145699260.Spec : Prop :=
  ∀ n, P9276051905145699260.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P7059465875627566958

`A061397(A002260(n+1)*A050873(n+1))`
-/

namespace A143655.P7059465875627566958
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (A002260 (n + 1) * A050873 (n + 1)).toNat

end

end A143655.P7059465875627566958

namespace A143655

/-- `A061397(A002260(n+1)*A050873(n+1))` -/
def P7059465875627566958.Spec : Prop :=
  ∀ n, P7059465875627566958.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P1394351120932480197

`A137260(n+1)%A084885(n+1)`
-/

namespace A143655.P1394351120932480197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A137260 (n + 1)) (A084885 (n + 1))

end

end A143655.P1394351120932480197

namespace A143655

/-- `A137260(n+1)%A084885(n+1)` -/
def P1394351120932480197.Spec : Prop :=
  ∀ n, P1394351120932480197.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P17629006434493293279

`A061397(∏{d}[A173541(n+1), #])`
-/

namespace A143655.P17629006434493293279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173541 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061397 (∏ d ∈ Nat.divisors (f1 n).natAbs, d)

end

end A143655.P17629006434493293279

namespace A143655

/-- `A061397(∏{d}[A173541(n+1), #])` -/
def P17629006434493293279.Spec : Prop :=
  ∀ n, P17629006434493293279.a n = A143655 (n + 1)

end A143655

/-! ## A143655.P10893412301973971179

`A123391(2^A173541(n+1))`
-/

namespace A143655.P10893412301973971179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123391 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A173541 (n + 1) : ℤ))).toNat

end

end A143655.P10893412301973971179

namespace A143655

/-- `A123391(2^A173541(n+1))` -/
def P10893412301973971179.Spec : Prop :=
  ∀ n, P10893412301973971179.a n = A143655 (n + 1)

end A143655

/-!
# A143656: Triangle T(n, k) = A045545(k) if gcd(n,k) = 1, 0 otherwise, read by rows.

The programs for A143656, there is no canonical definition to state claims against.
-/

/-! ## A143656.P8489247588573313981

`A045545(col(n)+1)*A054521(n+1)`
-/

namespace A143656.P8489247588573313981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045545 (SequenceMachineLib.triCol n + 1) * A054521 (n + 1)

end

end A143656.P8489247588573313981

/-! ## A143656.P1972404013370167901

`A045545(A127368(n+1))-A349317(n+1)`
-/

namespace A143656.P1972404013370167901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045545 (A127368 (n + 1)).toNat - A349317 (n + 1)

end

end A143656.P1972404013370167901

/-! ## A143656.P2905351361031713849

`A045545(A002260(n+1))*A054521(n+1)`
-/

namespace A143656.P2905351361031713849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045545 (A002260 (n + 1)).toNat * A054521 (n + 1)

end

end A143656.P2905351361031713849

/-! ## A143656.P174323711353086463

`A045545(A127368(1+n))*A054521(n+1)`
-/

namespace A143656.P174323711353086463
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045545 (A127368 (1 + n)).toNat * A054521 (n + 1)

end

end A143656.P174323711353086463

/-! ## A143656.P12144647509142986588

`A045545(A164306(n+1))*A054521(n+1)`
-/

namespace A143656.P12144647509142986588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045545 (A164306 (n + 1)).toNat * A054521 (n + 1)

end

end A143656.P12144647509142986588

/-! ## A143656.P4491651712679177870

`A045545(A226314(n+1))*A054521(n+1)`
-/

namespace A143656.P4491651712679177870
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045545 (A226314 (n + 1)).toNat * A054521 (n + 1)

end

end A143656.P4491651712679177870

/-! ## A143656.P2964395057292845781

`lcm(A045545(A002260(n+1)), A215200(n+1))`
-/

namespace A143656.P2964395057292845781
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A045545 (A002260 (n + 1)).toNat) (A215200 (n + 1))

end

end A143656.P2964395057292845781

/-! ## A143656.P12789093111837512872

`A004530(A132442(n+1))*A045545(A226314(n+1))`
-/

namespace A143656.P12789093111837512872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004530 (A132442 (n + 1)).toNat * A045545 (A226314 (n + 1)).toNat

end

end A143656.P12789093111837512872

/-!
# A143657: Number of 4-noncrossing stack-free partial matching without 1-arcs.

The programs for A143657, there is no canonical definition to state claims against.
-/

/-! ## A143657.P24843969941339766

`A279794(n!+2)+A003239(n)`
-/

namespace A143657.P24843969941339766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279794 (Nat.factorial n + 2) + A003239 n

end

end A143657.P24843969941339766

/-! ## A143657.P18145471774919266133

`A073193(n)+A056924(A075834(n))`
-/

namespace A143657.P18145471774919266133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073193 n + A056924 (A075834 n).toNat

end

end A143657.P18145471774919266133

/-! ## A143657.P10474728871964820525

`A024417(A148986(n)+A032741(n))`
-/

namespace A143657.P10474728871964820525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024417 (A148986 n + A032741 n).toNat

end

end A143657.P10474728871964820525

/-!
# A143658: Number of squarefree integers not exceeding 2^n.

The programs for A143658, there is no canonical definition to state claims against.
-/

/-! ## A143658.P9771783686041876855

`A007053(n)+A394766(n)+1`
-/

namespace A143658.P9771783686041876855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007053 n + (A394766 n + 1)

end

end A143658.P9771783686041876855

/-! ## A143658.P4814777306577733704

`A372540(n)-A157928(n)`
-/

namespace A143658.P4814777306577733704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - A157928 n

end

end A143658.P4814777306577733704

/-! ## A143658.P4341474565992434783

`A372540(n)-char[A074680(n+2)]`
-/

namespace A143658.P4341474565992434783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074680 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A143658.P4341474565992434783

/-! ## A143658.P16606539402831715930

`A019590(n+1)+A372540(n)-1`
-/

namespace A143658.P16606539402831715930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019590 (n + 1) + (A372540 n - 1)

end

end A143658.P16606539402831715930

/-! ## A143658.P10458926173330688583

`A372540(n)-A033831(A151800(n))`
-/

namespace A143658.P10458926173330688583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - A033831 (A151800 n).toNat

end

end A143658.P10458926173330688583

/-! ## A143658.P9181226589556080934

`A372540(n)-A245760(A070939(n))`
-/

namespace A143658.P9181226589556080934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - A245760 (A070939 n).toNat

end

end A143658.P9181226589556080934

/-! ## A143658.P3104150868829862907

`A372540(n)-A171157(A000040(n+1))`
-/

namespace A143658.P3104150868829862907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - A171157 (A000040 (n + 1)).toNat

end

end A143658.P3104150868829862907

/-! ## A143658.P11840500431044444448

`A372540(n)-A289508(A000010(n+1))`
-/

namespace A143658.P11840500431044444448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372540 n - A289508 (A000010 (n + 1)).toNat

end

end A143658.P11840500431044444448

/-! ## A143658.P4608463535089612383

`2^n-A101836(n)`
-/

namespace A143658.P4608463535089612383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A101836 n

end

end A143658.P4608463535089612383

/-!
# A143659: Number of perfect matchings of the (2n+1) X (2n+1) grid H_n with a central unit hole.

The programs for A143659, there is no canonical definition to state claims against.
-/

/-! ## A143659.P13952183907309997777

`A270668(C(n+1, 2)+n)`
-/

namespace A143659.P13952183907309997777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270668 (Nat.choose (n + 1) 2 + n)

end

end A143659.P13952183907309997777

/-! ## A143659.P11809617605203378779

`record[A270668(n)]`
-/

namespace A143659.P11809617605203378779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270668 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143659.P11809617605203378779

/-! ## A143659.P2192696183853574822

`A270668(∑[n]+n)`
-/

namespace A143659.P2192696183853574822
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270668 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A143659.P2192696183853574822

/-!
# A143661: Number of non-symmetric families of n pairwise non-adjacent vertices (special cuts) of the 600-cell.

The programs for A143661, there is no canonical definition to state claims against.
-/

/-! ## A143661.P4595173025173166017

`A000040(A239769(n))²%A239771(n)`
-/

namespace A143661.P4595173025173166017
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A239769 n).toNat ^ 2) (A239771 n)

end

end A143661.P4595173025173166017

/-!
# A143662: a(n) is the number of n-tosses having a run of 6 or more heads for a fair coin (i.e., probability is a(n)/2^n).

The programs for A143662, the canonical program `A143662.P5880569709313616368` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143662 has offset 0).

The definition of A143662 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143662.P1770801574437819192

`ogf(x^6/(1-3x+x^2+x^3+x^4+x^5+x^6+2x^7))`
-/

namespace A143662.P1770801574437819192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 0, 0, 0, 1] [1, -3, 1, 1, 1, 1, 1, 2] n

end

end A143662.P1770801574437819192

namespace A143662

/-- `ogf(x^6/(1-3x+x^2+x^3+x^4+x^5+x^6+2x^7))` -/
def P1770801574437819192.Spec : Prop :=
  ∀ n, P1770801574437819192.a n = A143662 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1770801574437819192.correct : P1770801574437819192.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143662, Nat.add_sub_cancel, A143662.P1770801574437819192.a, A143662.P5880569709313616368.a, A001592, A001592.P16428630272280428975.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 14 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 14) [0, 0, 0, 0, 0, 0, 1] [1, -3, 1, 1, 1, 1, 1, 2] [1, -2, 0, 0, 0, 0, 0, 1] [1, -5, 7, -1, -1, -1, -1, 1, -7, 1, 1, 1, 1, 1, 2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega, show m + 14 - 10 = m + 4 by omega, show m + 14 - 11 = m + 3 by omega, show m + 14 - 12 = m + 2 by omega, show m + 14 - 13 = m + 1 by omega, show m + 14 - 14 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 7 = m by omega, show m < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show m + 1 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 7 = m + 3 by omega, show m + 3 < m + 10 by omega, show m + 11 - 1 = m + 10 by omega, show m + 10 < m + 11 by omega, show m + 11 - 7 = m + 4 by omega, show m + 4 < m + 11 by omega, show m + 12 - 1 = m + 11 by omega, show m + 11 < m + 12 by omega, show m + 12 - 7 = m + 5 by omega, show m + 5 < m + 12 by omega, show m + 13 - 1 = m + 12 by omega, show m + 12 < m + 13 by omega, show m + 13 - 7 = m + 6 by omega, show m + 6 < m + 13 by omega, show m + 14 - 1 = m + 13 by omega, show m + 13 < m + 14 by omega, show m + 14 - 7 = m + 7 by omega, show m + 7 < m + 14 by omega, show m + 15 - 1 = m + 14 by omega, show m + 14 < m + 15 by omega, show m + 15 - 7 = m + 8 by omega, show m + 8 < m + 15 by omega, show m + 16 - 1 = m + 15 by omega, show m + 15 < m + 16 by omega, show m + 16 - 7 = m + 9 by omega, show m + 9 < m + 16 by omega, show m + 17 - 1 = m + 16 by omega, show m + 16 < m + 17 by omega, show m + 17 - 7 = m + 10 by omega, show m + 10 < m + 17 by omega, show m + 18 - 1 = m + 17 by omega, show m + 17 < m + 18 by omega, show m + 18 - 7 = m + 11 by omega, show m + 11 < m + 18 by omega, show m + 19 - 1 = m + 18 by omega, show m + 18 < m + 19 by omega, show m + 19 - 7 = m + 12 by omega, show m + 12 < m + 19 by omega, show m + 20 - 1 = m + 19 by omega, show m + 19 < m + 20 by omega, show m + 20 - 7 = m + 13 by omega, show m + 13 < m + 20 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A143662

/-! ## A143662.P5880569709313616368

`2^n-A001592(n+6)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143662

/-- `2^n-A001592(n+6)` -/
def P5880569709313616368.Spec : Prop :=
  ∀ n, P5880569709313616368.a n = A143662 n

theorem P5880569709313616368.correct : P5880569709313616368.Spec := by
  intro n
  simp only [A143662]

end A143662

/-! ## A143662.P14667260365907184705

`A000079(n)+A172316(n)-A172316(n+1)`
-/

namespace A143662.P14667260365907184705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (A172316 n - A172316 (n + 1))

end

end A143662.P14667260365907184705

namespace A143662

/-- `A000079(n)+A172316(n)-A172316(n+1)` -/
def P14667260365907184705.Spec : Prop :=
  ∀ n, P14667260365907184705.a n = A143662 n

end A143662

/-! ## A143662.P12635333709874155066

`Δ[2^n-A172316(n)]`
-/

namespace A143662.P12635333709874155066
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A172316 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143662.P12635333709874155066

namespace A143662

/-- `Δ[2^n-A172316(n)]` -/
def P12635333709874155066.Spec : Prop :=
  ∀ n, P12635333709874155066.a n = A143662 n

end A143662

/-! ## A143662.P10098977769271073510

`Δ[A000051(n)-Δ[A145114(n)]]`
-/

namespace A143662.P10098977769271073510
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145114 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143662.P10098977769271073510

namespace A143662

/-- `Δ[A000051(n)-Δ[A145114(n)]]` -/
def P10098977769271073510.Spec : Prop :=
  ∀ n, P10098977769271073510.a n = A143662 n

end A143662

/-! ## A143662.P6626933876964529441

`Δ[A000079(n)-Δ[A145114(n)]]`
-/

namespace A143662.P6626933876964529441
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145114 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143662.P6626933876964529441

namespace A143662

/-- `Δ[A000079(n)-Δ[A145114(n)]]` -/
def P6626933876964529441.Spec : Prop :=
  ∀ n, P6626933876964529441.a n = A143662 n

end A143662

/-! ## A143662.P7000330558015643848

`Δ[A000225(n)-Δ[A145114(n)]]`
-/

namespace A143662.P7000330558015643848
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145114 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143662.P7000330558015643848

namespace A143662

/-- `Δ[A000225(n)-Δ[A145114(n)]]` -/
def P7000330558015643848.Spec : Prop :=
  ∀ n, P7000330558015643848.a n = A143662 n

end A143662

/-! ## A143662.P11208411444216800865

`A000079(n)-A048887(A052905(n+3))`
-/

namespace A143662.P11208411444216800865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - A048887 (A052905 (n + 3)).toNat

end

end A143662.P11208411444216800865

namespace A143662

/-- `A000079(n)-A048887(A052905(n+3))` -/
def P11208411444216800865.Spec : Prop :=
  ∀ n, P11208411444216800865.a n = A143662 n

end A143662

/-!
# A143663: a(n) is the least prime such that the multiplicative order of 3 mod a(n) equals n, or a(n)=1 if no such prime exists.

The programs for A143663, there is no canonical definition to state claims against.
-/

/-! ## A143663.P2815755750082592536

`A020639(A064079(n+1))`
-/

namespace A143663.P2815755750082592536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A064079 (n + 1)).toNat

end

end A143663.P2815755750082592536

/-! ## A143663.P11308643141835144735

`A014963(A064079(n+1))`
-/

namespace A143663.P11308643141835144735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A064079 (n + 1)).toNat

end

end A143663.P11308643141835144735

/-! ## A143663.P6652551658447038207

`A322966(A019321(n+1))`
-/

namespace A143663.P6652551658447038207
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322966 (A019321 (n + 1)).toNat

end

end A143663.P6652551658447038207

/-!
# A143664: A141619 sorted and with duplicates removed.

The programs for A143664, there is no canonical definition to state claims against.
-/

/-! ## A143664.P15328015067187688649

`∪[A000040(n+1), ∑[A243833(n)+3]]`
-/

namespace A143664.P15328015067187688649
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243833 n + 3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A143664.P15328015067187688649

/-! ## A143664.P10502866262522083129

`lt[A051699(n), A383124(A003417(n+2))]`
-/

namespace A143664.P10502866262522083129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383124 (A003417 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A143664.P10502866262522083129

/-! ## A143664.P12843958559397258467

`lt[1+n, A257174(A103164(n))]`
-/

namespace A143664.P12843958559397258467
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257174 (A103164 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A143664.P12843958559397258467

/-! ## A143664.P10298459600102506301

`lt[A237053(n), A058281(A058331(n))]`
-/

namespace A143664.P10298459600102506301
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237053 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058281 (A058331 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A143664.P10298459600102506301

/-! ## A143664.P4493285039050880096

`lt[A051699(n), A300121(A003417(n+2))]`
-/

namespace A143664.P4493285039050880096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051699 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300121 (A003417 (n + 2)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A143664.P4493285039050880096

/-!
# A143665: a(n) is the least prime such that the multiplicative order of 5 mod a(n) equals n.

The programs for A143665, there is no canonical definition to state claims against.
-/

/-! ## A143665.P7743413948995156371

`A020639(A064081(n+1))`
-/

namespace A143665.P7743413948995156371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A064081 (n + 1)).toNat

end

end A143665.P7743413948995156371

/-! ## A143665.P6227716213833068451

`filter[A212485(n+1), A305816(#)]`
-/

namespace A143665.P6227716213833068451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212485 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A305816 (f1 j).toNat = 1) n)

end

end A143665.P6227716213833068451

/-!
# A143667: Digits of the infinite Fibonacci word A003849 grouped 2 by 2 and interpreted as a binary value.

The programs for A143667, the canonical program `A143667.P4247391615801205748` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143667 has offset 1).

The definition of A143667 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143667.P4247391615801205748

`3-A123564(1+n)`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A143667

/-- `3-A123564(1+n)` -/
def P4247391615801205748.Spec : Prop :=
  ∀ n, P4247391615801205748.a n = A143667 (n + 1)

theorem P4247391615801205748.correct : P4247391615801205748.Spec := by
  intro n
  simp only [A143667, Nat.add_sub_cancel]

end A143667

/-! ## A143667.P12749711608837666376

`A383670(2*(1+n))`
-/

namespace A143667.P12749711608837666376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383670 (2 * (1 + n))

end

end A143667.P12749711608837666376

namespace A143667

/-- `A383670(2*(1+n))` -/
def P12749711608837666376.Spec : Prop :=
  ∀ n, P12749711608837666376.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P5737451588974634690

`A383671(2*n+3)`
-/

namespace A143667.P5737451588974634690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383671 (2 * n + 3)

end

end A143667.P5737451588974634690

namespace A143667

/-- `A383671(2*n+3)` -/
def P5737451588974634690.Spec : Prop :=
  ∀ n, P5737451588974634690.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P14363243756153051539

`C(2, A123564(n+1))`
-/

namespace A143667.P14363243756153051539
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A123564 (n + 1)).toNat

end

end A143667.P14363243756153051539

namespace A143667

/-- `C(2, A123564(n+1))` -/
def P14363243756153051539.Spec : Prop :=
  ∀ n, (P14363243756153051539.a n : ℤ) = A143667 (n + 1)

end A143667

/-! ## A143667.P1184672042350210925

`C(2, A159917(2*n)²)`
-/

namespace A143667.P1184672042350210925
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 2 (A159917 (2 * n) ^ 2).toNat

end

end A143667.P1184672042350210925

namespace A143667

/-- `C(2, A159917(2*n)²)` -/
def P1184672042350210925.Spec : Prop :=
  ∀ n, (P1184672042350210925.a n : ℤ) = A143667 (n + 1)

end A143667

/-! ## A143667.P9175714857363482640

`A287791(2*n+1)%3`
-/

namespace A143667.P9175714857363482640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287791 (2 * n + 1)) 3

end

end A143667.P9175714857363482640

namespace A143667

/-- `A287791(2*n+1)%3` -/
def P9175714857363482640.Spec : Prop :=
  ∀ n, P9175714857363482640.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P10339180235503809786

`ceil(sqrt(A383999(2*n+1)))`
-/

namespace A143667.P10339180235503809786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A383999 (2 * n + 1) : ℝ)⌉

end

end A143667.P10339180235503809786

namespace A143667

/-- `ceil(sqrt(A383999(2*n+1)))` -/
def P10339180235503809786.Spec : Prop :=
  ∀ n, P10339180235503809786.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P15944329834309339578

`and(3, A104326(2*(n+1))-5)`
-/

namespace A143667.P15944329834309339578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 3 (A104326 (2 * (n + 1)) - 5)

end

end A143667.P15944329834309339578

namespace A143667

/-- `and(3, A104326(2*(n+1))-5)` -/
def P15944329834309339578.Spec : Prop :=
  ∀ n, P15944329834309339578.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P14552566698666389565

`A339825(n)+2*A339824(n)`
-/

namespace A143667.P14552566698666389565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339825 n + 2 * A339824 n

end

end A143667.P14552566698666389565

namespace A143667

/-- `A339825(n)+2*A339824(n)` -/
def P14552566698666389565.Spec : Prop :=
  ∀ n, P14552566698666389565.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P3410563752927586975

`A014677(A026355(2*(n+1)))+1`
-/

namespace A143667.P3410563752927586975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014677 (A026355 (2 * (n + 1))).toNat + 1

end

end A143667.P3410563752927586975

namespace A143667

/-- `A014677(A026355(2*(n+1)))+1` -/
def P3410563752927586975.Spec : Prop :=
  ∀ n, P3410563752927586975.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P16567423806388040810

`A005713(2*n)+A003849(2*n)`
-/

namespace A143667.P16567423806388040810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (2 * n) + A003849 (2 * n)

end

end A143667.P16567423806388040810

namespace A143667

/-- `A005713(2*n)+A003849(2*n)` -/
def P16567423806388040810.Spec : Prop :=
  ∀ n, P16567423806388040810.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P6685849719790636419

`A003842(2*n)*A005713(2*n)`
-/

namespace A143667.P6685849719790636419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 (2 * n) * A005713 (2 * n)

end

end A143667.P6685849719790636419

namespace A143667

/-- `A003842(2*n)*A005713(2*n)` -/
def P6685849719790636419.Spec : Prop :=
  ∀ n, P6685849719790636419.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P7513393023365345482

`A005713(2*n)*A059426(2*n)`
-/

namespace A143667.P7513393023365345482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (2 * n) * A059426 (2 * n)

end

end A143667.P7513393023365345482

namespace A143667

/-- `A005713(2*n)*A059426(2*n)` -/
def P7513393023365345482.Spec : Prop :=
  ∀ n, P7513393023365345482.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P16592520942211670050

`A284620(A380960(2*n+1)+2*n)`
-/

namespace A143667.P16592520942211670050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284620 (A380960 (2 * n + 1) + (2 * n : ℤ)).toNat

end

end A143667.P16592520942211670050

namespace A143667

/-- `A284620(A380960(2*n+1)+2*n)` -/
def P16592520942211670050.Spec : Prop :=
  ∀ n, P16592520942211670050.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P12061402264720001373

`A005713(2*n)+1-A005614(2*n)`
-/

namespace A143667.P12061402264720001373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (2 * n) + (1 - A005614 (2 * n))

end

end A143667.P12061402264720001373

namespace A143667

/-- `A005713(2*n)+1-A005614(2*n)` -/
def P12061402264720001373.Spec : Prop :=
  ∀ n, P12061402264720001373.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P10665804352841202446

`A001468(2*(n+1))*A005713(2*n)`
-/

namespace A143667.P10665804352841202446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (2 * (n + 1)) * A005713 (2 * n)

end

end A143667.P10665804352841202446

namespace A143667

/-- `A001468(2*(n+1))*A005713(2*n)` -/
def P10665804352841202446.Spec : Prop :=
  ∀ n, P10665804352841202446.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P17977281560446038367

`A005713(2*n)+2-A014675(2*n)`
-/

namespace A143667.P17977281560446038367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (2 * n) + (2 - A014675 (2 * n))

end

end A143667.P17977281560446038367

namespace A143667

/-- `A005713(2*n)+2-A014675(2*n)` -/
def P17977281560446038367.Spec : Prop :=
  ∀ n, P17977281560446038367.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P9657359671963949822

`A005713(2*n)*A014675(2*n+1)`
-/

namespace A143667.P9657359671963949822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (2 * n) * A014675 (2 * n + 1)

end

end A143667.P9657359671963949822

namespace A143667

/-- `A005713(2*n)*A014675(2*n+1)` -/
def P9657359671963949822.Spec : Prop :=
  ∀ n, P9657359671963949822.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P16846487520297051353

`2*A003842(2*n)-A059426(2*n)`
-/

namespace A143667.P16846487520297051353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A003842 (2 * n) - A059426 (2 * n)

end

end A143667.P16846487520297051353

namespace A143667

/-- `2*A003842(2*n)-A059426(2*n)` -/
def P16846487520297051353.Spec : Prop :=
  ∀ n, P16846487520297051353.a n = A143667 (n + 1)

end A143667

/-! ## A143667.P16301451427339755663

`A001468(2*n)-Δ[A001468(2*n)]²`
-/

namespace A143667.P16301451427339755663
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001468 (2 * n) - (f1 (n + 1) - f1 n) ^ 2

end

end A143667.P16301451427339755663

namespace A143667

/-- `A001468(2*n)-Δ[A001468(2*n)]²` -/
def P16301451427339755663.Spec : Prop :=
  ∀ n, P16301451427339755663.a n = A143667 (n + 1)

end A143667

/-!
# A143668: Result of the morphing 01->01021212, 02->0102121201, 12->01021201, iterated from '01'. Sequence of the Fibonacci word fractal.

The programs for A143668, the canonical program `A143668.P5009634550339019748` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143668 has offset 1).

The definition of A143668 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A143668.P15406216065582464885

`and(Δ[floor(ϕ*(n+1))], Δ[n²])`
-/

namespace A143668.P15406216065582464885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (f1 (n + 1) - f1 n) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

end

end A143668.P15406216065582464885

namespace A143668

/-- `and(Δ[floor(ϕ*(n+1))], Δ[n²])` -/
def P15406216065582464885.Spec : Prop :=
  ∀ n, P15406216065582464885.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P9366094846328592572

`1-(-Δ[ceil((n+1)/ϕ)])^n`
-/

namespace A143668.P9366094846328592572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (-(f1 (n + 1) - f1 n)) ^ n

end

end A143668.P9366094846328592572

namespace A143668

/-- `1-(-Δ[ceil((n+1)/ϕ)])^n` -/
def P9366094846328592572.Spec : Prop :=
  ∀ n, P9366094846328592572.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P524146111563946330

`abs(Δ[floor((n+1)/ϕ)-n%2])`
-/

namespace A143668.P524146111563946330
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n + 1 : ℝ) / Real.goldenRatio⌋ - ((n % 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A143668.P524146111563946330

namespace A143668

/-- `abs(Δ[floor((n+1)/ϕ)-n%2])` -/
def P524146111563946330.Spec : Prop :=
  ∀ n, P524146111563946330.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P12551221069521306413

`Δ[or(1, n)]^Δ[ceil((n+1)/ϕ)]`
-/

namespace A143668.P12551221069521306413
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n + 1 : ℝ) / Real.goldenRatio⌉

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ) : ℚ) ^ (f2 (n + 1) - f2 n : ℤ)

end

end A143668.P12551221069521306413

namespace A143668

/-- `Δ[or(1, n)]^Δ[ceil((n+1)/ϕ)]` -/
def P12551221069521306413.Spec : Prop :=
  ∀ n, P12551221069521306413.a n = (A143668 (n + 1) : ℚ)

end A143668

/-! ## A143668.P17209757122513514887

`abs(and((-1)^n, Δ[floor(ϕ*(n+1))]))`
-/

namespace A143668.P17209757122513514887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.land ((-1) ^ n) (f1 (n + 1) - f1 n)|

end

end A143668.P17209757122513514887

namespace A143668

/-- `abs(and((-1)^n, Δ[floor(ϕ*(n+1))]))` -/
def P17209757122513514887.Spec : Prop :=
  ∀ n, P17209757122513514887.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P5009634550339019748

`abs(A005614(n)-(-1)^n)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A143668

/-- `abs(A005614(n)-(-1)^n)` -/
def P5009634550339019748.Spec : Prop :=
  ∀ n, P5009634550339019748.a n = A143668 (n + 1)

theorem P5009634550339019748.correct : P5009634550339019748.Spec := by
  intro n
  simp only [A143668, Nat.add_sub_cancel]

end A143668

/-! ## A143668.P15130383257682147429

`abs(Δ[or(1, n)]+1-A003842(n))`
-/

namespace A143668.P15130383257682147429
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(f1 (n + 1) : ℤ) - (f1 n : ℤ) + 1 - A003842 n|

end

end A143668.P15130383257682147429

namespace A143668

/-- `abs(Δ[or(1, n)]+1-A003842(n))` -/
def P15130383257682147429.Spec : Prop :=
  ∀ n, P15130383257682147429.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P384838417340316163

`Δ[floor(ϕ*(n+1))]%A020639(n+2)`
-/

namespace A143668.P384838417340316163
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.goldenRatio * (n + 1 : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (A020639 (n + 2))

end

end A143668.P384838417340316163

namespace A143668

/-- `Δ[floor(ϕ*(n+1))]%A020639(n+2)` -/
def P384838417340316163.Spec : Prop :=
  ∀ n, P384838417340316163.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P7911099614614037525

`A014675(n)%A010693(n)`
-/

namespace A143668.P7911099614614037525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014675 n) (A010693 n)

end

end A143668.P7911099614614037525

namespace A143668

/-- `A014675(n)%A010693(n)` -/
def P7911099614614037525.Spec : Prop :=
  ∀ n, P7911099614614037525.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P1417530181450879573

`A287659(n+1)%A266722(n)`
-/

namespace A143668.P1417530181450879573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A287659 (n + 1)) (A266722 n)

end

end A143668.P1417530181450879573

namespace A143668

/-- `A287659(n+1)%A266722(n)` -/
def P1417530181450879573.Spec : Prop :=
  ∀ n, P1417530181450879573.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P6024951297584481467

`A184154(Δ[or(1, n)+A003622(n+1)+1])`
-/

namespace A143668.P6024951297584481467
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lor 1 n : ℤ) + (A003622 (n + 1) + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184154 (f1 (n + 1) - f1 n).toNat

end

end A143668.P6024951297584481467

namespace A143668

/-- `A184154(Δ[or(1, n)+A003622(n+1)+1])` -/
def P6024951297584481467.Spec : Prop :=
  ∀ n, P6024951297584481467.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P15990371299048203304

`A098178(A287659(n+1))`
-/

namespace A143668.P15990371299048203304
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098178 (A287659 (n + 1)).toNat

end

end A143668.P15990371299048203304

namespace A143668

/-- `A098178(A287659(n+1))` -/
def P15990371299048203304.Spec : Prop :=
  ∀ n, P15990371299048203304.a n = A143668 (n + 1)

end A143668

/-! ## A143668.P6235531471804871763

`A199208(n)%A194584(n+1)`
-/

namespace A143668.P6235531471804871763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199208 n) (A194584 (n + 1))

end

end A143668.P6235531471804871763

namespace A143668

/-- `A199208(n)%A194584(n+1)` -/
def P6235531471804871763.Spec : Prop :=
  ∀ n, P6235531471804871763.a n = A143668 (n + 1)

end A143668

/-!
# A143669: a(n) = binomial((n+1)^2, n) / (n+1)^2.

The programs for A143669, the canonical program `A143669.P9687393704276041396` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143669 has offset 0).

The definition of A143669 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143669.P9687393704276041396

`C((n+1)², n)/(n+1)²`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143669

/-- `C((n+1)², n)/(n+1)²` -/
def P9687393704276041396.Spec : Prop :=
  ∀ n, P9687393704276041396.a n = (A143669 n : ℚ)

end A143669

/-! ## A143669.P15039982336898387332

`A091144(n+1)/(n+1)`
-/

namespace A143669.P15039982336898387332
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091144 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A143669.P15039982336898387332

namespace A143669

/-- `A091144(n+1)/(n+1)` -/
def P15039982336898387332.Spec : Prop :=
  ∀ n, P15039982336898387332.a n = (A143669 n : ℚ)

end A143669

/-! ## A143669.P52222824640140361

`A227469(n)/(2*n+1)`
-/

namespace A143669.P52222824640140361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A227469 n : ℚ) / (2 * n + 1 : ℚ)

end

end A143669.P52222824640140361

namespace A143669

/-- `A227469(n)/(2*n+1)` -/
def P52222824640140361.Spec : Prop :=
  ∀ n, P52222824640140361.a n = (A143669 n : ℚ)

end A143669

/-! ## A143669.P1336615852293643820

`1/∑[2*n+1]*C(∑[2*n+1], n)`
-/

namespace A143669.P1336615852293643820
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) * (Nat.choose (∑ j ∈ Finset.range (n + 1), f2 j) n : ℚ)

end

end A143669.P1336615852293643820

namespace A143669

/-- `1/∑[2*n+1]*C(∑[2*n+1], n)` -/
def P1336615852293643820.Spec : Prop :=
  ∀ n, P1336615852293643820.a n = (A143669 n : ℚ)

end A143669

/-! ## A143669.P8614384206461957834

`A070780(n)/(n+1)²`
-/

namespace A143669.P8614384206461957834
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A070780 n : ℚ) / ((n + 1) ^ 2 : ℚ)

end

end A143669.P8614384206461957834

namespace A143669

/-- `A070780(n)/(n+1)²` -/
def P8614384206461957834.Spec : Prop :=
  ∀ n, P8614384206461957834.a n = (A143669 n : ℚ)

end A143669

/-!
# A143670: Array of higher spin alternating sign matrices, read by antidiagonals.

The programs for A143670, there is no canonical definition to state claims against.
-/

/-! ## A143670.P35955841089097892

`A342790(A125860(n))`
-/

namespace A143670.P35955841089097892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342790 (A125860 n).toNat

end

end A143670.P35955841089097892

/-! ## A143670.P13273652309489853858

`A010407(A142589(n))+1`
-/

namespace A143670.P13273652309489853858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010407 (A142589 n).toNat + 1

end

end A143670.P13273652309489853858

/-! ## A143670.P15316268566477546890

`A180121(A142589(n)+1)`
-/

namespace A143670.P15316268566477546890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180121 (A142589 n + 1).toNat

end

end A143670.P15316268566477546890

/-! ## A143670.P17777251812650289529

`A191989(A125860(n))+A109223(n)`
-/

namespace A143670.P17777251812650289529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191989 (A125860 n).toNat + A109223 n

end

end A143670.P17777251812650289529

/-! ## A143670.P7997094507850426633

`A337495(A047884(n+1)+1)`
-/

namespace A143670.P7997094507850426633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337495 (A047884 (n + 1) + 1).toNat

end

end A143670.P7997094507850426633

/-!
# A143671: Number of terms in A144688 of length n.

The programs for A143671, there is no canonical definition to state claims against.
-/

/-! ## A143671.P4467828868785927028

`A063945(n+1)/Δ[A180632(n)]`
-/

namespace A143671.P4467828868785927028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180632 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A063945 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A143671.P4467828868785927028

/-!
# A143673: Number of antichains in the poset of Dyck paths ordered by inclusion.

The programs for A143673, there is no canonical definition to state claims against.
-/

/-! ## A143673.P8204364278746329187

`A286926(A262613(a(n-1)))` with `a(0)=2, a(1)=2`
-/

namespace A143673.P8204364278746329187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2] fun n a =>
  A286926 (A262613 (a (n - 1)).toNat).toNat

end

end A143673.P8204364278746329187

/-! ## A143673.P12156320692625063974

`A122893(A122889(n))+A000105(n)`
-/

namespace A143673.P12156320692625063974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122893 (A122889 n).toNat + A000105 n

end

end A143673.P12156320692625063974

/-!
# A143674: Number of maximal antichains in the poset of Dyck paths ordered by inclusion.

The programs for A143674, there is no canonical definition to state claims against.
-/

/-! ## A143674.P11358910500370098236

`A263837(a(n-1)²)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A143674.P11358910500370098236
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  A263837 (a (n - 1) ^ 2).toNat

end

end A143674.P11358910500370098236

/-! ## A143674.P5279588139141340821

`A119745(A148286(n))`
-/

namespace A143674.P5279588139141340821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119745 (A148286 n).toNat

end

end A143674.P5279588139141340821

/-!
# A143677: ( 1, 2, 3, 2^2, 5, 2*3, 7, 2^3, 3^2, 2*5, 11, 2^2*3, 13,..) becomes (abs (1-2, 3-2, 2-5, 2-3, 7-2, 3-3, 2-2, 5-11, 2-2, 3-13,..)).

The programs for A143677, there is no canonical definition to state claims against.
-/

/-! ## A143677.P8585306291760796812

`abs(A348477(2*n+1)-A348477(2*(n+1)))`
-/

namespace A143677.P8585306291760796812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A348477 (2 * n + 1) - A348477 (2 * (n + 1))|

end

end A143677.P8585306291760796812

/-! ## A143677.P9657587498553166485

`A056737(A348477(2*(n+1))*A348477(2*n+1))`
-/

namespace A143677.P9657587498553166485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056737 (A348477 (2 * (n + 1)) * A348477 (2 * n + 1)).toNat

end

end A143677.P9657587498553166485

/-! ## A143677.P6614865351819401251

`A056737(A141257(1+n))`
-/

namespace A143677.P6614865351819401251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056737 (A141257 (1 + n)).toNat

end

end A143677.P6614865351819401251

/-!
# A143680: a(n) = (prime(n)^3 - prime(n^3))/2.

The programs for A143680, the canonical program `A143680.P17869172148349029825` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143680 has offset 1).

The definition of A143680 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143680.P17869172148349029825

`(A000040(n+1)^3-A000040((n+1)^3))/2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143680

/-- `(A000040(n+1)^3-A000040((n+1)^3))/2` -/
def P17869172148349029825.Spec : Prop :=
  ∀ n, P17869172148349029825.a n = (A143680 (n + 1) : ℚ)

end A143680

/-! ## A143680.P12832317120798369635

`(A030078(n+1)-A055875(n+1))/2`
-/

namespace A143680.P12832317120798369635
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030078 (n + 1) - A055875 (n + 1) : ℚ) / 2

end

end A143680.P12832317120798369635

namespace A143680

/-- `(A030078(n+1)-A055875(n+1))/2` -/
def P12832317120798369635.Spec : Prop :=
  ∀ n, P12832317120798369635.a n = (A143680 (n + 1) : ℚ)

end A143680

/-! ## A143680.P4648092773458946613

`(A000578(A000040(n+1))-A055875(n+1))/2`
-/

namespace A143680.P4648092773458946613
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000578 (A000040 (n + 1)).toNat - A055875 (n + 1) : ℚ) / 2

end

end A143680.P4648092773458946613

namespace A143680

/-- `(A000578(A000040(n+1))-A055875(n+1))/2` -/
def P4648092773458946613.Spec : Prop :=
  ∀ n, P4648092773458946613.a n = (A143680 (n + 1) : ℚ)

end A143680

/-! ## A143680.P12223008967894902554

`(A291542(n+1)+A291541(n+1))/2`
-/

namespace A143680.P12223008967894902554
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291542 (n + 1) + A291541 (n + 1) : ℚ) / 2

end

end A143680.P12223008967894902554

namespace A143680

/-- `(A291542(n+1)+A291541(n+1))/2` -/
def P12223008967894902554.Spec : Prop :=
  ∀ n, P12223008967894902554.a n = (A143680 (n + 1) : ℚ)

end A143680

/-! ## A143680.P6822517184505273205

`(A127917(n+1)-A214612(n+1))/2`
-/

namespace A143680.P6822517184505273205
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127917 (n + 1) - A214612 (n + 1) : ℚ) / 2

end

end A143680.P6822517184505273205

namespace A143680

/-- `(A127917(n+1)-A214612(n+1))/2` -/
def P6822517184505273205.Spec : Prop :=
  ∀ n, P6822517184505273205.a n = (A143680 (n + 1) : ℚ)

end A143680

/-! ## A143680.P9140097304848456730

`A262199(n+1)/2`
-/

namespace A143680.P9140097304848456730
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A262199 (n + 1) : ℚ) / 2

end

end A143680.P9140097304848456730

namespace A143680

/-- `A262199(n+1)/2` -/
def P9140097304848456730.Spec : Prop :=
  ∀ n, P9140097304848456730.a n = (A143680 (n + 1) : ℚ)

end A143680

/-!
# A143682: a(n) = (prime(n)^4 - prime(n^4))/2, where prime(n) is the n-th prime.

The programs for A143682, the canonical program `A143682.P2911497752622953111` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143682 has offset 1).

The definition of A143682 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143682.P2911497752622953111

`(A000040(n+1)^4-A000040((n+1)^4))/2`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143682

/-- `(A000040(n+1)^4-A000040((n+1)^4))/2` -/
def P2911497752622953111.Spec : Prop :=
  ∀ n, P2911497752622953111.a n = (A143682 (n + 1) : ℚ)

end A143682

/-! ## A143682.P1148182830602660333

`(A030514(n+1)-A109791(n+1))/2`
-/

namespace A143682.P1148182830602660333
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A030514 (n + 1) - A109791 (n + 1) : ℚ) / 2

end

end A143682.P1148182830602660333

namespace A143682

/-- `(A030514(n+1)-A109791(n+1))/2` -/
def P1148182830602660333.Spec : Prop :=
  ∀ n, P1148182830602660333.a n = (A143682 (n + 1) : ℚ)

end A143682

/-!
# A143683: Pascal-(1,8,1) array.

The programs for A143683, the canonical program `A143683.P17228305695993207765` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143683 has offset 0).

The definition of A143683 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143683.P17228305695993207765

`T(n-1,k)+8*T(n-2,k-1)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143683

/-- `T(n-1,k)+8*T(n-2,k-1)+T(n-1,k-1)` -/
def P17228305695993207765.Spec : Prop :=
  ∀ n, (P17228305695993207765.a n : ℤ) = A143683 n

theorem P17228305695993207765.correct : P17228305695993207765.Spec := by
  intro n
  simp only [A143683]

end A143683

/-! ## A143683.P8158986936321549972

`A037475(A000188(A081581(n)²))`
-/

namespace A143683.P8158986936321549972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A037475 (A000188 (A081581 n ^ 2).toNat).toNat

end

end A143683.P8158986936321549972

namespace A143683

/-- `A037475(A000188(A081581(n)²))` -/
def P8158986936321549972.Spec : Prop :=
  ∀ n, P8158986936321549972.a n = A143683 n

end A143683

/-!
# A143684: a(0) = a(1) = 0; thereafter a(n) = 2*a(n-1)*a(n-2) + 1.

The programs for A143684, the canonical program `A143684.P12425716329374048392` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143684 has offset 0).

The definition of A143684 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)*a(n-2)+1` (program `A143684.P12425716329374048392`, by `A143684.P12425716329374048392.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143684.P12425716329374048392

`2*a(n-1)*a(n-2)+1` with `a(0)=0, a(1)=0`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143684

/-- `2*a(n-1)*a(n-2)+1` -/
def P12425716329374048392.Spec : Prop :=
  ∀ n, (P12425716329374048392.a n : ℤ) = A143684 n

theorem P12425716329374048392.correct : P12425716329374048392.Spec := by
  intro n
  simp only [A143684]

end A143684

/-! ## A143684.P5454559411665411418

`1+2*a(n-1)*a(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A143684.P5454559411665411418
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  1 + 2 * (a (n - 1) * a (n - 2))

end

end A143684.P5454559411665411418

namespace A143684

/-- `1+2*a(n-1)*a(n-2)` -/
def P5454559411665411418.Spec : Prop :=
  ∀ n, (P5454559411665411418.a n : ℤ) = A143684 n

/-- Found by the tactic `unfold_ring`. -/
theorem P5454559411665411418.correct : P5454559411665411418.Spec := by
  intro n
  simp only [A143684, Nat.add_sub_cancel, A143684.P5454559411665411418.a, A143684.P12425716329374048392.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143684

/-! ## A143684.P6155020921269223745

`or(1, 2*a(n-2)*a(n-1))` with `a(0)=0, a(1)=0`
-/

namespace A143684.P6155020921269223745
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  Nat.lor 1 (2 * a (n - 2) * a (n - 1))

end

end A143684.P6155020921269223745

namespace A143684

/-- `or(1, 2*a(n-2)*a(n-1))` -/
def P6155020921269223745.Spec : Prop :=
  ∀ n, (P6155020921269223745.a n : ℤ) = A143684 n

end A143684

/-! ## A143684.P7073661206053642760

`lcm(lcm(2, a(n-1)), a(n-2))+1` with `a(0)=0, a(1)=0`
-/

namespace A143684.P7073661206053642760
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0] fun n a =>
  Nat.lcm (Nat.lcm 2 (a (n - 1))) (a (n - 2)) + 1

end

end A143684.P7073661206053642760

namespace A143684

/-- `lcm(lcm(2, a(n-1)), a(n-2))+1` -/
def P7073661206053642760.Spec : Prop :=
  ∀ n, (P7073661206053642760.a n : ℤ) = A143684 n

end A143684

/-! ## A143684.P13759448365068167

`xor(1, 2*a(n-1)*a(n-2))` with `a(0)=0, a(1)=0, a(2)=1`
-/

namespace A143684.P13759448365068167
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1] fun n a =>
  Nat.xor 1 (2 * a (n - 1) * a (n - 2))

end

end A143684.P13759448365068167

namespace A143684

/-- `xor(1, 2*a(n-1)*a(n-2))` -/
def P13759448365068167.Spec : Prop :=
  ∀ n, (P13759448365068167.a n : ℤ) = A143684 n

end A143684

/-!
# A143685: Pascal-(1,9,1) array.

The programs for A143685, the canonical program `A143685.P5051098904799179831` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143685 has offset 0).

The definition of A143685 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143685.P5051098904799179831

`T(n-1,k)+9*T(n-2,k-1)+T(n-1,k-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143685

/-- `T(n-1,k)+9*T(n-2,k-1)+T(n-1,k-1)` -/
def P5051098904799179831.Spec : Prop :=
  ∀ n, (P5051098904799179831.a n : ℤ) = A143685 n

theorem P5051098904799179831.correct : P5051098904799179831.Spec := by
  intro n
  simp only [A143685]

end A143685

/-! ## A143685.P4973435229367909604

`A007095(A143683(n)%A155573(2*(n+1)))`
-/

namespace A143685.P4973435229367909604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (Int.tmod (A143683 n) (A155573 (2 * (n + 1)))).toNat

end

end A143685.P4973435229367909604

namespace A143685

/-- `A007095(A143683(n)%A155573(2*(n+1)))` -/
def P4973435229367909604.Spec : Prop :=
  ∀ n, P4973435229367909604.a n = A143685 n

end A143685

/-! ## A143685.P14338116547245338499

`A007095(A143683(n)%A236371(n+1))`
-/

namespace A143685.P14338116547245338499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007095 (Int.tmod (A143683 n) (A236371 (n + 1))).toNat

end

end A143685.P14338116547245338499

namespace A143685

/-- `A007095(A143683(n)%A236371(n+1))` -/
def P14338116547245338499.Spec : Prop :=
  ∀ n, P14338116547245338499.a n = A143685 n

end A143685

/-! ## A143685.P4751907094330214902

`A007093(A081581(n)%A369333(3*n+4))`
-/

namespace A143685.P4751907094330214902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007093 (Int.tmod (A081581 n) (A369333 (3 * n + 4))).toNat

end

end A143685.P4751907094330214902

namespace A143685

/-- `A007093(A081581(n)%A369333(3*n+4))` -/
def P4751907094330214902.Spec : Prop :=
  ∀ n, P4751907094330214902.a n = A143685 n

end A143685

/-!
# A143689: a(n) = (3*n^2 - n + 2)/2.

The programs for A143689, the canonical program `A143689.P2779484328448269126` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143689 has offset 0).

The definition of A143689 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(3*n²-n+2)/2` (program `A143689.P13664368195750441955`, by `A143689.P13664368195750441955.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143689.P2779484328448269126

`C(n, 2)+n²+1`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143689

/-- `C(n, 2)+n²+1` -/
def P2779484328448269126.Spec : Prop :=
  ∀ n, (P2779484328448269126.a n : ℤ) = A143689 n

theorem P2779484328448269126.correct : P2779484328448269126.Spec := by
  intro n
  simp only [A143689]

end A143689

/-! ## A143689.P14975539179254959809

`ogf((1-x+3x^2)/(1-3x+3x^2-x^3))`
-/

namespace A143689.P14975539179254959809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3] [1, -3, 3, -1] n

end

end A143689.P14975539179254959809

namespace A143689

/-- `ogf((1-x+3x^2)/(1-3x+3x^2-x^3))` -/
def P14975539179254959809.Spec : Prop :=
  ∀ n, P14975539179254959809.a n = A143689 n

/-- Found by the tactic `generating_function`. -/
theorem P14975539179254959809.correct : P14975539179254959809.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143689, Nat.add_sub_cancel, A143689.P14975539179254959809.a, A143689.P2779484328448269126.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A143689

/-! ## A143689.P13664368195750441955

`(3*n²-n+2)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A143689.P13664368195750441955
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((3 * n ^ 2 : ℤ) - (n : ℤ) + 2 : ℚ) / 2

end

end A143689.P13664368195750441955

namespace A143689

/-- `(3*n²-n+2)/2` -/
def P13664368195750441955.Spec : Prop :=
  ∀ n, P13664368195750441955.a n = (A143689 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P13664368195750441955.correct : P13664368195750441955.Spec := by
  intro n
  simp only [A143689, Nat.add_sub_cancel, A143689.P13664368195750441955.a, A143689.P2779484328448269126.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143689

/-! ## A143689.P6347641128375614393

`a(n-1)+3*n-2` with `a(0)=1`
-/

namespace A143689.P6347641128375614393
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (3 * n : ℤ) - 2

end

end A143689.P6347641128375614393

namespace A143689

/-- `a(n-1)+3*n-2` -/
def P6347641128375614393.Spec : Prop :=
  ∀ n, P6347641128375614393.a n = A143689 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6347641128375614393.correct : P6347641128375614393.Spec := by
  sequence_tactic Tactics.keepers_merged [A143689] [A143689.P6347641128375614393.a, A143689.P2779484328448269126.a] []

end A143689

/-! ## A143689.P2976425911385874170

`A000326(n+1)-3*n`
-/

namespace A143689.P2976425911385874170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000326 (n + 1) - (3 * n : ℤ)

end

end A143689.P2976425911385874170

namespace A143689

/-- `A000326(n+1)-3*n` -/
def P2976425911385874170.Spec : Prop :=
  ∀ n, P2976425911385874170.a n = A143689 n

/-- Found by the tactic `unfold_references`. -/
theorem P2976425911385874170.correct : P2976425911385874170.Spec := by
  intro n
  simp only [A143689, Nat.add_sub_cancel, A143689.P2976425911385874170.a, A143689.P2779484328448269126.a, A000326, A000326.P15785277619453972366.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143689

/-! ## A143689.P403751362212303617

`A152947(n+1)+A000290(n)`
-/

namespace A143689.P403751362212303617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152947 (n + 1) + A000290 n

end

end A143689.P403751362212303617

namespace A143689

/-- `A152947(n+1)+A000290(n)` -/
def P403751362212303617.Spec : Prop :=
  ∀ n, P403751362212303617.a n = A143689 n

/-- Found by the tactic `unfold_references`. -/
theorem P403751362212303617.correct : P403751362212303617.Spec := by
  intro n
  simp only [A143689, Nat.add_sub_cancel, A143689.P403751362212303617.a, A143689.P2779484328448269126.a, A000290, A000290.P12206242496348924484.a, A152947, A152947.P16367813442806996368.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143689

/-! ## A143689.P16177441371325817217

`∑[a(n-1)+3]` with `a(0)=1, a(1)=1`
-/

namespace A143689.P16177441371325817217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  f1 (n - 1) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143689.P16177441371325817217

namespace A143689

/-- `∑[a(n-1)+3]` -/
def P16177441371325817217.Spec : Prop :=
  ∀ n, (P16177441371325817217.a n : ℤ) = A143689 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16177441371325817217.correct : P16177441371325817217.Spec := by
  sequence_tactic Tactics.keepers_merged [A143689] [A143689.P16177441371325817217.f1, A143689.P16177441371325817217.a, A143689.P2779484328448269126.a] []

end A143689

/-! ## A143689.P15684299046027061987

`3*C(n, 2)+n+1`
-/

namespace A143689.P15684299046027061987
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * Nat.choose n 2 + (n + 1)

end

end A143689.P15684299046027061987

namespace A143689

/-- `3*C(n, 2)+n+1` -/
def P15684299046027061987.Spec : Prop :=
  ∀ n, (P15684299046027061987.a n : ℤ) = A143689 n

/-- Found by the tactic `unfold_references`. -/
theorem P15684299046027061987.correct : P15684299046027061987.Spec := by
  intro n
  simp only [A143689, Nat.add_sub_cancel, A143689.P15684299046027061987.a, A143689.P2779484328448269126.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143689

/-! ## A143689.P5369107947156984641

`∑[abs(2-floor(3/acot(n)))]`
-/

namespace A143689.P5369107947156984641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - ⌊3 / SequenceMachineLib.acot (n : ℝ)⌋|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143689.P5369107947156984641

namespace A143689

/-- `∑[abs(2-floor(3/acot(n)))]` -/
def P5369107947156984641.Spec : Prop :=
  ∀ n, P5369107947156984641.a n = A143689 n

end A143689

/-! ## A143689.P13763927858761785300

`∑[ogf((1-x+3x^2)/(1-2x+x^2))]`
-/

namespace A143689.P13763927858761785300
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 3] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143689.P13763927858761785300

namespace A143689

/-- `∑[ogf((1-x+3x^2)/(1-2x+x^2))]` -/
def P13763927858761785300.Spec : Prop :=
  ∀ n, P13763927858761785300.a n = A143689 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13763927858761785300.correct : P13763927858761785300.Spec := by
  sequence_tactic Tactics.keepers_merged [A143689] [A143689.P13763927858761785300.f1, A143689.P13763927858761785300.a, A143689.P2779484328448269126.a] []

end A143689

/-! ## A143689.P9098927441085053377

`3-∑[a(n-1)-3]` with `a(0)=2`
-/

namespace A143689.P9098927441085053377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f1 (n - 1) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143689.P9098927441085053377

namespace A143689

/-- `3-∑[a(n-1)-3]` -/
def P9098927441085053377.Spec : Prop :=
  ∀ n, P9098927441085053377.a n = A143689 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9098927441085053377.correct : P9098927441085053377.Spec := by
  sequence_tactic Tactics.keepers_merged [A143689] [A143689.P9098927441085053377.f1, A143689.P9098927441085053377.a, A143689.P2779484328448269126.a] []

end A143689

/-! ## A143689.P4772975481840443289

`3*n-(2-a(n-1))` with `a(0)=1`
-/

namespace A143689.P4772975481840443289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (3 * n : ℤ) - (2 - a (n - 1))

end

end A143689.P4772975481840443289

namespace A143689

/-- `3*n-(2-a(n-1))` -/
def P4772975481840443289.Spec : Prop :=
  ∀ n, P4772975481840443289.a n = A143689 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4772975481840443289.correct : P4772975481840443289.Spec := by
  sequence_tactic Tactics.keepers_merged [A143689] [A143689.P4772975481840443289.a, A143689.P2779484328448269126.a] []

end A143689

/-! ## A143689.P10341377940337322550

`∑[3*(2*n)%(n+1)+1]`
-/

namespace A143689.P10341377940337322550
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (2 * n % (n + 1)) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143689.P10341377940337322550

namespace A143689

/-- `∑[3*(2*n)%(n+1)+1]` -/
def P10341377940337322550.Spec : Prop :=
  ∀ n, (P10341377940337322550.a n : ℤ) = A143689 n

end A143689

/-! ## A143689.P12147344652119119084

`a(n-1)-2+n+n+n` with `a(0)=1`
-/

namespace A143689.P12147344652119119084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) - 2 + (n : ℤ) + (n : ℤ) + (n : ℤ)

end

end A143689.P12147344652119119084

namespace A143689

/-- `a(n-1)-2+n+n+n` -/
def P12147344652119119084.Spec : Prop :=
  ∀ n, P12147344652119119084.a n = A143689 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12147344652119119084.correct : P12147344652119119084.Spec := by
  sequence_tactic Tactics.keepers_merged [A143689] [A143689.P12147344652119119084.a, A143689.P2779484328448269126.a] []

end A143689

/-! ## A143689.P13206659178801789879

`Δ[(n-1)*∑[gcd(n-1, 2*(n-1))]]`
-/

namespace A143689.P13206659178801789879
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) - 1) (2 * ((n : ℤ) - 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A143689.P13206659178801789879

namespace A143689

/-- `Δ[(n-1)*∑[gcd(n-1, 2*(n-1))]]` -/
def P13206659178801789879.Spec : Prop :=
  ∀ n, P13206659178801789879.a n = A143689 n

end A143689

/-! ## A143689.P13733291548243271953

`A104249(n)-n`
-/

namespace A143689.P13733291548243271953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104249 n - (n : ℤ)

end

end A143689.P13733291548243271953

namespace A143689

/-- `A104249(n)-n` -/
def P13733291548243271953.Spec : Prop :=
  ∀ n, P13733291548243271953.a n = A143689 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13733291548243271953.correct : P13733291548243271953.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143689] [A143689.P13733291548243271953.a, A143689.P2779484328448269126.a] [A104249, A104249.P14664189962821564658.a]

end A143689

/-! ## A143689.P14585772047473026670

`∑[abs(A112335(n))]`
-/

namespace A143689.P14585772047473026670
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A112335 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143689.P14585772047473026670

namespace A143689

/-- `∑[abs(A112335(n))]` -/
def P14585772047473026670.Spec : Prop :=
  ∀ n, P14585772047473026670.a n = A143689 n

end A143689

/-! ## A143689.P13293721998746183255

`sqrt(A100255(n))+1`
-/

namespace A143689.P13293721998746183255
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A100255 n : ℝ) + 1

end

end A143689.P13293721998746183255

namespace A143689

/-- `sqrt(A100255(n))+1` -/
def P13293721998746183255.Spec : Prop :=
  ∀ n, P13293721998746183255.a n = (A143689 n : ℝ)

end A143689

/-! ## A143689.P1377552065963300420

`A002061(n)+∑[n]`
-/

namespace A143689.P1377552065963300420
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002061 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A143689.P1377552065963300420

namespace A143689

/-- `A002061(n)+∑[n]` -/
def P1377552065963300420.Spec : Prop :=
  ∀ n, P1377552065963300420.a n = A143689 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1377552065963300420.correct : P1377552065963300420.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143689] [A143689.P1377552065963300420.f1, A143689.P1377552065963300420.a, A143689.P2779484328448269126.a] [A002061, A002061.P13016590216674735232.a]

end A143689

/-! ## A143689.P15647612597752252250

`A058331(n)-∑[n]`
-/

namespace A143689.P15647612597752252250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058331 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A143689.P15647612597752252250

namespace A143689

/-- `A058331(n)-∑[n]` -/
def P15647612597752252250.Spec : Prop :=
  ∀ n, P15647612597752252250.a n = A143689 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15647612597752252250.correct : P15647612597752252250.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143689] [A143689.P15647612597752252250.f1, A143689.P15647612597752252250.a, A143689.P2779484328448269126.a] [A058331, A058331.P11448505833250118096.a]

end A143689

/-!
# A143690: a(n) = A007318 * [1, 6, 14, 9, 0, 0, 0, ...].

The programs for A143690, the canonical program `A143690.P3024574281317307231` is in `Seq.B001.C007`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143690 has offset 0).

The definition of A143690 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A143690.P4636339440782272029

`ogf((1+3x+5x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A143690.P4636339440782272029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5] [1, -4, 6, -4, 1] n

end

end A143690.P4636339440782272029

namespace A143690

/-- `ogf((1+3x+5x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P4636339440782272029.Spec : Prop :=
  ∀ n, P4636339440782272029.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4636339440782272029.correct : P4636339440782272029.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P4636339440782272029.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a]

end A143690

/-! ## A143690.P5739712565372602974

`(n+1)*(3*n²+2*n+2)/2`
-/

namespace A143690.P5739712565372602974
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (3 * n ^ 2 + 2 * n + 2) : ℚ) / 2

end

end A143690.P5739712565372602974

namespace A143690

/-- `(n+1)*(3*n²+2*n+2)/2` -/
def P5739712565372602974.Spec : Prop :=
  ∀ n, P5739712565372602974.a n = (A143690 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P5739712565372602974.correct : P5739712565372602974.Spec := by
  intro n
  simp only [A143690, Nat.add_sub_cancel, A143690.P5739712565372602974.a, A143690.P3024574281317307231.a, A000326, A000326.P15785277619453972366.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143690

/-! ## A143690.P3024574281317307231

`A000326(n+1)+(n+1)*A000326(n)`

The canonical program, it is in `Seq.B001.C007`.
-/

namespace A143690

/-- `A000326(n+1)+(n+1)*A000326(n)` -/
def P3024574281317307231.Spec : Prop :=
  ∀ n, P3024574281317307231.a n = A143690 n

theorem P3024574281317307231.correct : P3024574281317307231.Spec := by
  intro n
  simp only [A143690]

end A143690

/-! ## A143690.P12991158700210422300

`∑[∑[9+a(n-1)]]` with `a(0)=1, a(1)=5`
-/

namespace A143690.P12991158700210422300
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f2 =>
  9 + f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P12991158700210422300

namespace A143690

/-- `∑[∑[9+a(n-1)]]` -/
def P12991158700210422300.Spec : Prop :=
  ∀ n, (P12991158700210422300.a n : ℤ) = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12991158700210422300.correct : P12991158700210422300.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P12991158700210422300.f2, A143690.P12991158700210422300.f1, A143690.P12991158700210422300.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a]

end A143690

/-! ## A143690.P13063307819931527184

`∑[Δ[n²]+C(3*n, 2)]`
-/

namespace A143690.P13063307819931527184
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℤ) - (f2 n : ℤ) + (Nat.choose (3 * n) 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P13063307819931527184

namespace A143690

/-- `∑[Δ[n²]+C(3*n, 2)]` -/
def P13063307819931527184.Spec : Prop :=
  ∀ n, P13063307819931527184.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13063307819931527184.correct : P13063307819931527184.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P13063307819931527184.f2, A143690.P13063307819931527184.f1, A143690.P13063307819931527184.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a]

end A143690

/-! ## A143690.P17776022945088301672

`∑[∑{#}[2, C(3*n, #)]-n]`
-/

namespace A143690.P17776022945088301672
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f2 n + 1), Nat.choose (3 * n) k : ℕ) : ℤ) - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P17776022945088301672

namespace A143690

/-- `∑[∑{#}[2, C(3*n, #)]-n]` -/
def P17776022945088301672.Spec : Prop :=
  ∀ n, P17776022945088301672.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17776022945088301672.correct : P17776022945088301672.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P17776022945088301672.f2, A143690.P17776022945088301672.f1, A143690.P17776022945088301672.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a]

end A143690

/-! ## A143690.P11719987018507055323

`∑[∑[ogf((1+3x+5x^2)/(1-2x+x^2))]]`
-/

namespace A143690.P11719987018507055323
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 5] [1, -2, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P11719987018507055323

namespace A143690

/-- `∑[∑[ogf((1+3x+5x^2)/(1-2x+x^2))]]` -/
def P11719987018507055323.Spec : Prop :=
  ∀ n, P11719987018507055323.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11719987018507055323.correct : P11719987018507055323.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P11719987018507055323.f2, A143690.P11719987018507055323.f1, A143690.P11719987018507055323.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a]

end A143690

/-! ## A143690.P9237183125965300842

`∑[5-∑[a(n-1)-9]]` with `a(0)=4`
-/

namespace A143690.P9237183125965300842
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  f2 (n - 1) - 9

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P9237183125965300842

namespace A143690

/-- `∑[5-∑[a(n-1)-9]]` -/
def P9237183125965300842.Spec : Prop :=
  ∀ n, P9237183125965300842.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9237183125965300842.correct : P9237183125965300842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P9237183125965300842.f2, A143690.P9237183125965300842.f1, A143690.P9237183125965300842.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a]

end A143690

/-! ## A143690.P3037434309381409377

`(n+1)²+∑[C(3*n, 2)]`
-/

namespace A143690.P3037434309381409377
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 * n) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) ^ 2 + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P3037434309381409377

namespace A143690

/-- `(n+1)²+∑[C(3*n, 2)]` -/
def P3037434309381409377.Spec : Prop :=
  ∀ n, (P3037434309381409377.a n : ℤ) = A143690 n

end A143690

/-! ## A143690.P7691796873517433035

`(3*n+2)*C(n+1, 2)+1+n`
-/

namespace A143690.P7691796873517433035
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (3 * n + 2) * Nat.choose (n + 1) 2 + 1 + n

end

end A143690.P7691796873517433035

namespace A143690

/-- `(3*n+2)*C(n+1, 2)+1+n` -/
def P7691796873517433035.Spec : Prop :=
  ∀ n, (P7691796873517433035.a n : ℤ) = A143690 n

/-- Found by the tactic `unfold_references`. -/
theorem P7691796873517433035.correct : P7691796873517433035.Spec := by
  intro n
  simp only [A143690, Nat.add_sub_cancel, A143690.P7691796873517433035.a, A143690.P3024574281317307231.a, A000326, A000326.P15785277619453972366.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143690

/-! ## A143690.P3199121078608933502

`lcm(2*n+1, ∑[2*n+1])-n*∑[n+2]`
-/

namespace A143690.P3199121078608933502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.lcm (2 * n + 1) (∑ j ∈ Finset.range (n + 1), f1 j) : ℤ) - ((n * (∑ j ∈ Finset.range (n + 1), f2 j) : ℕ) : ℤ)

end

end A143690.P3199121078608933502

namespace A143690

/-- `lcm(2*n+1, ∑[2*n+1])-n*∑[n+2]` -/
def P3199121078608933502.Spec : Prop :=
  ∀ n, P3199121078608933502.a n = A143690 n

end A143690

/-! ## A143690.P2358340830338473816

`∑[A006137(n)]`
-/

namespace A143690.P2358340830338473816
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006137 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P2358340830338473816

namespace A143690

/-- `∑[A006137(n)]` -/
def P2358340830338473816.Spec : Prop :=
  ∀ n, P2358340830338473816.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2358340830338473816.correct : P2358340830338473816.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P2358340830338473816.f1, A143690.P2358340830338473816.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A006137, A006137.P269046196185100711.a]

end A143690

/-! ## A143690.P4752982569293138769

`∑[A022267(n)+1]`
-/

namespace A143690.P4752982569293138769
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022267 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P4752982569293138769

namespace A143690

/-- `∑[A022267(n)+1]` -/
def P4752982569293138769.Spec : Prop :=
  ∀ n, P4752982569293138769.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4752982569293138769.correct : P4752982569293138769.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P4752982569293138769.f1, A143690.P4752982569293138769.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A022267, A022267.P13664173545083149253.a]

end A143690

/-! ## A143690.P9069727295462226125

`∑[A276819(n)+n]`
-/

namespace A143690.P9069727295462226125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276819 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P9069727295462226125

namespace A143690

/-- `∑[A276819(n)+n]` -/
def P9069727295462226125.Spec : Prop :=
  ∀ n, P9069727295462226125.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9069727295462226125.correct : P9069727295462226125.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P9069727295462226125.f1, A143690.P9069727295462226125.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A276819, A276819.P10114342423501417068.a]

end A143690

/-! ## A143690.P7227454063152629047

`∑[A038764(n)-n]`
-/

namespace A143690.P7227454063152629047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038764 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P7227454063152629047

namespace A143690

/-- `∑[A038764(n)-n]` -/
def P7227454063152629047.Spec : Prop :=
  ∀ n, P7227454063152629047.a n = A143690 n

end A143690

/-! ## A143690.P5229206318913141241

`∑[A022266(n)+n+1]`
-/

namespace A143690.P5229206318913141241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022266 n + (n + 1 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143690.P5229206318913141241

namespace A143690

/-- `∑[A022266(n)+n+1]` -/
def P5229206318913141241.Spec : Prop :=
  ∀ n, P5229206318913141241.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5229206318913141241.correct : P5229206318913141241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P5229206318913141241.f1, A143690.P5229206318913141241.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A022266, A022266.P7379945511447748601.a]

end A143690

/-! ## A143690.P8809775472185545022

`A100175(n+1)-∑[n]`
-/

namespace A143690.P8809775472185545022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100175 (n + 1) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A143690.P8809775472185545022

namespace A143690

/-- `A100175(n+1)-∑[n]` -/
def P8809775472185545022.Spec : Prop :=
  ∀ n, P8809775472185545022.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8809775472185545022.correct : P8809775472185545022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P8809775472185545022.f1, A143690.P8809775472185545022.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A100175, A100175.P7516576353575271630.a]

end A143690

/-! ## A143690.P16242906346290200729

`A005920(n)-∑[2*n]`
-/

namespace A143690.P16242906346290200729
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005920 n - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A143690.P16242906346290200729

namespace A143690

/-- `A005920(n)-∑[2*n]` -/
def P16242906346290200729.Spec : Prop :=
  ∀ n, P16242906346290200729.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16242906346290200729.correct : P16242906346290200729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P16242906346290200729.f1, A143690.P16242906346290200729.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A005920, A005920.P17017073397502979736.a]

end A143690

/-! ## A143690.P692201868990087917

`A069778(n)+n*∑[n]`
-/

namespace A143690.P692201868990087917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069778 n + ((n * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ)

end

end A143690.P692201868990087917

namespace A143690

/-- `A069778(n)+n*∑[n]` -/
def P692201868990087917.Spec : Prop :=
  ∀ n, P692201868990087917.a n = A143690 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P692201868990087917.correct : P692201868990087917.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A143690] [A143690.P692201868990087917.f1, A143690.P692201868990087917.a, A143690.P3024574281317307231.a] [A000326, A000326.P15785277619453972366.a, A069778, A069778.P902300681639061686.a]

end A143690

/-! ## A143690.P16399657458785868281

`n*A143689(n+1)+1`
-/

namespace A143690.P16399657458785868281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A143689 (n + 1) + 1

end

end A143690.P16399657458785868281

namespace A143690

/-- `n*A143689(n+1)+1` -/
def P16399657458785868281.Spec : Prop :=
  ∀ n, P16399657458785868281.a n = A143690 n

/-- Found by the tactic `unfold_references`. -/
theorem P16399657458785868281.correct : P16399657458785868281.Spec := by
  intro n
  simp only [A143690, Nat.add_sub_cancel, A143690.P16399657458785868281.a, A143690.P3024574281317307231.a, A000326, A000326.P15785277619453972366.a, A143689, A143689.P2779484328448269126.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143690

/-!
# A143691: Lexicographically earliest permutation of the natural numbers having alternating even and odd numbers of prime factors.

The programs for A143691, there is no canonical definition to state claims against.
-/

/-! ## A143691.P6675874745508858802

`fo[A143692(n+1)-1]+1`
-/

namespace A143691.P6675874745508858802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143692 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A143691.P6675874745508858802

/-! ## A143691.P1614658177554821618

`A143692(A143693(n+1))`
-/

namespace A143691.P1614658177554821618
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143692 (A143693 (n + 1)).toNat

end

end A143691.P1614658177554821618

/-! ## A143691.P9772838265841998641

`A143693(A143692(1+n))`
-/

namespace A143691.P9772838265841998641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143693 (A143692 (1 + n)).toNat

end

end A143691.P9772838265841998641

/-!
# A143692: Permutation of natural numbers: If n is k-th number with an odd number of prime divisors (counted with multiplicity) [i.e., n = A026424(k)], a(n) = 2*k, otherwise, when n is k-th number with an even number of prime divisors [i.e., n = A028260(k)], a(n) = (2*k)-1.

The programs for A143692, there is no canonical definition to state claims against.
-/

/-! ## A143692.P8473602403825423672

`fo[A143691(n+1)-1]+1`
-/

namespace A143692.P8473602403825423672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143691 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A143692.P8473602403825423672

/-! ## A143692.P11088216683320084199

`A143691(A143694(1+n))`
-/

namespace A143692.P11088216683320084199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143691 (A143694 (1 + n)).toNat

end

end A143692.P11088216683320084199

/-! ## A143692.P17678816633696015948

`A143694(A143691(1+n))`
-/

namespace A143692.P17678816633696015948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143694 (A143691 (1 + n)).toNat

end

end A143692.P17678816633696015948

/-!
# A143693: A143691(A143691(n)).

The programs for A143693, there is no canonical definition to state claims against.
-/

/-! ## A143693.P17037903333603553202

`A143691(A143691(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A143693.P17037903333603553202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143691 (A143691 (n + 1)).toNat

end

end A143693.P17037903333603553202

/-! ## A143693.P13296018209213285335

`fo[A143694(n+1)-1]+1`
-/

namespace A143693.P13296018209213285335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143694 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A143693.P13296018209213285335

/-!
# A143694: A143692(A143692(n)).

The programs for A143694, there is no canonical definition to state claims against.
-/

/-! ## A143694.P6303544924126480151

`A143692(A143692(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A143694.P6303544924126480151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143692 (A143692 (n + 1)).toNat

end

end A143694.P6303544924126480151

/-! ## A143694.P8472535149353266848

`fo[A143693(n+1)-1]+1`
-/

namespace A143694.P8472535149353266848
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143693 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A143694.P8472535149353266848

/-!
# A143697: Least square k^2 such that n^2-k^2 = p*q with p and q odd primes and p<q for n>= 4.

The programs for A143697, there is no canonical definition to state claims against.
-/

/-! ## A143697.P17029983035281085112

`A082467(4+n)²`
-/

namespace A143697.P17029983035281085112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082467 (4 + n) ^ 2

end

end A143697.P17029983035281085112

/-! ## A143697.P746575846127502778

`A082467(n+4)^2`
-/

namespace A143697.P746575846127502778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082467 (n + 4) ^ 2

end

end A143697.P746575846127502778

/-! ## A143697.P10594836167461366926

`(n+4-A078496(n+4))²`
-/

namespace A143697.P10594836167461366926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 4 : ℤ) - A078496 (n + 4)) ^ 2

end

end A143697.P10594836167461366926

/-! ## A143697.P12672647769612407859

`(4-A078587(n+4)+n)²`
-/

namespace A143697.P12672647769612407859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - A078587 (n + 4) + (n : ℤ)) ^ 2

end

end A143697.P12672647769612407859

/-! ## A143697.P7402589349031160149

`A000290(A082467(n+4))`
-/

namespace A143697.P7402589349031160149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A082467 (n + 4)).toNat

end

end A143697.P7402589349031160149

/-! ## A143697.P12737825127703665121

`A002620(2*A082467(n+4))`
-/

namespace A143697.P12737825127703665121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A082467 (n + 4)).toNat

end

end A143697.P12737825127703665121

/-! ## A143697.P492429525955381878

`A168077(2*A082467(n+4))`
-/

namespace A143697.P492429525955381878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168077 (2 * A082467 (n + 4)).toNat

end

end A143697.P492429525955381878

/-! ## A143697.P15183418065190286599

`(A078496(n+4)-A020705(n))²`
-/

namespace A143697.P15183418065190286599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078496 (n + 4) - A020705 n) ^ 2

end

end A143697.P15183418065190286599

/-! ## A143697.P5731886258711696730

`(A078587(n+4)-A020705(n))²`
-/

namespace A143697.P5731886258711696730
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A078587 (n + 4) - A020705 n) ^ 2

end

end A143697.P5731886258711696730

/-! ## A143697.P13917282681329526344

`A082467(n+4)*A082467(A020705(n))`
-/

namespace A143697.P13917282681329526344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082467 (n + 4) * A082467 (A020705 n).toNat

end

end A143697.P13917282681329526344

/-! ## A143697.P3900825672791343894

`A082467(n+4)*A082467(A078496(n+4)-A082467(n+4))`
-/

namespace A143697.P3900825672791343894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082467 (n + 4) * A082467 (A078496 (n + 4) - A082467 (n + 4)).toNat

end

end A143697.P3900825672791343894

/-! ## A143697.P9852341331262299702

`(4-A241686(n+4)+n)²`
-/

namespace A143697.P9852341331262299702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 - A241686 (n + 4) + (n : ℤ)) ^ 2

end

end A143697.P9852341331262299702

/-!
# A143698: 12 times hexagonal numbers: 12*n*(2*n-1).

The programs for A143698, the canonical program `A143698.P346745898935711225` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143698 has offset 0).

The definition of A143698 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12*n*(2*n-1)` (program `A143698.P346745898935711225`, by `A143698.P346745898935711225.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143698.P9968800261778311667

`24*n²-12*n`
-/

namespace A143698.P9968800261778311667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (24 * n ^ 2 : ℤ) - (12 * n : ℤ)

end

end A143698.P9968800261778311667

namespace A143698

/-- `24*n²-12*n` -/
def P9968800261778311667.Spec : Prop :=
  ∀ n, P9968800261778311667.a n = A143698 n

/-- Found by the tactic `unfold_ring`. -/
theorem P9968800261778311667.correct : P9968800261778311667.Spec := by
  intro n
  simp only [A143698, Nat.add_sub_cancel, A143698.P9968800261778311667.a, A143698.P346745898935711225.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A143698

/-! ## A143698.P346745898935711225

`12*n*(2*n-1)`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143698

/-- `12*n*(2*n-1)` -/
def P346745898935711225.Spec : Prop :=
  ∀ n, P346745898935711225.a n = A143698 n

theorem P346745898935711225.correct : P346745898935711225.Spec := by
  intro n
  simp only [A143698]

end A143698

/-! ## A143698.P15873709341946421569

`ogf((12x+36x^2)/(1-3x+3x^2-x^3))`
-/

namespace A143698.P15873709341946421569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 12, 36] [1, -3, 3, -1] n

end

end A143698.P15873709341946421569

namespace A143698

/-- `ogf((12x+36x^2)/(1-3x+3x^2-x^3))` -/
def P15873709341946421569.Spec : Prop :=
  ∀ n, P15873709341946421569.a n = A143698 n

/-- Found by the tactic `generating_function`. -/
theorem P15873709341946421569.correct : P15873709341946421569.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143698, Nat.add_sub_cancel, A143698.P15873709341946421569.a, A143698.P346745898935711225.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A143698

/-! ## A143698.P9234365030330359298

`12*C(2*n, 2)`
-/

namespace A143698.P9234365030330359298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  12 * Nat.choose (2 * n) 2

end

end A143698.P9234365030330359298

namespace A143698

/-- `12*C(2*n, 2)` -/
def P9234365030330359298.Spec : Prop :=
  ∀ n, (P9234365030330359298.a n : ℤ) = A143698 n

/-- Found by the tactic `unfold_references`. -/
theorem P9234365030330359298.correct : P9234365030330359298.Spec := by
  intro n
  simp only [A143698, Nat.add_sub_cancel, A143698.P9234365030330359298.a, A143698.P346745898935711225.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A143698

/-! ## A143698.P15377934592307454165

`3*record[lcm(4, n)]*n`
-/

namespace A143698.P15377934592307454165
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * n)

end

end A143698.P15377934592307454165

namespace A143698

/-- `3*record[lcm(4, n)]*n` -/
def P15377934592307454165.Spec : Prop :=
  ∀ n, (P15377934592307454165.a n : ℤ) = A143698 n

end A143698

/-! ## A143698.P10750740315248069416

`∑[a(n-1)+48]` with `a(0)=0, a(1)=12`
-/

namespace A143698.P10750740315248069416
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 12] fun n f1 =>
  f1 (n - 1) + 48

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A143698.P10750740315248069416

namespace A143698

/-- `∑[a(n-1)+48]` -/
def P10750740315248069416.Spec : Prop :=
  ∀ n, (P10750740315248069416.a n : ℤ) = A143698 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10750740315248069416.correct : P10750740315248069416.Spec := by
  sequence_tactic Tactics.keepers_merged [A143698] [A143698.P10750740315248069416.f1, A143698.P10750740315248069416.a, A143698.P346745898935711225.a] []

end A143698

/-! ## A143698.P7422243610237330275

`record[2*n*(n+1)*3^(n%2)]`
-/

namespace A143698.P7422243610237330275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * ((n + 1) * 3 ^ (n % 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143698.P7422243610237330275

namespace A143698

/-- `record[2*n*(n+1)*3^(n%2)]` -/
def P7422243610237330275.Spec : Prop :=
  ∀ n, (P7422243610237330275.a n : ℤ) = A143698 n

end A143698

/-! ## A143698.P100467952036461775

`record[2*n*(n+1)*(2*and(1, n)+1)]`
-/

namespace A143698.P100467952036461775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n * ((n + 1) * (2 * Nat.land 1 n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A143698.P100467952036461775

namespace A143698

/-- `record[2*n*(n+1)*(2*and(1, n)+1)]` -/
def P100467952036461775.Spec : Prop :=
  ∀ n, (P100467952036461775.a n : ℤ) = A143698 n

end A143698

/-! ## A143698.P8214650253733240426

`3*A152750(n)/2`
-/

namespace A143698.P8214650253733240426
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 * A152750 n : ℚ) / 2

end

end A143698.P8214650253733240426

namespace A143698

/-- `3*A152750(n)/2` -/
def P8214650253733240426.Spec : Prop :=
  ∀ n, P8214650253733240426.a n = (A143698 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P8214650253733240426.correct : P8214650253733240426.Spec := by
  intro n
  simp only [A143698, Nat.add_sub_cancel, A143698.P8214650253733240426.a, A143698.P346745898935711225.a, A152750, A152750.P9324821272604293728.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143698

/-! ## A143698.P9375955010179850790

`4*A152994(n)/3`
-/

namespace A143698.P9375955010179850790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (4 * A152994 n : ℚ) / 3

end

end A143698.P9375955010179850790

namespace A143698

/-- `4*A152994(n)/3` -/
def P9375955010179850790.Spec : Prop :=
  ∀ n, P9375955010179850790.a n = (A143698 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P9375955010179850790.correct : P9375955010179850790.Spec := by
  intro n
  simp only [A143698, Nat.add_sub_cancel, A143698.P9375955010179850790.a, A143698.P346745898935711225.a, A152994, A152994.P7052798607735396897.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143698

/-! ## A143698.P9185388565930028396

`A158673(n)%A016922(n)`
-/

namespace A143698.P9185388565930028396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A158673 n) (A016922 n)

end

end A143698.P9185388565930028396

namespace A143698

/-- `A158673(n)%A016922(n)` -/
def P9185388565930028396.Spec : Prop :=
  ∀ n, P9185388565930028396.a n = A143698 n

end A143698

/-! ## A143698.P3376700821302751685

`lcm(A008574(n), A094159(n))`
-/

namespace A143698.P3376700821302751685
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008574 n) (A094159 n)

end

end A143698.P3376700821302751685

namespace A143698

/-- `lcm(A008574(n), A094159(n))` -/
def P3376700821302751685.Spec : Prop :=
  ∀ n, (P3376700821302751685.a n : ℤ) = A143698 n

end A143698

/-! ## A143698.P9114066976637454424

`lcm(A008586(n), A152746(n))`
-/

namespace A143698.P9114066976637454424
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008586 n) (A152746 n)

end

end A143698.P9114066976637454424

namespace A143698

/-- `lcm(A008586(n), A152746(n))` -/
def P9114066976637454424.Spec : Prop :=
  ∀ n, (P9114066976637454424.a n : ℤ) = A143698 n

end A143698

/-! ## A143698.P7443039069893693922

`lcm(A008594(n), A228935(n))`
-/

namespace A143698.P7443039069893693922
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A008594 n) (A228935 n)

end

end A143698.P7443039069893693922

namespace A143698

/-- `lcm(A008594(n), A228935(n))` -/
def P7443039069893693922.Spec : Prop :=
  ∀ n, (P7443039069893693922.a n : ℤ) = A143698 n

end A143698

/-! ## A143698.P7210464447416150138

`A049598(A004273(n))`
-/

namespace A143698.P7210464447416150138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049598 (A004273 n).toNat

end

end A143698.P7210464447416150138

namespace A143698

/-- `A049598(A004273(n))` -/
def P7210464447416150138.Spec : Prop :=
  ∀ n, P7210464447416150138.a n = A143698 n

end A143698

/-! ## A143698.P12429299885182454585

`A064200(2*n)/2`
-/

namespace A143698.P12429299885182454585
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064200 (2 * n) : ℚ) / 2

end

end A143698.P12429299885182454585

namespace A143698

/-- `A064200(2*n)/2` -/
def P12429299885182454585.Spec : Prop :=
  ∀ n, P12429299885182454585.a n = (A143698 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12429299885182454585.correct : P12429299885182454585.Spec := by
  intro n
  simp only [A143698, Nat.add_sub_cancel, A143698.P12429299885182454585.a, A143698.P346745898935711225.a, A064200, A064200.P18272209519029569283.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A143698

/-! ## A143698.P16058071779722899254

`A319127(A008574(n))`
-/

namespace A143698.P16058071779722899254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319127 (A008574 n).toNat

end

end A143698.P16058071779722899254

namespace A143698

/-- `A319127(A008574(n))` -/
def P16058071779722899254.Spec : Prop :=
  ∀ n, P16058071779722899254.a n = A143698 n

end A143698

/-! ## A143698.P5249357538467208931

`A322462(A130824(n))`
-/

namespace A143698.P5249357538467208931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322462 (A130824 n).toNat

end

end A143698.P5249357538467208931

namespace A143698

/-- `A322462(A130824(n))` -/
def P5249357538467208931.Spec : Prop :=
  ∀ n, P5249357538467208931.a n = A143698 n

end A143698

/-! ## A143698.P948584635482453632

`A396652(4*n)`
-/

namespace A143698.P948584635482453632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396652 (4 * n)

end

end A143698.P948584635482453632

namespace A143698

/-- `A396652(4*n)` -/
def P948584635482453632.Spec : Prop :=
  ∀ n, P948584635482453632.a n = A143698 n

end A143698

/-!
# A143699: a(n) = 19*a(n-1) - 41*a(n-2) + 19*a(n-3) - a(n-4).

The programs for A143699, the canonical program `A143699.P17203194959322300068` is in `Seq.B000.C025`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A143699 has offset 0).

The definition of A143699 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `19*a(n-1)-41*a(n-2)+19*a(n-3)-a(n-4)` (program `A143699.P17203194959322300068`, by `A143699.P17203194959322300068.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A143699.P1980280638296104831

`ogf((x-x^3)/(1-19x+41x^2-19x^3+x^4))`
-/

namespace A143699.P1980280638296104831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -19, 41, -19, 1] n

end

end A143699.P1980280638296104831

namespace A143699

/-- `ogf((x-x^3)/(1-19x+41x^2-19x^3+x^4))` -/
def P1980280638296104831.Spec : Prop :=
  ∀ n, P1980280638296104831.a n = A143699 n

/-- Found by the tactic `generating_function`. -/
theorem P1980280638296104831.correct : P1980280638296104831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A143699, Nat.add_sub_cancel, A143699.P1980280638296104831.a, A143699.P17203194959322300068.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A143699

/-! ## A143699.P17203194959322300068

`19*a(n-1)-41*a(n-2)+19*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=19, a(3)=319`

The canonical program, it is in `Seq.B000.C025`.
-/

namespace A143699

/-- `19*a(n-1)-41*a(n-2)+19*a(n-3)-a(n-4)` -/
def P17203194959322300068.Spec : Prop :=
  ∀ n, P17203194959322300068.a n = A143699 n

theorem P17203194959322300068.correct : P17203194959322300068.Spec := by
  intro n
  simp only [A143699]

end A143699

