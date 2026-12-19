import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C046
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A370100: a(n) = Sum_{k=0..n} binomial(4*n,k) * binomial(2*n-k-1,n-k).

The programs for A370100, the canonical program `A370100.P12338750581485328749` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370100 has offset 0).

The definition of A370100 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370100.P12338750581485328749

`∑{#}[n, 2^#*(-1)^(n-#)*C(4*n, #)*C(3*n-#, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370100

/-- `∑{#}[n, 2^#*(-1)^(n-#)*C(4*n, #)*C(3*n-#, n-#)]` -/
def P12338750581485328749.Spec : Prop :=
  ∀ n, P12338750581485328749.a n = (A370100 n : ℚ)

end A370100

/-! ## A370100.P7900354678755524982

`A116395(∑[4*n])`
-/

namespace A370100.P7900354678755524982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116395 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370100.P7900354678755524982

namespace A370100

/-- `A116395(∑[4*n])` -/
def P7900354678755524982.Spec : Prop :=
  ∀ n, P7900354678755524982.a n = A370100 n

end A370100

/-! ## A370100.P15877655453754342071

`record[A116395(n)/A114848(2*n+1)]`
-/

namespace A370100.P15877655453754342071
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116395 n : ℚ) / (A114848 (2 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370100.P15877655453754342071

namespace A370100

/-- `record[A116395(n)/A114848(2*n+1)]` -/
def P15877655453754342071.Spec : Prop :=
  ∀ n, P15877655453754342071.a n = (A370100 n : ℚ)

end A370100

/-!
# A370101: a(n) = Sum_{k=0..n} binomial(4*n,k) * binomial(4*n-k-1,n-k).

The programs for A370101, the canonical program `A370101.P14087140931210789083` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370101 has offset 0).

The definition of A370101 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370101.P14087140931210789083

`∑{#}[n, 2^#*(-1)^(n-#)*C(4*n, #)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370101

/-- `∑{#}[n, 2^#*(-1)^(n-#)*C(4*n, #)]` -/
def P14087140931210789083.Spec : Prop :=
  ∀ n, P14087140931210789083.a n = (A370101 n : ℚ)

end A370101

/-! ## A370101.P7664165229707664451

`A112857(A139277(n))`
-/

namespace A370101.P7664165229707664451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112857 (A139277 n).toNat

end

end A370101.P7664165229707664451

namespace A370101

/-- `A112857(A139277(n))` -/
def P7664165229707664451.Spec : Prop :=
  ∀ n, P7664165229707664451.a n = A370101 n

end A370101

/-! ## A370101.P9757937228118161914

`A119258(A139276(n))`
-/

namespace A370101.P9757937228118161914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119258 (A139276 n).toNat

end

end A370101.P9757937228118161914

namespace A370101

/-- `A119258(A139276(n))` -/
def P9757937228118161914.Spec : Prop :=
  ∀ n, P9757937228118161914.a n = A370101 n

end A370101

/-! ## A370101.P11010855865045809973

`A193816(A139274(n))`
-/

namespace A370101.P11010855865045809973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193816 (A139274 n).toNat

end

end A370101.P11010855865045809973

namespace A370101

/-- `A193816(A139274(n))` -/
def P11010855865045809973.Spec : Prop :=
  ∀ n, P11010855865045809973.a n = A370101 n

end A370101

/-!
# A370102: a(n) = Sum_{k=0..n} binomial(4*n,k) * binomial(5*n-k-1,n-k).

The programs for A370102, there is no canonical definition to state claims against.
-/

/-! ## A370102.P1941857778996154942

`A110171(A139277(n))`
-/

namespace A370102.P1941857778996154942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110171 (A139277 n).toNat

end

end A370102.P1941857778996154942

/-!
# A370104: a(n) = Sum_{k=0..n} (-1)^k * binomial(2*n+k-1,k) * binomial(6*n-k-1,n-k).

The programs for A370104, there is no canonical definition to state claims against.
-/

/-! ## A370104.P17370824167721215046

`A027868(∑[A148281(2*(n+1))]+3)`
-/

namespace A370104.P17370824167721215046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A148281 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027868 (∑ j ∈ Finset.range (n + 1), f1 j + 3).toNat

end

end A370104.P17370824167721215046

/-!
# A370105: a(n) = Sum_{k=0..n} (-1)^k * binomial(n+k-1,k) * binomial(5*n-k-1,n-k).

The programs for A370105, there is no canonical definition to state claims against.
-/

/-! ## A370105.P4562044859631676446

`A380251(A365754(n))+A380229(n)`
-/

namespace A370105.P4562044859631676446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380251 (A365754 n).toNat + A380229 n

end

end A370105.P4562044859631676446

/-!
# A370106: a(n) = Sum_{k=0..n} (-1)^k * binomial(2*n,k) * binomial(3*n,n-k).

The programs for A370106, the canonical program `A370106.P15142430388145852905` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370106 has offset 0).

The definition of A370106 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `∑{#}[n, (-1)^#*C(2*n, #)*C(3*n, n-#)]` (program `A370106.P15142430388145852905`, by `A370106.P15142430388145852905.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370106.P15142430388145852905

`∑{#}[n, (-1)^#*C(2*n, #)*C(3*n, n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370106

/-- `∑{#}[n, (-1)^#*C(2*n, #)*C(3*n, n-#)]` -/
def P15142430388145852905.Spec : Prop :=
  ∀ n, P15142430388145852905.a n = A370106 n

theorem P15142430388145852905.correct : P15142430388145852905.Spec := by
  intro n
  simp only [A370106]

end A370106

/-! ## A370106.P17948070620280029299

`A146314(A062728(n))`
-/

namespace A370106.P17948070620280029299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146314 (A062728 n).toNat

end

end A370106.P17948070620280029299

namespace A370106

/-- `A146314(A062728(n))` -/
def P17948070620280029299.Spec : Prop :=
  ∀ n, P17948070620280029299.a n = A370106 n

end A370106

/-! ## A370106.P10621128357908890333

`A202480(A062725(n)+n)`
-/

namespace A370106.P10621128357908890333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202480 (A062725 n + (n : ℤ)).toNat

end

end A370106.P10621128357908890333

namespace A370106

/-- `A202480(A062725(n)+n)` -/
def P10621128357908890333.Spec : Prop :=
  ∀ n, P10621128357908890333.a n = A370106 n

end A370106

/-!
# A370107: Expansion of (1/x) * Series_Reversion( x / ((1-x)^2 * (1+x)^3) ).

The programs for A370107, the canonical program `A370107.P7455126059825174677` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370107 has offset 0).

The definition of A370107 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370107.P7455126059825174677

`1/(n+1)*∑{#}[n, (-1)^#*C(2*(n+1), #)*C(3*(n+1), n-#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370107

/-- `1/(n+1)*∑{#}[n, (-1)^#*C(2*(n+1), #)*C(3*(n+1), n-#)]` -/
def P7455126059825174677.Spec : Prop :=
  ∀ n, P7455126059825174677.a n = (A370107 n : ℚ)

end A370107

/-!
# A370109: a(n) = n^2*(2*n^2-23).

The programs for A370109, the canonical program `A370109.P5354090342612935699` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370109 has offset 1).

The definition of A370109 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)²*(2*(n+1)²-23)` (program `A370109.P5354090342612935699`, by `A370109.P5354090342612935699.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370109.P14537871343753765410

`ogf((-21+45x+45x^2-21x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A370109.P14537871343753765410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [-21, 45, 45, -21] [1, -5, 10, -10, 5, -1] n

end

end A370109.P14537871343753765410

namespace A370109

/-- `ogf((-21+45x+45x^2-21x^3)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P14537871343753765410.Spec : Prop :=
  ∀ n, P14537871343753765410.a n = A370109 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14537871343753765410.correct : P14537871343753765410.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370109, Nat.add_sub_cancel, A370109.P14537871343753765410.a, A370109.P5354090342612935699.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 5) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A370109

/-! ## A370109.P5354090342612935699

`(n+1)²*(2*(n+1)²-23)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370109

/-- `(n+1)²*(2*(n+1)²-23)` -/
def P5354090342612935699.Spec : Prop :=
  ∀ n, P5354090342612935699.a n = A370109 (n + 1)

theorem P5354090342612935699.correct : P5354090342612935699.Spec := by
  intro n
  simp only [A370109, Nat.add_sub_cancel]

end A370109

/-! ## A370109.P4654488778691916368

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=-21, a(1)=-60, a(2)=-45, a(3)=144, a(4)=675`
-/

namespace A370109.P4654488778691916368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [-21, -60, -45, 144, 675] fun n a =>
  5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)

end

end A370109.P4654488778691916368

namespace A370109

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P4654488778691916368.Spec : Prop :=
  ∀ n, P4654488778691916368.a n = A370109 (n + 1)

/-- Found by the tactic `recursion_induction`. -/
theorem P4654488778691916368.correct : P4654488778691916368.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A370109, Nat.add_sub_cancel, A370109.P4654488778691916368.a, A370109.P5354090342612935699.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A370109, Nat.add_sub_cancel, A370109.P4654488778691916368.a, A370109.P5354090342612935699.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [h1, h2, h3, h4, h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A370109

/-!
# A370110: Number of chordless cycles in the complement of the n X n antelope graph.

The programs for A370110, the canonical program `A370110.P5406800440202197177` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370110 has offset 1).

The definition of A370110 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370110.P5406800440202197177

`ogf((24x^4+132x^5+12x^6-44x^7+72x^8+112x^9-284x^10+168x^11+192x^12-152x^13-120x^14+80x^15)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370110

/-- `ogf((24x^4+132x^5+12x^6-44x^7+72x^8+112x^9-284x^10+168x^11+192x^12-152x^13-120x^14+80x^15)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P5406800440202197177.Spec : Prop :=
  ∀ n, P5406800440202197177.a n = A370110 (n + 1)

theorem P5406800440202197177.correct : P5406800440202197177.Spec := by
  intro n
  simp only [A370110, Nat.add_sub_cancel]

end A370110

/-! ## A370110.P4062911968481475778

`A193694(A152404(n)%A152371(n+1))`
-/

namespace A370110.P4062911968481475778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193694 (Int.tmod (A152404 n) (A152371 (n + 1))).toNat

end

end A370110.P4062911968481475778

namespace A370110

/-- `A193694(A152404(n)%A152371(n+1))` -/
def P4062911968481475778.Spec : Prop :=
  ∀ n, P4062911968481475778.a n = A370110 (n + 1)

end A370110

/-!
# A370114: Numbers k for which A276086(A003415(k)) is a multiple of k, where A003415 is the arithmetic derivative, and A276086 is the primorial base exp-function.

The programs for A370114, the canonical program `A370114.P9435787118305735092` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370114 has offset 1).

The definition of A370114 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 125 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370114.P9435787118305735092

`record[A369964(n)]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370114

/-- `record[A369964(n)]` -/
def P9435787118305735092.Spec : Prop :=
  ∀ n, P9435787118305735092.a n = A370114 (n + 1)

theorem P9435787118305735092.correct : P9435787118305735092.Spec := by
  intro n
  simp only [A370114, Nat.add_sub_cancel]

end A370114

/-! ## A370114.P6174859225712040939

`A000027(eq[n, A369964(n)])`
-/

namespace A370114.P6174859225712040939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A370114.P6174859225712040939

namespace A370114

/-- `A000027(eq[n, A369964(n)])` -/
def P6174859225712040939.Spec : Prop :=
  ∀ n, P6174859225712040939.a n = A370114 (n + 1)

end A370114

/-! ## A370114.P788439516387872213

`A369964(eq[n, A369964(n)])`
-/

namespace A370114.P788439516387872213
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369964 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369964 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A370114.P788439516387872213

namespace A370114

/-- `A369964(eq[n, A369964(n)])` -/
def P788439516387872213.Spec : Prop :=
  ∀ n, P788439516387872213.a n = A370114 (n + 1)

end A370114

/-! ## A370114.P5737528817426933228

`eq[1, A370116(n)]`
-/

namespace A370114.P5737528817426933228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370116 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370114.P5737528817426933228

namespace A370114

/-- `eq[1, A370116(n)]` -/
def P5737528817426933228.Spec : Prop :=
  ∀ n, (P5737528817426933228.a n : ℤ) = A370114 (n + 1)

end A370114

/-! ## A370114.P10588633148293686064

`record[gcd(n, A327859(n))]`
-/

namespace A370114.P10588633148293686064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A327859 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370114.P10588633148293686064

namespace A370114

/-- `record[gcd(n, A327859(n))]` -/
def P10588633148293686064.Spec : Prop :=
  ∀ n, (P10588633148293686064.a n : ℤ) = A370114 (n + 1)

end A370114

/-!
# A370115: Numbers k for which k is a multiple of A276086(A003415(k)), where A003415 is the arithmetic derivative, and A276086 is the primorial base exp-function.

The programs for A370115, there is no canonical definition to state claims against.
-/

/-! ## A370115.P12526246261084838861

`∩[A341518(n+1), A399379(n+1)]`
-/

namespace A370115.P12526246261084838861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341518 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399379 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370115.P12526246261084838861

/-! ## A370115.P8534669827435622137

`eq[0, A370120(n)]`
-/

namespace A370115.P8534669827435622137
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370120 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370115.P8534669827435622137

/-! ## A370115.P11879428076293583162

`eq[1, A370117(n)]`
-/

namespace A370115.P11879428076293583162
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370117 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370115.P11879428076293583162

/-! ## A370115.P12590748989037408882

`eq[1, A399377(n)]`
-/

namespace A370115.P12590748989037408882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399377 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370115.P12590748989037408882

/-!
# A370116: Numerator of n/A276086(A003415(n)), where A003415 is the arithmetic derivative, and A276086 is the primorial base exp-function.

The programs for A370116, the canonical program `A370116.P5557081367806882330` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370116 has offset 0).

The definition of A370116 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370116.P5557081367806882330

`n/A369964(n)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370116

/-- `n/A369964(n)` -/
def P5557081367806882330.Spec : Prop :=
  ∀ n, P5557081367806882330.a n = (A370116 n : ℚ)

end A370116

/-! ## A370116.P17436252607904779957

`n/gcd(n, A276086(A003415(n)))`
-/

namespace A370116.P17436252607904779957
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (n : ℤ) (A276086 (A003415 n).toNat) : ℚ)

end

end A370116.P17436252607904779957

namespace A370116

/-- `n/gcd(n, A276086(A003415(n)))` -/
def P17436252607904779957.Spec : Prop :=
  ∀ n, P17436252607904779957.a n = (A370116 n : ℚ)

end A370116

/-! ## A370116.P9483216908120797014

`n/gcd(n, A327859(n))`
-/

namespace A370116.P9483216908120797014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (Int.gcd (n : ℤ) (A327859 n) : ℚ)

end

end A370116.P9483216908120797014

namespace A370116

/-- `n/gcd(n, A327859(n))` -/
def P9483216908120797014.Spec : Prop :=
  ∀ n, P9483216908120797014.a n = (A370116 n : ℚ)

end A370116

/-! ## A370116.P9513917284906511932

`n/A327859(n)*A370117(n)`
-/

namespace A370116.P9513917284906511932
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A327859 n : ℚ) * (A370117 n : ℚ)

end

end A370116.P9513917284906511932

namespace A370116

/-- `n/A327859(n)*A370117(n)` -/
def P9513917284906511932.Spec : Prop :=
  ∀ n, P9513917284906511932.a n = (A370116 n : ℚ)

end A370116

/-! ## A370116.P17735397310490127362

`val(A001018(n), A001018(A369964(n)))`
-/

namespace A370116.P17735397310490127362
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A001018 n).toNat (A001018 (A369964 n).toNat).toNat

end

end A370116.P17735397310490127362

namespace A370116

/-- `val(A001018(n), A001018(A369964(n)))` -/
def P17735397310490127362.Spec : Prop :=
  ∀ n, (P17735397310490127362.a n : ℤ) = A370116 n

end A370116

/-!
# A370117: Denominator of n/A276086(A003415(n)), where A003415 is the arithmetic derivative, and A276086 is the primorial base exp-function.

The programs for A370117, the canonical program `A370117.P16844477080958860315` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370117 has offset 0).

The definition of A370117 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370117.P16844477080958860315

`A327859(n)/A369964(n)`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370117

/-- `A327859(n)/A369964(n)` -/
def P16844477080958860315.Spec : Prop :=
  ∀ n, P16844477080958860315.a n = (A370117 n : ℚ)

end A370117

/-! ## A370117.P9070660635680470769

`A276086(A370120(n))`
-/

namespace A370117.P9070660635680470769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 (A370120 n).toNat

end

end A370117.P9070660635680470769

namespace A370117

/-- `A276086(A370120(n))` -/
def P9070660635680470769.Spec : Prop :=
  ∀ n, P9070660635680470769.a n = A370117 n

end A370117

/-! ## A370117.P5480568808980501653

`A327859(n)/gcd(n, A276086(A003415(n)))`
-/

namespace A370117.P5480568808980501653
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A327859 n : ℚ) / (Int.gcd (n : ℤ) (A276086 (A003415 n).toNat) : ℚ)

end

end A370117.P5480568808980501653

namespace A370117

/-- `A327859(n)/gcd(n, A276086(A003415(n)))` -/
def P5480568808980501653.Spec : Prop :=
  ∀ n, P5480568808980501653.a n = (A370117 n : ℚ)

end A370117

/-! ## A370117.P7194441115548210500

`A276086(A003415(n))/A369964(n)`
-/

namespace A370117.P7194441115548210500
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276086 (A003415 n).toNat : ℚ) / (A369964 n : ℚ)

end

end A370117.P7194441115548210500

namespace A370117

/-- `A276086(A003415(n))/A369964(n)` -/
def P7194441115548210500.Spec : Prop :=
  ∀ n, P7194441115548210500.a n = (A370117 n : ℚ)

end A370117

/-! ## A370117.P8047267497795341533

`A276076(A370120(n)%A382526(3*n+2))`
-/

namespace A370117.P8047267497795341533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276076 (Int.tmod (A370120 n) (A382526 (3 * n + 2))).toNat

end

end A370117.P8047267497795341533

namespace A370117

/-- `A276076(A370120(n)%A382526(3*n+2))` -/
def P8047267497795341533.Spec : Prop :=
  ∀ n, P8047267497795341533.a n = A370117 n

end A370117

/-!
# A370118: a(n) = 1 if the arithmetic derivative of n is a multiple of 9, otherwise 0.

The programs for A370118, the canonical program `A370118.P17328300749575721600` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370118 has offset 0).

The definition of A370118 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370118.P10168580638061713329

`A359430(n)*A370122(n)`
-/

namespace A370118.P10168580638061713329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 n * A370122 n

end

end A370118.P10168580638061713329

namespace A370118

/-- `A359430(n)*A370122(n)` -/
def P10168580638061713329.Spec : Prop :=
  ∀ n, P10168580638061713329.a n = A370118 n

end A370118

/-! ## A370118.P7414196471001254116

`A370122(n)-A369658(A003415(n))`
-/

namespace A370118.P7414196471001254116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370122 n - A369658 (A003415 n).toNat

end

end A370118.P7414196471001254116

namespace A370118

/-- `A370122(n)-A369658(A003415(n))` -/
def P7414196471001254116.Spec : Prop :=
  ∀ n, P7414196471001254116.a n = A370118 n

end A370118

/-! ## A370118.P17328300749575721600

`A079978(A369669(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A370118

/-- `A079978(A369669(n))` -/
def P17328300749575721600.Spec : Prop :=
  ∀ n, P17328300749575721600.a n = A370118 n

theorem P17328300749575721600.correct : P17328300749575721600.Spec := by
  intro n
  simp only [A370118]

end A370118

/-! ## A370118.P18096897043360275855

`A267142(A003415(n))`
-/

namespace A370118.P18096897043360275855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267142 (A003415 n).toNat

end

end A370118.P18096897043360275855

namespace A370118

/-- `A267142(A003415(n))` -/
def P18096897043360275855.Spec : Prop :=
  ∀ n, P18096897043360275855.a n = A370118 n

end A370118

/-! ## A370118.P15521746516409122373

`char[A370119(n+1)]`
-/

namespace A370118.P15521746516409122373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370119 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A370118.P15521746516409122373

namespace A370118

/-- `char[A370119(n+1)]` -/
def P15521746516409122373.Spec : Prop :=
  ∀ n, (P15521746516409122373.a n : ℤ) = A370118 n

end A370118

/-! ## A370118.P10492605381835745191

`A359430(A003415(n))*A359430(n)`
-/

namespace A370118.P10492605381835745191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359430 (A003415 n).toNat * A359430 n

end

end A370118.P10492605381835745191

namespace A370118

/-- `A359430(A003415(n))*A359430(n)` -/
def P10492605381835745191.Spec : Prop :=
  ∀ n, P10492605381835745191.a n = A370118 n

end A370118

/-! ## A370118.P12346677903717590947

`A079978(A068346(n))*A359430(n)`
-/

namespace A370118.P12346677903717590947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A068346 n).toNat * A359430 n

end

end A370118.P12346677903717590947

namespace A370118

/-- `A079978(A068346(n))*A359430(n)` -/
def P12346677903717590947.Spec : Prop :=
  ∀ n, P12346677903717590947.a n = A370118 n

end A370118

/-!
# A370119: Numbers whose arithmetic derivative is a multiple of 9.

The programs for A370119, the canonical program `A370119.P13163184009623574713` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370119 has offset 1).

The definition of A370119 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5414 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370119.P17407219393401307668

`filter[root(n, 2)², A370118(#)]`
-/

namespace A370119.P17407219393401307668
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((n : ℝ) ^ (1 / (2 : ℝ))) ^ 2

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370118 (SequenceMachineLib.roundAway (f1 j)).toNat = 1) n)

end

end A370119.P17407219393401307668

namespace A370119

/-- `filter[root(n, 2)², A370118(#)]` -/
def P17407219393401307668.Spec : Prop :=
  ∀ n, P17407219393401307668.a n = (A370119 (n + 1) : ℝ)

end A370119

/-! ## A370119.P13163184009623574713

`lt[0, A370118(n)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A370119

/-- `lt[0, A370118(n)]` -/
def P13163184009623574713.Spec : Prop :=
  ∀ n, (P13163184009623574713.a n : ℤ) = A370119 (n + 1)

theorem P13163184009623574713.correct : P13163184009623574713.Spec := by
  intro n
  simp only [A370119, Nat.add_sub_cancel]

end A370119

/-! ## A370119.P2355763870313939279

`filter[A327863(n+1), A370122(#)]`
-/

namespace A370119.P2355763870313939279
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370122 (f1 j).toNat = 1) n)

end

end A370119.P2355763870313939279

namespace A370119

/-- `filter[A327863(n+1), A370122(#)]` -/
def P2355763870313939279.Spec : Prop :=
  ∀ n, P2355763870313939279.a n = A370119 (n + 1)

end A370119

/-! ## A370119.P6648110119316652476

`filter[A370123(n+1), A359430(#)]`
-/

namespace A370119.P6648110119316652476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370123 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359430 (f1 j).toNat = 1) n)

end

end A370119.P6648110119316652476

namespace A370119

/-- `filter[A370123(n+1), A359430(#)]` -/
def P6648110119316652476.Spec : Prop :=
  ∀ n, P6648110119316652476.a n = A370119 (n + 1)

end A370119

/-! ## A370119.P8487124665770491651

`∩[A327863(n+1), A370123(n+1)]`
-/

namespace A370119.P8487124665770491651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327863 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370119.P8487124665770491651

namespace A370119

/-- `∩[A327863(n+1), A370123(n+1)]` -/
def P8487124665770491651.Spec : Prop :=
  ∀ n, (P8487124665770491651.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P4939126834715332230

`eq[A329684(n), A370118(n)]`
-/

namespace A370119.P4939126834715332230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A329684 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370119.P4939126834715332230

namespace A370119

/-- `eq[A329684(n), A370118(n)]` -/
def P4939126834715332230.Spec : Prop :=
  ∀ n, (P4939126834715332230.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P8327081180711281518

`eq[A045496(n+1), A370118(n)]`
-/

namespace A370119.P8327081180711281518
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045496 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370119.P8327081180711281518

namespace A370119

/-- `eq[A045496(n+1), A370118(n)]` -/
def P8327081180711281518.Spec : Prop :=
  ∀ n, (P8327081180711281518.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P898952608893252506

`eq[A059811(n+1), A370118(n)]`
-/

namespace A370119.P898952608893252506
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059811 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370119.P898952608893252506

namespace A370119

/-- `eq[A059811(n+1), A370118(n)]` -/
def P898952608893252506.Spec : Prop :=
  ∀ n, (P898952608893252506.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P12017235919697617393

`eq[A078315(n+1), A370118(n)]`
-/

namespace A370119.P12017235919697617393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078315 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370119.P12017235919697617393

namespace A370119

/-- `eq[A078315(n+1), A370118(n)]` -/
def P12017235919697617393.Spec : Prop :=
  ∀ n, (P12017235919697617393.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P17285991519513849792

`eq[A125846(n+1), A370118(n)]`
-/

namespace A370119.P17285991519513849792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125846 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370119.P17285991519513849792

namespace A370119

/-- `eq[A125846(n+1), A370118(n)]` -/
def P17285991519513849792.Spec : Prop :=
  ∀ n, (P17285991519513849792.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P2942609370076236242

`lt[A369658(A003415(n)), A370122(n)]`
-/

namespace A370119.P2942609370076236242
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369658 (A003415 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370122 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370119.P2942609370076236242

namespace A370119

/-- `lt[A369658(A003415(n)), A370122(n)]` -/
def P2942609370076236242.Spec : Prop :=
  ∀ n, (P2942609370076236242.a n : ℤ) = A370119 (n + 1)

end A370119

/-! ## A370119.P17691701693648119222

`record[n*A079978(A369669(n))]`
-/

namespace A370119.P17691701693648119222
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A079978 (A369669 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370119.P17691701693648119222

namespace A370119

/-- `record[n*A079978(A369669(n))]` -/
def P17691701693648119222.Spec : Prop :=
  ∀ n, P17691701693648119222.a n = A370119 (n + 1)

end A370119

/-! ## A370119.P2342564365136475093

`eq[A198254(n), A370118(n)]`
-/

namespace A370119.P2342564365136475093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198254 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370119.P2342564365136475093

namespace A370119

/-- `eq[A198254(n), A370118(n)]` -/
def P2342564365136475093.Spec : Prop :=
  ∀ n, (P2342564365136475093.a n : ℤ) = A370119 (n + 1)

end A370119

/-!
# A370120: a(n) = A276085(A370117(n)), where A370117(n) is the denominator of n/A276086(A003415(n)), A003415 is the arithmetic derivative, A276086 is the primorial base exp-function, and A276085 is its inverse, the primorial base log-function.

The programs for A370120, the canonical program `A370120.P10828013530536882922` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370120 has offset 0).

The definition of A370120 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 294 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370120.P10828013530536882922

`A003415(n)-A276085(A369964(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370120

/-- `A003415(n)-A276085(A369964(n))` -/
def P10828013530536882922.Spec : Prop :=
  ∀ n, P10828013530536882922.a n = A370120 n

theorem P10828013530536882922.correct : P10828013530536882922.Spec := by
  intro n
  simp only [A370120]

end A370120

/-! ## A370120.P7521542826963106719

`A372576(A370117(n))`
-/

namespace A370120.P7521542826963106719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372576 (A370117 n).toNat

end

end A370120.P7521542826963106719

namespace A370120

/-- `A372576(A370117(n))` -/
def P7521542826963106719.Spec : Prop :=
  ∀ n, P7521542826963106719.a n = A370120 n

end A370120

/-!
# A370121: Triangle read by rows: T(n,k) = A002110(n) + A002110(k), 0 <= k <= n; sums of two primorials, not necessarily distinct.

The programs for A370121, the canonical program `A370121.P16344633381371936390` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370121 has offset 0).

The definition of A370121 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A002110(col(n))+A002110(row(n))` (program `A370121.P16344633381371936390`, by `A370121.P16344633381371936390.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370121.P16344633381371936390

`A002110(col(n))+A002110(row(n))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A370121

/-- `A002110(col(n))+A002110(row(n))` -/
def P16344633381371936390.Spec : Prop :=
  ∀ n, P16344633381371936390.a n = A370121 n

theorem P16344633381371936390.correct : P16344633381371936390.Spec := by
  intro n
  simp only [A370121]

end A370121

/-! ## A370121.P8185150815579893287

`A002110(row(n))+A002110(col(n))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A370121.P8185150815579893287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (SequenceMachineLib.triRow n) + A002110 (SequenceMachineLib.triCol n)

end

end A370121.P8185150815579893287

namespace A370121

/-- `A002110(row(n))+A002110(col(n))` -/
def P8185150815579893287.Spec : Prop :=
  ∀ n, P8185150815579893287.a n = A370121 n

/-- Found by the tactic `unfold_ring`. -/
theorem P8185150815579893287.correct : P8185150815579893287.Spec := by
  intro n
  simp only [A370121, Nat.add_sub_cancel, A370121.P8185150815579893287.a, A370121.P16344633381371936390.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A370121

/-! ## A370121.P7027770597525861214

`A277021(A018900(1+n))`
-/

namespace A370121.P7027770597525861214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277021 (A018900 (1 + n)).toNat

end

end A370121.P7027770597525861214

namespace A370121

/-- `A277021(A018900(1+n))` -/
def P7027770597525861214.Spec : Prop :=
  ∀ n, P7027770597525861214.a n = A370121 n

end A370121

/-! ## A370121.P16728163957971792199

`A351576(A066847(n))`
-/

namespace A370121.P16728163957971792199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351576 (A066847 n).toNat

end

end A370121.P16728163957971792199

namespace A370121

/-- `A351576(A066847(n))` -/
def P16728163957971792199.Spec : Prop :=
  ∀ n, P16728163957971792199.a n = A370121 n

end A370121

/-! ## A370121.P16593234665799525169

`A276085(A087112(n+1))`
-/

namespace A370121.P16593234665799525169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276085 (A087112 (n + 1)).toNat

end

end A370121.P16593234665799525169

namespace A370121

/-- `A276085(A087112(n+1))` -/
def P16593234665799525169.Spec : Prop :=
  ∀ n, P16593234665799525169.a n = A370121 n

end A370121

/-!
# A370122: a(n) = 1 if the second arithmetic derivative of n is a multiple of 3, otherwise 0.

The programs for A370122, the canonical program `A370122.P7977747716848007061` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370122 has offset 0).

The definition of A370122 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370122.P7977747716848007061

`A359430(A003415(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A370122

/-- `A359430(A003415(n))` -/
def P7977747716848007061.Spec : Prop :=
  ∀ n, P7977747716848007061.a n = A370122 n

theorem P7977747716848007061.correct : P7977747716848007061.Spec := by
  intro n
  simp only [A370122]

end A370122

/-! ## A370122.P4678117249801029655

`A370118(n)+A369658(A003415(n))`
-/

namespace A370122.P4678117249801029655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n + A369658 (A003415 n).toNat

end

end A370122.P4678117249801029655

namespace A370122

/-- `A370118(n)+A369658(A003415(n))` -/
def P4678117249801029655.Spec : Prop :=
  ∀ n, P4678117249801029655.a n = A370122 n

end A370122

/-! ## A370122.P2331579936455550095

`A079978(A068346(n))`
-/

namespace A370122.P2331579936455550095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079978 (A068346 n).toNat

end

end A370122.P2331579936455550095

namespace A370122

/-- `A079978(A068346(n))` -/
def P2331579936455550095.Spec : Prop :=
  ∀ n, P2331579936455550095.a n = A370122 n

end A370122

/-! ## A370122.P3036966675625331601

`char[A370123(n+1)]`
-/

namespace A370122.P3036966675625331601
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370123 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A370122.P3036966675625331601

namespace A370122

/-- `char[A370123(n+1)]` -/
def P3036966675625331601.Spec : Prop :=
  ∀ n, (P3036966675625331601.a n : ℤ) = A370122 n

end A370122

/-! ## A370122.P9861100389636247759

`floor(gcd(3, A068346(n))/2)`
-/

namespace A370122.P9861100389636247759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Int.gcd 3 (A068346 n) : ℚ) / 2⌋

end

end A370122.P9861100389636247759

namespace A370122

/-- `floor(gcd(3, A068346(n))/2)` -/
def P9861100389636247759.Spec : Prop :=
  ∀ n, P9861100389636247759.a n = A370122 n

end A370122

/-! ## A370122.P7908914914022384814

`A173857(A068346(n)+3)`
-/

namespace A370122.P7908914914022384814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173857 (A068346 n + 3).toNat

end

end A370122.P7908914914022384814

namespace A370122

/-- `A173857(A068346(n)+3)` -/
def P7908914914022384814.Spec : Prop :=
  ∀ n, P7908914914022384814.a n = A370122 n

end A370122

/-! ## A370122.P14397720722928340066

`A131534(A068346(n)+1)-1`
-/

namespace A370122.P14397720722928340066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131534 (A068346 n + 1).toNat - 1

end

end A370122.P14397720722928340066

namespace A370122

/-- `A131534(A068346(n)+1)-1` -/
def P14397720722928340066.Spec : Prop :=
  ∀ n, P14397720722928340066.a n = A370122 n

end A370122

/-! ## A370122.P17652579704978300569

`and(A016813(n), A130196(A068346(n)))`
-/

namespace A370122.P17652579704978300569
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A016813 n) (A130196 (A068346 n).toNat)

end

end A370122.P17652579704978300569

namespace A370122

/-- `and(A016813(n), A130196(A068346(n)))` -/
def P17652579704978300569.Spec : Prop :=
  ∀ n, P17652579704978300569.a n = A370122 n

end A370122

/-!
# A370123: Numbers whose second arithmetic derivative (A068346) is a multiple of 3.

The programs for A370123, the canonical program `A370123.P16848345114855373934` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370123 has offset 1).

The definition of A370123 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370123.P16848345114855373934

`lt[0, A370122(n)]`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A370123

/-- `lt[0, A370122(n)]` -/
def P16848345114855373934.Spec : Prop :=
  ∀ n, (P16848345114855373934.a n : ℤ) = A370123 (n + 1)

theorem P16848345114855373934.correct : P16848345114855373934.Spec := by
  intro n
  simp only [A370123, Nat.add_sub_cancel]

end A370123

/-! ## A370123.P1743206570065559268

`lt[A068346(n)%3, 1]`
-/

namespace A370123.P1743206570065559268
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068346 n) 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370123.P1743206570065559268

namespace A370123

/-- `lt[A068346(n)%3, 1]` -/
def P1743206570065559268.Spec : Prop :=
  ∀ n, (P1743206570065559268.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P15665033069711976933

`eq[0, A373253(A003415(n))]`
-/

namespace A370123.P15665033069711976933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373253 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370123.P15665033069711976933

namespace A370123

/-- `eq[0, A373253(A003415(n))]` -/
def P15665033069711976933.Spec : Prop :=
  ∀ n, (P15665033069711976933.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P4941547249212540374

`lt[1, gcd(3, A068346(A028310(n)))]`
-/

namespace A370123.P4941547249212540374
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 3 (A068346 (A028310 n).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370123.P4941547249212540374

namespace A370123

/-- `lt[1, gcd(3, A068346(A028310(n)))]` -/
def P4941547249212540374.Spec : Prop :=
  ∀ n, (P4941547249212540374.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P1838705271594050371

`lt[0, A370118(n)+A369658(A003415(n))]`
-/

namespace A370123.P1838705271594050371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370118 n + A369658 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A370123.P1838705271594050371

namespace A370123

/-- `lt[0, A370118(n)+A369658(A003415(n))]` -/
def P1838705271594050371.Spec : Prop :=
  ∀ n, (P1838705271594050371.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P3158334466479585919

`eq[A000015(n+1)*A370122(n), A000015(n+1)]`
-/

namespace A370123.P3158334466479585919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1) * A370122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370123.P3158334466479585919

namespace A370123

/-- `eq[A000015(n+1)*A370122(n), A000015(n+1)]` -/
def P3158334466479585919.Spec : Prop :=
  ∀ n, (P3158334466479585919.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P1993741267760159758

`eq[A297135(n+1)*A370122(n), A297135(n+1)]`
-/

namespace A370123.P1993741267760159758
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297135 (n + 1) * A370122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297135 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370123.P1993741267760159758

namespace A370123

/-- `eq[A297135(n+1)*A370122(n), A297135(n+1)]` -/
def P1993741267760159758.Spec : Prop :=
  ∀ n, (P1993741267760159758.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P18005279357201006383

`eq[A131651(n+5)*A370122(n), A131651(n+5)]`
-/

namespace A370123.P18005279357201006383
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131651 (n + 5) * A370122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131651 (n + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370123.P18005279357201006383

namespace A370123

/-- `eq[A131651(n+5)*A370122(n), A131651(n+5)]` -/
def P18005279357201006383.Spec : Prop :=
  ∀ n, (P18005279357201006383.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P14858075863693416294

`eq[A135311(2*n+1)*A370122(n), A135311(2*n+1)]`
-/

namespace A370123.P14858075863693416294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135311 (2 * n + 1) * A370122 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135311 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370123.P14858075863693416294

namespace A370123

/-- `eq[A135311(2*n+1)*A370122(n), A135311(2*n+1)]` -/
def P14858075863693416294.Spec : Prop :=
  ∀ n, (P14858075863693416294.a n : ℤ) = A370123 (n + 1)

end A370123

/-! ## A370123.P2543083751773056946

`eq[1, A049347(A068346(n))]`
-/

namespace A370123.P2543083751773056946
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049347 (A068346 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370123.P2543083751773056946

namespace A370123

/-- `eq[1, A049347(A068346(n))]` -/
def P2543083751773056946.Spec : Prop :=
  ∀ n, (P2543083751773056946.a n : ℤ) = A370123 (n + 1)

end A370123

/-!
# A370124: a(0) = 0, a(1) = 1, and for n > 1, a(n) = 1 if the least prime dividing the arithmetic derivative of n is equal to the least prime not dividing n, otherwise a(n) = 0.

The programs for A370124, there is no canonical definition to state claims against.
-/

/-! ## A370124.P223202210824321625

`char[A370125(n+1)]`
-/

namespace A370124.P223202210824321625
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370125 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f1 j = (n : ℤ) then 1 else 0

end

end A370124.P223202210824321625

/-! ## A370124.P11133926399111901582

`and(A188644(n), A356305(n))`
-/

namespace A370124.P11133926399111901582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A188644 n) (A356305 n)

end

end A370124.P11133926399111901582

/-! ## A370124.P403020342929897923

`and(A072982(n+1), A356305(n))`
-/

namespace A370124.P403020342929897923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A072982 (n + 1)) (A356305 n)

end

end A370124.P403020342929897923

/-! ## A370124.P12297366304534233177

`and(A275879(n+1), A356305(n))`
-/

namespace A370124.P12297366304534233177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A275879 (n + 1)) (A356305 n)

end

end A370124.P12297366304534233177

/-!
# A370125: Numbers k such that the least prime dividing the arithmetic derivative of k is equal to the least prime not dividing k.

The programs for A370125, there is no canonical definition to state claims against.
-/

/-! ## A370125.P14111808223543589758

`lt[0, A370124(n)]`
-/

namespace A370125.P14111808223543589758
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370124 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A370125.P14111808223543589758

/-! ## A370125.P16734916689742955709

`∪[A046337(n+1), A393065(n+1)]`
-/

namespace A370125.P16734916689742955709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046337 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A393065 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A370125.P16734916689742955709

/-! ## A370125.P696865640243573732

`filter[A359821(n+1), A370124(#)]`
-/

namespace A370125.P696865640243573732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359821 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P696865640243573732

/-! ## A370125.P5103221179290911614

`eq[A010121(n), A370124(n)]`
-/

namespace A370125.P5103221179290911614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010121 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370124 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370125.P5103221179290911614

/-! ## A370125.P17281897259538664240

`eq[A010130(n), A370124(n)]`
-/

namespace A370125.P17281897259538664240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010130 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370124 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370125.P17281897259538664240

/-! ## A370125.P15837056392127065458

`eq[A010153(n), A370124(n)]`
-/

namespace A370125.P15837056392127065458
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010153 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370124 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370125.P15837056392127065458

/-! ## A370125.P14202464370726694815

`eq[A040037(n), A370124(n)]`
-/

namespace A370125.P14202464370726694815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040037 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370124 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370125.P14202464370726694815

/-! ## A370125.P14493575798496903710

`filter[A018252(n+1), A370124(#)]`
-/

namespace A370125.P14493575798496903710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P14493575798496903710

/-! ## A370125.P6991937154117327529

`filter[A141468(n+1), A370124(#)]`
-/

namespace A370125.P6991937154117327529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P6991937154117327529

/-! ## A370125.P14299118600153867642

`filter[A222307(2*n+1), A370124(#)]`
-/

namespace A370125.P14299118600153867642
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222307 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P14299118600153867642

/-! ## A370125.P18211148092435422513

`filter[A356312(n+1), A370124(#)]`
-/

namespace A370125.P18211148092435422513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356312 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P18211148092435422513

/-! ## A370125.P2189095353121425818

`filter[A317468(n+1), A370124(#)]`
-/

namespace A370125.P2189095353121425818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317468 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P2189095353121425818

/-! ## A370125.P2259460526104885547

`filter[A042968(n+1), A370124(#)]`
-/

namespace A370125.P2259460526104885547
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042968 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P2259460526104885547

/-! ## A370125.P15656277751151488113

`filter[A047588(n+1), A370124(#)]`
-/

namespace A370125.P15656277751151488113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047588 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P15656277751151488113

/-! ## A370125.P16268584579255654081

`filter[A047592(n+1), A370124(#)]`
-/

namespace A370125.P16268584579255654081
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047592 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P16268584579255654081

/-! ## A370125.P12825449537586932602

`filter[A056653(n+1), A370124(#)]`
-/

namespace A370125.P12825449537586932602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056653 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P12825449537586932602

/-! ## A370125.P2497929858016667327

`filter[A065090(n+1), A370124(#)]`
-/

namespace A370125.P2497929858016667327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065090 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P2497929858016667327

/-! ## A370125.P17292700719234311565

`filter[A171581(n+1), A370124(#)]`
-/

namespace A370125.P17292700719234311565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171581 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P17292700719234311565

/-! ## A370125.P5858619240233503287

`filter[A173905(n+1), A370124(#)]`
-/

namespace A370125.P5858619240233503287
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173905 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P5858619240233503287

/-! ## A370125.P11589250111945531253

`filter[A338924(n+1), A370124(#)]`
-/

namespace A370125.P11589250111945531253
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338924 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A370124 (f1 j).toNat = 1) n)

end

end A370125.P11589250111945531253

/-!
# A370126: Numbers k for which k' = x'*y', where k = x + y with x and y composite, and k', x', y' are the arithmetic derivatives of k, x, y.

The programs for A370126, there is no canonical definition to state claims against.
-/

/-! ## A370126.P6726178779254601653

`∩[A189917(n+1), A218011(n+1)]`
-/

namespace A370126.P6726178779254601653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189917 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218011 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370126.P6726178779254601653

/-! ## A370126.P15830987065104187939

`∩[A218011(n+1), A349521(n+1)]`
-/

namespace A370126.P15830987065104187939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218011 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349521 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370126.P15830987065104187939

/-!
# A370127: Numbers k such that (A276086(k)/s)^s < k^(s-1), where A276086 is the primorial base exp-function, and s = bigomega(k).

The programs for A370127, there is no canonical definition to state claims against.
-/

/-! ## A370127.P842341412032514812

`A351228(A074946(n+1)%A383368(2*n+5))`
-/

namespace A370127.P842341412032514812
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351228 (Int.tmod (A074946 (n + 1)) (A383368 (2 * n + 5))).toNat

end

end A370127.P842341412032514812

/-! ## A370127.P9845834564293331702

`eq[A268238(n), A317836(n)]`
-/

namespace A370127.P9845834564293331702
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268238 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317836 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370127.P9845834564293331702

/-! ## A370127.P14373696148290237746

`lt[A276086(n), A046800(n)²]`
-/

namespace A370127.P14373696148290237746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276086 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046800 n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370127.P14373696148290237746

/-! ## A370127.P16100703271178323576

`lt[A358669(n), A085787(A003415(n))]`
-/

namespace A370127.P16100703271178323576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358669 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085787 (A003415 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370127.P16100703271178323576

/-! ## A370127.P12328049803470193553

`lt[A373849(n), A001489(A348497(n+1))]`
-/

namespace A370127.P12328049803470193553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373849 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001489 (A348497 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370127.P12328049803470193553

/-!
# A370129: Triangle read by rows: T(n,k) = A003415(A002110(n)+A002110(k)), 0 <= k <= n; arithmetic derivatives of the sums of two primorial numbers.

The programs for A370129, the canonical program `A370129.P9840769803165545033` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370129 has offset 0).

The definition of A370129 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A003415(A002110(col(n))+A002110(row(n)))` (program `A370129.P9840769803165545033`, by `A370129.P9840769803165545033.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370129.P7738439229847655367

`A003415(A370121(n))`
-/

namespace A370129.P7738439229847655367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A370121 n).toNat

end

end A370129.P7738439229847655367

namespace A370129

/-- `A003415(A370121(n))` -/
def P7738439229847655367.Spec : Prop :=
  ∀ n, P7738439229847655367.a n = A370129 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P7738439229847655367.correct : P7738439229847655367.Spec := by
  sequence_tactic Tactics.offset_window_closers [A370129] [A370129.P7738439229847655367.a, A370129.P9840769803165545033.a] []

end A370129

/-! ## A370129.P9840769803165545033

`A003415(A002110(col(n))+A002110(row(n)))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A370129

/-- `A003415(A002110(col(n))+A002110(row(n)))` -/
def P9840769803165545033.Spec : Prop :=
  ∀ n, P9840769803165545033.a n = A370129 n

theorem P9840769803165545033.correct : P9840769803165545033.Spec := by
  intro n
  simp only [A370129]

end A370129

/-! ## A370129.P4519675626971727005

`A003415(A002110(row(n))+A002110(col(n)))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A370129.P4519675626971727005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A002110 (SequenceMachineLib.triRow n) + A002110 (SequenceMachineLib.triCol n)).toNat

end

end A370129.P4519675626971727005

namespace A370129

/-- `A003415(A002110(row(n))+A002110(col(n)))` -/
def P4519675626971727005.Spec : Prop :=
  ∀ n, P4519675626971727005.a n = A370129 n

/-- Found by the tactic `unfold_ring`. -/
theorem P4519675626971727005.correct : P4519675626971727005.Spec := by
  intro n
  simp only [A370129, Nat.add_sub_cancel, A370129.P4519675626971727005.a, A370129.P9840769803165545033.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A370129

/-! ## A370129.P4173055203261078550

`A373842(A087112(n+1))`
-/

namespace A370129.P4173055203261078550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373842 (A087112 (n + 1)).toNat

end

end A370129.P4173055203261078550

namespace A370129

/-- `A373842(A087112(n+1))` -/
def P4173055203261078550.Spec : Prop :=
  ∀ n, P4173055203261078550.a n = A370129 n

end A370129

/-!
# A370130: a(n) = A369669(A276086(n)), where A369669 is the greatest common divisor of the first and second arithmetic derivative of n, and A276086 is the primorial base exp-function.

The programs for A370130, the canonical program `A370130.P15560036417385504854` is in `Seq.B006.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370130 has offset 0).

The definition of A370130 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370130.P18054312763230268810

`gcd(A327860(n), A370131(n))`
-/

namespace A370130.P18054312763230268810
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A327860 n) (A370131 n)

end

end A370130.P18054312763230268810

namespace A370130

/-- `gcd(A327860(n), A370131(n))` -/
def P18054312763230268810.Spec : Prop :=
  ∀ n, (P18054312763230268810.a n : ℤ) = A370130 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P18054312763230268810.correct : P18054312763230268810.Spec := by
  sequence_tactic Tactics.offset_window_closers [A370130] [A370130.P18054312763230268810.a, A370130.P15560036417385504854.a] []

end A370130

/-! ## A370130.P15560036417385504854

`A369669(A276086(n))`

The canonical program, it is in `Seq.B006.C002`.
-/

namespace A370130

/-- `A369669(A276086(n))` -/
def P15560036417385504854.Spec : Prop :=
  ∀ n, P15560036417385504854.a n = A370130 n

theorem P15560036417385504854.correct : P15560036417385504854.Spec := by
  intro n
  simp only [A370130]

end A370130

/-!
# A370131: a(n) = A068346(A276086(n)), where A068346 is the second arithmetic derivative, and A276086 is the primorial base exp-function.

The programs for A370131, the canonical program `A370131.P13673543069642335186` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370131 has offset 0).

The definition of A370131 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370131.P15591264056373307983

`A003415(A327860(n))`
-/

namespace A370131.P15591264056373307983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 (A327860 n).toNat

end

end A370131.P15591264056373307983

namespace A370131

/-- `A003415(A327860(n))` -/
def P15591264056373307983.Spec : Prop :=
  ∀ n, P15591264056373307983.a n = A370131 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P15591264056373307983.correct : P15591264056373307983.Spec := by
  sequence_tactic Tactics.offset_window_closers [A370131] [A370131.P15591264056373307983.a, A370131.P13673543069642335186.a] []

end A370131

/-! ## A370131.P13673543069642335186

`A068346(A276086(n))`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370131

/-- `A068346(A276086(n))` -/
def P13673543069642335186.Spec : Prop :=
  ∀ n, P13673543069642335186.a n = A370131 n

theorem P13673543069642335186.correct : P13673543069642335186.Spec := by
  intro n
  simp only [A370131]

end A370131

/-! ## A370131.P2579333547800707998

`∑{d}[A327860(n), A300251(#)]`
-/

namespace A370131.P2579333547800707998
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A300251 d

end

end A370131.P2579333547800707998

namespace A370131

/-- `∑{d}[A327860(n), A300251(#)]` -/
def P2579333547800707998.Spec : Prop :=
  ∀ n, P2579333547800707998.a n = A370131 n

end A370131

/-! ## A370131.P6959540637547610673

`A327860(n)-A368921(A276086(n))`
-/

namespace A370131.P6959540637547610673
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A368921 (A276086 n).toNat

end

end A370131.P6959540637547610673

namespace A370131

/-- `A327860(n)-A368921(A276086(n))` -/
def P6959540637547610673.Spec : Prop :=
  ∀ n, P6959540637547610673.a n = A370131 n

/-- Found by the tactic `unfold_references`. -/
theorem P6959540637547610673.correct : P6959540637547610673.Spec := by
  intro n
  simp only [A370131, Nat.add_sub_cancel, A370131.P6959540637547610673.a, A370131.P13673543069642335186.a, A068346, A068346.P16736836852944168196.a, A276086, A276086.P2628529171982043184.a, A327860, A327860.P17353592019895401045.a, A368921, A368921.P16218200472489161701.a, A002110, A002110.P13704446489392701398.a, A003415, A003415.P13310047267010681054.f1, A003415.P13310047267010681054.a, A053669, A053669.P10326959857469451860.f1, A053669.P10326959857469451860.a, A276084, A276084.P15799807898370521007.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A257993, A257993.P18260690725132556195.a, A349394, A349394.P210516795435731064.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A069513, A069513.P8111133275882580857.f1, A069513.P8111133275882580857.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A370131

/-! ## A370131.P5638026909488018644

`A344026(A277022(n))-A368921(A276086(n))`
-/

namespace A370131.P5638026909488018644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344026 (A277022 n).toNat - A368921 (A276086 n).toNat

end

end A370131.P5638026909488018644

namespace A370131

/-- `A344026(A277022(n))-A368921(A276086(n))` -/
def P5638026909488018644.Spec : Prop :=
  ∀ n, P5638026909488018644.a n = A370131 n

end A370131

/-! ## A370131.P4690053801363761305

`A327860(n)-A368921(A328844(n)+A328843(n))`
-/

namespace A370131.P4690053801363761305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A368921 (A328844 n + A328843 n).toNat

end

end A370131.P4690053801363761305

namespace A370131

/-- `A327860(n)-A368921(A328844(n)+A328843(n))` -/
def P4690053801363761305.Spec : Prop :=
  ∀ n, P4690053801363761305.a n = A370131 n

end A370131

/-! ## A370131.P17841725278137762011

`A327860(n)-A368921(A327860(n)-A342016(n))`
-/

namespace A370131.P17841725278137762011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A368921 (A327860 n - A342016 n).toNat

end

end A370131.P17841725278137762011

namespace A370131

/-- `A327860(n)-A368921(A327860(n)-A342016(n))` -/
def P17841725278137762011.Spec : Prop :=
  ∀ n, P17841725278137762011.a n = A370131 n

end A370131

/-! ## A370131.P6975207432508974451

`A327860(n)-A368921(A348949(n)-A348950(n))`
-/

namespace A370131.P6975207432508974451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A368921 (A348949 n - A348950 n).toNat

end

end A370131.P6975207432508974451

namespace A370131

/-- `A327860(n)-A368921(A348949(n)-A348950(n))` -/
def P6975207432508974451.Spec : Prop :=
  ∀ n, P6975207432508974451.a n = A370131 n

end A370131

/-! ## A370131.P4044507517634448898

`A327860(n)-A368921(A327858(n)*A351231(n))`
-/

namespace A370131.P4044507517634448898
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327860 n - A368921 (A327858 n * A351231 n).toNat

end

end A370131.P4044507517634448898

namespace A370131

/-- `A327860(n)-A368921(A327858(n)*A351231(n))` -/
def P4044507517634448898.Spec : Prop :=
  ∀ n, P4044507517634448898.a n = A370131 n

end A370131

/-!
# A370132: Numbers with no digit larger than 2 in primorial base, A049345.

The programs for A370132, the canonical program `A370132.P9937254118189264535` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370132 has offset 1).

The definition of A370132 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 487 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370132.P13911009671057564549

`lt[A328582(n)-1, 2]`
-/

namespace A370132.P13911009671057564549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328582 n - 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370132.P13911009671057564549

namespace A370132

/-- `lt[A328582(n)-1, 2]` -/
def P13911009671057564549.Spec : Prop :=
  ∀ n, (P13911009671057564549.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P2658231869086958751

`eq[1, A326820(A328582(n))]`
-/

namespace A370132.P2658231869086958751
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326820 (A328582 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370132.P2658231869086958751

namespace A370132

/-- `eq[1, A326820(A328582(n))]` -/
def P2658231869086958751.Spec : Prop :=
  ∀ n, (P2658231869086958751.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P9937254118189264535

`lt[A328114(n)-1, 2]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370132

/-- `lt[A328114(n)-1, 2]` -/
def P9937254118189264535.Spec : Prop :=
  ∀ n, (P9937254118189264535.a n : ℤ) = A370132 (n + 1)

theorem P9937254118189264535.correct : P9937254118189264535.Spec := by
  intro n
  simp only [A370132, Nat.add_sub_cancel]

end A370132

/-! ## A370132.P6056944919860929025

`eq[1, A000009(A328114(n))]`
-/

namespace A370132.P6056944919860929025
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000009 (A328114 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370132.P6056944919860929025

namespace A370132

/-- `eq[1, A000009(A328114(n))]` -/
def P6056944919860929025.Spec : Prop :=
  ∀ n, (P6056944919860929025.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P17134791612759049425

`lt[A328842(A328842(n)), 1]`
-/

namespace A370132.P17134791612759049425
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328842 (A328842 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370132.P17134791612759049425

namespace A370132

/-- `lt[A328842(A328842(n)), 1]` -/
def P17134791612759049425.Spec : Prop :=
  ∀ n, (P17134791612759049425.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P210985845509388335

`eq[A324655(n), A328835(n)]`
-/

namespace A370132.P210985845509388335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324655 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328835 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370132.P210985845509388335

namespace A370132

/-- `eq[A324655(n), A328835(n)]` -/
def P210985845509388335.Spec : Prop :=
  ∀ n, (P210985845509388335.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P14250436758325312295

`eq[A328114(n), A328114(A328114(n)²)]`
-/

namespace A370132.P14250436758325312295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328114 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328114 (A328114 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370132.P14250436758325312295

namespace A370132

/-- `eq[A328114(n), A328114(A328114(n)²)]` -/
def P14250436758325312295.Spec : Prop :=
  ∀ n, (P14250436758325312295.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P16867532745470847265

`eq[A328582(n), A328582(A328582(n)²)]`
-/

namespace A370132.P16867532745470847265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328582 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328582 (A328582 n ^ 2).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A370132.P16867532745470847265

namespace A370132

/-- `eq[A328582(n), A328582(A328582(n)²)]` -/
def P16867532745470847265.Spec : Prop :=
  ∀ n, (P16867532745470847265.a n : ℤ) = A370132 (n + 1)

end A370132

/-! ## A370132.P4897681818744607981

`lt[A008477(A328572(n)), 2]`
-/

namespace A370132.P4897681818744607981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008477 (A328572 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370132.P4897681818744607981

namespace A370132

/-- `lt[A008477(A328572(n)), 2]` -/
def P4897681818744607981.Spec : Prop :=
  ∀ n, (P4897681818744607981.a n : ℤ) = A370132 (n + 1)

end A370132

/-!
# A370133: Numbers with no digit larger than 3 in primorial base, A049345.

The programs for A370133, the canonical program `A370133.P15920512231563652372` is in `Seq.B005.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370133 has offset 1).

The definition of A370133 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1537 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370133.P15920512231563652372

`lt[A328114(n), 4]`

The canonical program, it is in `Seq.B005.C003`.
-/

namespace A370133

/-- `lt[A328114(n), 4]` -/
def P15920512231563652372.Spec : Prop :=
  ∀ n, (P15920512231563652372.a n : ℤ) = A370133 (n + 1)

theorem P15920512231563652372.correct : P15920512231563652372.Spec := by
  intro n
  simp only [A370133, Nat.add_sub_cancel]

end A370133

/-! ## A370133.P11285620524402220353

`lt[val(A278226(n), 2), 4]`
-/

namespace A370133.P11285620524402220353
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A278226 n).toNat 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370133.P11285620524402220353

namespace A370133

/-- `lt[val(A278226(n), 2), 4]` -/
def P11285620524402220353.Spec : Prop :=
  ∀ n, (P11285620524402220353.a n : ℤ) = A370133 (n + 1)

end A370133

/-! ## A370133.P13470177657571071477

`eq[4, A120327(A328114(n)+1)]`
-/

namespace A370133.P13470177657571071477
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120327 (A328114 n + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A370133.P13470177657571071477

namespace A370133

/-- `eq[4, A120327(A328114(n)+1)]` -/
def P13470177657571071477.Spec : Prop :=
  ∀ n, (P13470177657571071477.a n : ℤ) = A370133 (n + 1)

end A370133

/-! ## A370133.P8642901092922818160

`lt[A006530(A328835(n)), 6]`
-/

namespace A370133.P8642901092922818160
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A328835 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370133.P8642901092922818160

namespace A370133

/-- `lt[A006530(A328835(n)), 6]` -/
def P8642901092922818160.Spec : Prop :=
  ∀ n, (P8642901092922818160.a n : ℤ) = A370133 (n + 1)

end A370133

/-! ## A370133.P542411826975250267

`lt[A054055(A049345(n)), 4]`
-/

namespace A370133.P542411826975250267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054055 (A049345 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370133.P542411826975250267

namespace A370133

/-- `lt[A054055(A049345(n)), 4]` -/
def P542411826975250267.Spec : Prop :=
  ∀ n, (P542411826975250267.a n : ℤ) = A370133 (n + 1)

end A370133

/-!
# A370134: Triangle read by rows: T(n,k) = A002110(n) + A002110(k), 1 <= k <= n; sums of two primorials > 1, not necessarily distinct.

The programs for A370134, the canonical program `A370134.P14656436913760815015` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370134 has offset 1).

The definition of A370134 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A002110(row(n)+1)+A002110(col(n)+1)` (program `A370134.P14656436913760815015`, by `A370134.P14656436913760815015.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370134.P14656436913760815015

`A002110(row(n)+1)+A002110(col(n)+1)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A370134

/-- `A002110(row(n)+1)+A002110(col(n)+1)` -/
def P14656436913760815015.Spec : Prop :=
  ∀ n, P14656436913760815015.a n = A370134 (n + 1)

theorem P14656436913760815015.correct : P14656436913760815015.Spec := by
  intro n
  simp only [A370134, Nat.add_sub_cancel]

end A370134

/-! ## A370134.P17723007807283849732

`A370121(comp[∑[n]])`
-/

namespace A370134.P17723007807283849732
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370121 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A370134.P17723007807283849732

namespace A370134

/-- `A370121(comp[∑[n]])` -/
def P17723007807283849732.Spec : Prop :=
  ∀ n, P17723007807283849732.a n = A370134 (n + 1)

end A370134

/-! ## A370134.P897928298566370316

`A002110(col(n)+1)*A370135(n+1)`
-/

namespace A370134.P897928298566370316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (SequenceMachineLib.triCol n + 1) * A370135 (n + 1)

end

end A370134.P897928298566370316

namespace A370134

/-- `A002110(col(n)+1)*A370135(n+1)` -/
def P897928298566370316.Spec : Prop :=
  ∀ n, P897928298566370316.a n = A370134 (n + 1)

end A370134

/-! ## A370134.P10822997643353320339

`A002110(A002260(n+1))*A370135(n+1)`
-/

namespace A370134.P10822997643353320339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002110 (A002260 (n + 1)).toNat * A370135 (n + 1)

end

end A370134.P10822997643353320339

namespace A370134

/-- `A002110(A002260(n+1))*A370135(n+1)` -/
def P10822997643353320339.Spec : Prop :=
  ∀ n, P10822997643353320339.a n = A370134 (n + 1)

end A370134

/-! ## A370134.P9271970541450580967

`A277021(2*A018900(n+1))`
-/

namespace A370134.P9271970541450580967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277021 (2 * A018900 (n + 1)).toNat

end

end A370134.P9271970541450580967

namespace A370134

/-- `A277021(2*A018900(n+1))` -/
def P9271970541450580967.Spec : Prop :=
  ∀ n, P9271970541450580967.a n = A370134 (n + 1)

end A370134

/-!
# A370135: Triangle read by rows: T(n,k) = (A002110(n) + A002110(k)) / A002110(k), 1 <= k <= n.

The programs for A370135, the canonical program `A370135.P7396084154153960373` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370135 has offset 1).

The definition of A370135 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370135.P7396084154153960373

`A370134(n+1)/A002110(A002260(n+1))`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A370135

/-- `A370134(n+1)/A002110(A002260(n+1))` -/
def P7396084154153960373.Spec : Prop :=
  ∀ n, P7396084154153960373.a n = (A370135 (n + 1) : ℚ)

end A370135

/-! ## A370135.P14974580926980492930

`(A002110(row(n)+1)+A002110(col(n)+1))/A002110(col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A370135.P14974580926980492930
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (SequenceMachineLib.triRow n + 1) + A002110 (SequenceMachineLib.triCol n + 1) : ℚ) / (A002110 (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A370135.P14974580926980492930

namespace A370135

/-- `(A002110(row(n)+1)+A002110(col(n)+1))/A002110(col(n)+1)` -/
def P14974580926980492930.Spec : Prop :=
  ∀ n, P14974580926980492930.a n = (A370135 (n + 1) : ℚ)

end A370135

/-! ## A370135.P15026381776570573745

`A096334(n+2+row(n))+1`
-/

namespace A370135.P15026381776570573745
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096334 (n + 2 + SequenceMachineLib.triRow n) + 1

end

end A370135.P15026381776570573745

namespace A370135

/-- `A096334(n+2+row(n))+1` -/
def P15026381776570573745.Spec : Prop :=
  ∀ n, P15026381776570573745.a n = A370135 (n + 1)

end A370135

/-! ## A370135.P9144612144903547705

`A096334(comp[∑[n-1]]+1)+1`
-/

namespace A370135.P9144612144903547705
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096334 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1) + 1

end

end A370135.P9144612144903547705

namespace A370135

/-- `A096334(comp[∑[n-1]]+1)+1` -/
def P9144612144903547705.Spec : Prop :=
  ∀ n, P9144612144903547705.a n = A370135 (n + 1)

end A370135

/-! ## A370135.P16329268851593068611

`A019565(A173787(row(n)+2+n))+1`
-/

namespace A370135.P16329268851593068611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019565 (A173787 (SequenceMachineLib.triRow n + 2 + n)).toNat + 1

end

end A370135.P16329268851593068611

namespace A370135

/-- `A019565(A173787(row(n)+2+n))+1` -/
def P16329268851593068611.Spec : Prop :=
  ∀ n, P16329268851593068611.a n = A370135 (n + 1)

end A370135

/-!
# A370136: Triangle read by rows: T(n,k) = arithmetic derivative of ((A002110(n) + A002110(k)) / A002110(k)), 1 <= k <= n.

The programs for A370136, the canonical program `A370136.P9101358364246055497` is in `Seq.B004.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370136 has offset 1).

The definition of A370136 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370136.P9101358364246055497

`A003415(A370135(n+1))`

The canonical program, it is in `Seq.B004.C004`.
-/

namespace A370136

/-- `A003415(A370135(n+1))` -/
def P9101358364246055497.Spec : Prop :=
  ∀ n, P9101358364246055497.a n = A370136 (n + 1)

theorem P9101358364246055497.correct : P9101358364246055497.Spec := by
  intro n
  simp only [A370136, Nat.add_sub_cancel]

end A370136

/-!
# A370137: Sums of three primorials > 1.

The programs for A370137, the canonical program `A370137.P8826498851763070681` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370137 has offset 1).

The definition of A370137 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 265 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370137.P8826498851763070681

`A277021(2*A014311(1+n))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A370137

/-- `A277021(2*A014311(1+n))` -/
def P8826498851763070681.Spec : Prop :=
  ∀ n, P8826498851763070681.a n = A370137 (n + 1)

theorem P8826498851763070681.correct : P8826498851763070681.Spec := by
  intro n
  simp only [A370137, Nat.add_sub_cancel]

end A370137

/-! ## A370137.P2235412256005620603

`A174055(n+1)-A169609(A177427(n))`
-/

namespace A370137.P2235412256005620603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174055 (n + 1) - A169609 (A177427 n).toNat

end

end A370137.P2235412256005620603

namespace A370137

/-- `A174055(n+1)-A169609(A177427(n))` -/
def P2235412256005620603.Spec : Prop :=
  ∀ n, P2235412256005620603.a n = A370137 (n + 1)

end A370137

/-! ## A370137.P7144008430205797829

`A174055(n+1)-A040495(A063990(n+1))`
-/

namespace A370137.P7144008430205797829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174055 (n + 1) - A040495 (A063990 (n + 1)).toNat

end

end A370137.P7144008430205797829

namespace A370137

/-- `A174055(n+1)-A040495(A063990(n+1))` -/
def P7144008430205797829.Spec : Prop :=
  ∀ n, P7144008430205797829.a n = A370137 (n + 1)

end A370137

/-! ## A370137.P763511302782584903

`A174055(n+1)-A053669(A259933(n+1))`
-/

namespace A370137.P763511302782584903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174055 (n + 1) - A053669 (A259933 (n + 1)).toNat

end

end A370137.P763511302782584903

namespace A370137

/-- `A174055(n+1)-A053669(A259933(n+1))` -/
def P763511302782584903.Spec : Prop :=
  ∀ n, P763511302782584903.a n = A370137 (n + 1)

end A370137

/-! ## A370137.P691509216714970017

`A042963(eq[A147986(n+1), A284499(3*n+2)])`
-/

namespace A370137.P691509216714970017
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147986 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284499 (3 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042963 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A370137.P691509216714970017

namespace A370137

/-- `A042963(eq[A147986(n+1), A284499(3*n+2)])` -/
def P691509216714970017.Spec : Prop :=
  ∀ n, P691509216714970017.a n = A370137 (n + 1)

end A370137

/-!
# A370138: Arithmetic derivatives of the sums of three primorials > 1.

The programs for A370138, the canonical program `A370138.P16155713201803020346` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370138 has offset 1).

The definition of A370138 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A370137, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A370138.P16155713201803020346

`A003415(A370137(n+1))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A370138

/-- `A003415(A370137(n+1))` -/
def P16155713201803020346.Spec : Prop :=
  ∀ n, P16155713201803020346.a n = A370138 (n + 1)

theorem P16155713201803020346.correct : P16155713201803020346.Spec := by
  intro n
  simp only [A370138, Nat.add_sub_cancel]

end A370138

/-!
# A370139: Primes p such that the sums of three, five, and seven consecutive primes starting with p are prime.

The programs for A370139, there is no canonical definition to state claims against.
-/

/-! ## A370139.P2419394261772912705

`∩[A180948(n+1), A182121(n+1)]`
-/

namespace A370139.P2419394261772912705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182121 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370139.P2419394261772912705

/-! ## A370139.P7501190388339409141

`A000040(A288107(1+n))`
-/

namespace A370139.P7501190388339409141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A288107 (1 + n)).toNat

end

end A370139.P7501190388339409141

/-! ## A370139.P14803752293566963442

`A008578(A288107(n+1)+1)`
-/

namespace A370139.P14803752293566963442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A288107 (n + 1) + 1).toNat

end

end A370139.P14803752293566963442

/-! ## A370139.P14058049589155739234

`A065091(A288107(n+1)-1)`
-/

namespace A370139.P14058049589155739234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A288107 (n + 1) - 1).toNat

end

end A370139.P14058049589155739234

/-! ## A370139.P720215079832926407

`A240960(A288107(n+1)+1)`
-/

namespace A370139.P720215079832926407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240960 (A288107 (n + 1) + 1).toNat

end

end A370139.P720215079832926407

/-!
# A370143: Expansion of g.f. A(x) satisfying Sum_{n>=0} Product_{k=1..n} (x^k + 3*A(x)) = 1 + 4*Sum_{n>=1} x^(n*(n+1)/2).

The programs for A370143, there is no canonical definition to state claims against.
-/

/-! ## A370143.P16573480505477357087

`(-4)^n+1-A133890(A135867(n))`
-/

namespace A370143.P16573480505477357087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-4) ^ n + 1 - A133890 (A135867 n).toNat

end

end A370143.P16573480505477357087

/-!
# A370144: Expansion of g.f. A(x) satisfying Sum_{n>=0} Product_{k=1..n} (x^k + 4*A(x)) = 1 + 5*Sum_{n>=1} x^(n*(n+1)/2).

The programs for A370144, there is no canonical definition to state claims against.
-/

/-! ## A370144.P4710256607985722029

`(-5)^n-A139001(A059435(n)+1)%A000124(n)`
-/

namespace A370144.P4710256607985722029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-5) ^ n - Int.tmod (A139001 (A059435 n + 1).toNat) (A000124 n)

end

end A370144.P4710256607985722029

/-!
# A370150: Expansion of g.f. (1 - theta_4(x))/2 / Product_{n>=1} (1 - x^(2*n))^3.

The programs for A370150, there is no canonical definition to state claims against.
-/

/-! ## A370150.P9872410622264979534

`A370040(∑[n]+1)`
-/

namespace A370150.P9872410622264979534
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370040 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A370150.P9872410622264979534

/-!
# A370151: Column 1 of triangle A370040.

The programs for A370151, there is no canonical definition to state claims against.
-/

/-! ## A370151.P13606973420990907765

`A370040(∑[n+1]+2)`
-/

namespace A370151.P13606973420990907765
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370040 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A370151.P13606973420990907765

/-!
# A370152: Column 2 of triangle A370040.

The programs for A370152, there is no canonical definition to state claims against.
-/

/-! ## A370152.P9794083424321551549

`A370040(∑[n+2]+4)`
-/

namespace A370152.P9794083424321551549
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370040 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A370152.P9794083424321551549

/-!
# A370153: Expansion of g.f. (theta_3(x) - 1)/2 * Product_{n>=1} (1 - x^(4*n-2)) / (1 - x^(4*n)).

The programs for A370153, there is no canonical definition to state claims against.
-/

/-! ## A370153.P7037962518586867648

`A370041(∑[n]+1)`
-/

namespace A370153.P7037962518586867648
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370041 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A370153.P7037962518586867648

/-!
# A370154: Column 1 of triangle A370041.

The programs for A370154, there is no canonical definition to state claims against.
-/

/-! ## A370154.P14675768139054354432

`A370041(∑[n+1]+2)`
-/

namespace A370154.P14675768139054354432
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370041 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A370154.P14675768139054354432

/-!
# A370155: Column 2 of triangle A370041.

The programs for A370155, there is no canonical definition to state claims against.
-/

/-! ## A370155.P9413996149516411797

`A370041(∑[n+1]+5+n)`
-/

namespace A370155.P9413996149516411797
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370041 (∑ j ∈ Finset.range (n + 1), f1 j + 5 + n)

end

end A370155.P9413996149516411797

/-!
# A370156: Primes p such that (p-2)/3 is prime and 3*p+2 is composite.

The programs for A370156, there is no canonical definition to state claims against.
-/

/-! ## A370156.P15251672370365104819

`∩[A094524(n+1), A115058(n+1)]`
-/

namespace A370156.P15251672370365104819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115058 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370156.P15251672370365104819

/-! ## A370156.P12463929095359500335

`∩[A115058(n+1), A162337(n+1)]`
-/

namespace A370156.P12463929095359500335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162337 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370156.P12463929095359500335

/-! ## A370156.P1307351953062717777

`∩[A094524(n+1), A153170(n+1)]`
-/

namespace A370156.P1307351953062717777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094524 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153170 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370156.P1307351953062717777

/-! ## A370156.P16620498887301706903

`∩[A153170(n+1), A162337(n+1)]`
-/

namespace A370156.P16620498887301706903
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153170 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162337 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370156.P16620498887301706903

/-!
# A370157: Primes p such that both 3p+2 and (p-2)/3 are composite or 0.

The programs for A370157, the canonical program `A370157.P647091250553800908` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370157 has offset 1).

The definition of A370157 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 709 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370157.P7724980397436941251

`∩[A115058(n+1), A169647(n+1)]`
-/

namespace A370157.P7724980397436941251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115058 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169647 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370157.P7724980397436941251

namespace A370157

/-- `∩[A115058(n+1), A169647(n+1)]` -/
def P7724980397436941251.Spec : Prop :=
  ∀ n, (P7724980397436941251.a n : ℤ) = A370157 (n + 1)

end A370157

/-! ## A370157.P647091250553800908

`∩[A153170(n+1), A169647(n+1)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A370157

/-- `∩[A153170(n+1), A169647(n+1)]` -/
def P647091250553800908.Spec : Prop :=
  ∀ n, (P647091250553800908.a n : ℤ) = A370157 (n + 1)

theorem P647091250553800908.correct : P647091250553800908.Spec := by
  intro n
  simp only [A370157, Nat.add_sub_cancel]

end A370157

/-!
# A370158: a(n) is the number of prime quadruples of the form {p, p+2, p+6, p+12} with p < 10^n.

The programs for A370158, there is no canonical definition to state claims against.
-/

/-! ## A370158.P1231678009081896010

`A044046(n)+A001222(A000165(n))`
-/

namespace A370158.P1231678009081896010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A044046 n + A001222 (A000165 n).toNat

end

end A370158.P1231678009081896010

/-! ## A370158.P15032387230750411859

`A327686(A037444(n))+A210342(n)`
-/

namespace A370158.P15032387230750411859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327686 (A037444 n).toNat + A210342 n

end

end A370158.P15032387230750411859

/-!
# A370159: Coefficient of x^n in the expansion of ( (1+x) * (1+x+x^2)^2 )^n.

The programs for A370159, the canonical program `A370159.P3780810658589391024` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370159 has offset 0).

The definition of A370159 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370159.P3780810658589391024

`∑{#}[n, C(2*n-#, #)*C(2*n, n+#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370159

/-- `∑{#}[n, C(2*n-#, #)*C(2*n, n+#)]` -/
def P3780810658589391024.Spec : Prop :=
  ∀ n, (P3780810658589391024.a n : ℤ) = A370159 n

theorem P3780810658589391024.correct : P3780810658589391024.Spec := by
  intro n
  simp only [A370159]

end A370159

/-! ## A370159.P3152791556863041519

`A114422(∑[4*n])`
-/

namespace A370159.P3152791556863041519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114422 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370159.P3152791556863041519

namespace A370159

/-- `A114422(∑[4*n])` -/
def P3152791556863041519.Spec : Prop :=
  ∀ n, P3152791556863041519.a n = A370159 n

end A370159

/-! ## A370159.P10533128527550417143

`record[A003982(n)*A114422(n)]`
-/

namespace A370159.P10533128527550417143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A114422 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370159.P10533128527550417143

namespace A370159

/-- `record[A003982(n)*A114422(n)]` -/
def P10533128527550417143.Spec : Prop :=
  ∀ n, P10533128527550417143.a n = A370159 n

end A370159

/-! ## A370159.P712641458207507835

`record[gcd(A003987(n), A114422(n))]`
-/

namespace A370159.P712641458207507835
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A114422 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370159.P712641458207507835

namespace A370159

/-- `record[gcd(A003987(n), A114422(n))]` -/
def P712641458207507835.Spec : Prop :=
  ∀ n, (P712641458207507835.a n : ℤ) = A370159 n

end A370159

/-!
# A370160: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x+x^2)^2 )^n.

The programs for A370160, the canonical program `A370160.P17863317938749678054` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370160 has offset 0).

The definition of A370160 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370160.P17863317938749678054

`∑{#}[floor(n/2), C(2*n, #)*C(4*n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370160

/-- `∑{#}[floor(n/2), C(2*n, #)*C(4*n-#, n-2*#)]` -/
def P17863317938749678054.Spec : Prop :=
  ∀ n, (P17863317938749678054.a n : ℤ) = A370160 n

theorem P17863317938749678054.correct : P17863317938749678054.Spec := by
  intro n
  simp only [A370160]

end A370160

/-!
# A370161: a(n) is the dimension of the multilinear part of the free flexible algebra with n generators.

The programs for A370161, there is no canonical definition to state claims against.
-/

/-! ## A370161.P15527040979156524622

`A337721(2*n)-A337683(A337716(n+1))`
-/

namespace A370161.P15527040979156524622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337721 (2 * n) - A337683 (A337716 (n + 1)).toNat

end

end A370161.P15527040979156524622

/-!
# A370162: Semiprimes that are the sum of two successive semiprimes and also the sum of three successive semiprimes.

The programs for A370162, the canonical program `A370162.P16880461024669532714` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370162 has offset 1).

The definition of A370162 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 972 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370162.P16880461024669532714

`∩[A092192(n+1), A131610(n+1)]`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A370162

/-- `∩[A092192(n+1), A131610(n+1)]` -/
def P16880461024669532714.Spec : Prop :=
  ∀ n, (P16880461024669532714.a n : ℤ) = A370162 (n + 1)

theorem P16880461024669532714.correct : P16880461024669532714.Spec := by
  intro n
  simp only [A370162, Nat.add_sub_cancel]

end A370162

/-! ## A370162.P7908609936302469708

`∩[A118717(n+1), A131610(n+1)]`
-/

namespace A370162.P7908609936302469708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118717 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131610 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370162.P7908609936302469708

namespace A370162

/-- `∩[A118717(n+1), A131610(n+1)]` -/
def P7908609936302469708.Spec : Prop :=
  ∀ n, (P7908609936302469708.a n : ℤ) = A370162 (n + 1)

end A370162

/-!
# A370163: a(0) = 2, a(n) = (-1)^n + (-2)^n + (1/2) * Sum_{j=1..n} (1-(-1)^j-(-2)^j) * binomial(n,j) * a(n-j) for n > 0.

The programs for A370163, there is no canonical definition to state claims against.
-/

/-! ## A370163.P14630469815576402724

`A163575(A027745(n)+4)`
-/

namespace A370163.P14630469815576402724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163575 (A027745 n + 4).toNat

end

end A370163.P14630469815576402724

/-! ## A370163.P356592489046640931

`A032742(A375607(n+1)+3)`
-/

namespace A370163.P356592489046640931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A375607 (n + 1) + 3).toNat

end

end A370163.P356592489046640931

/-!
# A370165: Number of labeled loop-graphs covering n vertices without a non-loop edge with loops at both ends.

The programs for A370165, there is no canonical definition to state claims against.
-/

/-! ## A370165.P7345420901334378956

`A131881(A052880(n))`
-/

namespace A370165.P7345420901334378956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131881 (A052880 n).toNat

end

end A370165.P7345420901334378956

/-!
# A370166: Number of unlabeled loop-graphs covering n vertices without a non-loop edge with loops at both ends.

The programs for A370166, there is no canonical definition to state claims against.
-/

/-! ## A370166.P17598530206349304502

`row(∑{#}[n*a(n-1), #]+1)` with `a(0)=1, a(1)=0, a(2)=3`
-/

namespace A370166.P17598530206349304502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0, 3] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ k ∈ Finset.range (f1 n + 1), k + 1)

end

end A370166.P17598530206349304502

/-! ## A370166.P5860798773816656749

`A104568(C(n!, 2))`
-/

namespace A370166.P5860798773816656749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104568 (Nat.choose (Nat.factorial n) 2)

end

end A370166.P5860798773816656749

/-!
# A370167: Irregular triangle read by rows where T(n,k) is the number of unlabeled simple graphs covering n vertices with k = 0..binomial(n,2) edges.

The programs for A370167, there is no canonical definition to state claims against.
-/

/-! ## A370167.P17392602314053944676

`A268318(A054548(n))`
-/

namespace A370167.P17392602314053944676
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A268318 (A054548 n).toNat

end

end A370167.P17392602314053944676

/-! ## A370167.P3895870905025283495

`A182907(A054548(n)+1)`
-/

namespace A370167.P3895870905025283495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182907 (A054548 n + 1).toNat

end

end A370167.P3895870905025283495

/-! ## A370167.P1269317369715738161

`A328114(A054548(n)^A239660(n+1))`
-/

namespace A370167.P1269317369715738161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328114 (SequenceMachineLib.roundAway ((A054548 n : ℚ) ^ (A239660 (n + 1) : ℤ))).toNat

end

end A370167.P1269317369715738161

/-! ## A370167.P4939191104965774486

`A122172(n+3)%A237686(A054548(n))`
-/

namespace A370167.P4939191104965774486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A122172 (n + 3)) (A237686 (A054548 n).toNat)

end

end A370167.P4939191104965774486

/-!
# A370168: Number of unlabeled loop-graphs with n vertices and at most n edges.

The programs for A370168, there is no canonical definition to state claims against.
-/

/-! ## A370168.P537341850297884223

`A000245(n)+A000005(A330676(n))`
-/

namespace A370168.P537341850297884223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 n + A000005 (A330676 n).toNat

end

end A370168.P537341850297884223

/-! ## A370168.P17367151804992073191

`A001462(A368576(n)+A334630(n))`
-/

namespace A370168.P17367151804992073191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A368576 n + A334630 n).toNat

end

end A370168.P17367151804992073191

/-!
# A370169: Number of unlabeled loop-graphs covering n vertices with at most n edges.

The programs for A370169, there is no canonical definition to state claims against.
-/

/-! ## A370169.P10148477693377178447

`A094539(n)+A000196(A000984(n))`
-/

namespace A370169.P10148477693377178447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094539 n + A000196 (A000984 n).toNat

end

end A370169.P10148477693377178447

/-! ## A370169.P11399019333211296546

`A290110(ceil(log(n+1))^comp[2*n+3])`
-/

namespace A370169.P11399019333211296546
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290110 (⌈Real.log (n + 1 : ℝ)⌉ ^ SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n).toNat

end

end A370169.P11399019333211296546

/-! ## A370169.P4848538790727211408

`A130446(A073063(n))`
-/

namespace A370169.P4848538790727211408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130446 (A073063 n).toNat

end

end A370169.P4848538790727211408

/-!
# A370170: Coefficient of x^n in the expansion of (1+x+x^2)^(3*n).

The programs for A370170, the canonical program `A370170.P1397549823288995359` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370170 has offset 0).

The definition of A370170 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370170.P1397549823288995359

`∑{#}[floor(n/2), C(3*n, #)*C(3*n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370170

/-- `∑{#}[floor(n/2), C(3*n, #)*C(3*n-#, n-2*#)]` -/
def P1397549823288995359.Spec : Prop :=
  ∀ n, (P1397549823288995359.a n : ℤ) = A370170 n

theorem P1397549823288995359.correct : P1397549823288995359.Spec := by
  intro n
  simp only [A370170]

end A370170

/-! ## A370170.P9764578759848193416

`A094531(A062728(n))`
-/

namespace A370170.P9764578759848193416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094531 (A062728 n).toNat

end

end A370170.P9764578759848193416

namespace A370170

/-- `A094531(A062728(n))` -/
def P9764578759848193416.Spec : Prop :=
  ∀ n, P9764578759848193416.a n = A370170 n

end A370170

/-! ## A370170.P17658233016972606795

`A111808(A064225(n))`
-/

namespace A370170.P17658233016972606795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111808 (A064225 n).toNat

end

end A370170.P17658233016972606795

namespace A370170

/-- `A111808(A064225(n))` -/
def P17658233016972606795.Spec : Prop :=
  ∀ n, P17658233016972606795.a n = A370170 n

end A370170

/-! ## A370170.P16069224052114310583

`A071675(A139277(n))`
-/

namespace A370170.P16069224052114310583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071675 (A139277 n).toNat

end

end A370170.P16069224052114310583

namespace A370170

/-- `A071675(A139277(n))` -/
def P16069224052114310583.Spec : Prop :=
  ∀ n, P16069224052114310583.a n = A370170 n

end A370170

/-! ## A370170.P16487321896700662708

`A078802(A139274(n))`
-/

namespace A370170.P16487321896700662708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078802 (A139274 n).toNat

end

end A370170.P16487321896700662708

namespace A370170

/-- `A078802(A139274(n))` -/
def P16487321896700662708.Spec : Prop :=
  ∀ n, P16487321896700662708.a n = A370170 n

end A370170

/-!
# A370171: Coefficient of x^n in the expansion of ( (1+x) * (1+x+x^2)^3 )^n.

The programs for A370171, the canonical program `A370171.P13856263472796958172` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370171 has offset 0).

The definition of A370171 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370171.P13856263472796958172

`∑{#}[floor(n/2), C(3*n, #)*C(4*n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370171

/-- `∑{#}[floor(n/2), C(3*n, #)*C(4*n-#, n-2*#)]` -/
def P13856263472796958172.Spec : Prop :=
  ∀ n, (P13856263472796958172.a n : ℤ) = A370171 n

theorem P13856263472796958172.correct : P13856263472796958172.Spec := by
  intro n
  simp only [A370171]

end A370171

/-!
# A370172: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x+x^2)^3 )^n.

The programs for A370172, the canonical program `A370172.P9708036918157158969` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370172 has offset 0).

The definition of A370172 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370172.P9708036918157158969

`∑{#}[floor(n/2), C(3*n, #)*C(5*n-#, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370172

/-- `∑{#}[floor(n/2), C(3*n, #)*C(5*n-#, n-2*#)]` -/
def P9708036918157158969.Spec : Prop :=
  ∀ n, (P9708036918157158969.a n : ℤ) = A370172 n

theorem P9708036918157158969.correct : P9708036918157158969.Spec := by
  intro n
  simp only [A370172]

end A370172

/-! ## A370172.P17747982502996767678

`A114422(A062728(n))`
-/

namespace A370172.P17747982502996767678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114422 (A062728 n).toNat

end

end A370172.P17747982502996767678

namespace A370172

/-- `A114422(A062728(n))` -/
def P17747982502996767678.Spec : Prop :=
  ∀ n, P17747982502996767678.a n = A370172 n

end A370172

/-!
# A370173: Riordan array (1-x-x^2, x*(1+x)).

The programs for A370173, the canonical program `A370173.P37489099137745292` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370173 has offset 0).

The definition of A370173 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370173.P37489099137745292

`T(n-1,k-1)+T(n-2,k-1)` with `a(0)=1, a(1)=-1, a(2)=1, a(3)=-1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370173

/-- `T(n-1,k-1)+T(n-2,k-1)` -/
def P37489099137745292.Spec : Prop :=
  ∀ n, P37489099137745292.a n = A370173 n

theorem P37489099137745292.correct : P37489099137745292.Spec := by
  intro n
  simp only [A370173]

end A370173

/-! ## A370173.P2966521600695831881

`Δ[T(n-1,k-1)+T(n-2,k-1)]` with `a(0)=-1`
-/

namespace A370173.P2966521600695831881
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-1] fun n f1 =>
  SequenceMachineLib.triUpLeft f1 n + SequenceMachineLib.triUp2Left f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A370173.P2966521600695831881

namespace A370173

/-- `Δ[T(n-1,k-1)+T(n-2,k-1)]` -/
def P2966521600695831881.Spec : Prop :=
  ∀ n, P2966521600695831881.a n = A370173 n

end A370173

/-! ## A370173.P7432766338957894408

`T(n-1,k-1)-xor(T(n-2,k-1), -1)-1` with `a(0)=1, a(1)=-1, a(2)=1, a(3)=-1`
-/

namespace A370173.P7432766338957894408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 1, -1] fun n a =>
  SequenceMachineLib.triUpLeft a n - Int.xor (SequenceMachineLib.triUp2Left a n) (-1) - 1

end

end A370173.P7432766338957894408

namespace A370173

/-- `T(n-1,k-1)-xor(T(n-2,k-1), -1)-1` -/
def P7432766338957894408.Spec : Prop :=
  ∀ n, P7432766338957894408.a n = A370173 n

end A370173

/-! ## A370173.P7127620840381726044

`Δ[-A026729(n)]`
-/

namespace A370173.P7127620840381726044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A026729 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A370173.P7127620840381726044

namespace A370173

/-- `Δ[-A026729(n)]` -/
def P7127620840381726044.Spec : Prop :=
  ∀ n, P7127620840381726044.a n = A370173 n

end A370173

/-! ## A370173.P14586116035487208768

`-Δ[abs(A109466(n))]`
-/

namespace A370173.P14586116035487208768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A109466 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A370173.P14586116035487208768

namespace A370173

/-- `-Δ[abs(A109466(n))]` -/
def P14586116035487208768.Spec : Prop :=
  ∀ n, P14586116035487208768.a n = A370173 n

end A370173

/-! ## A370173.P1844919110254157762

`A026729(n)-A026729(1+n)`
-/

namespace A370173.P1844919110254157762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026729 n - A026729 (1 + n)

end

end A370173.P1844919110254157762

namespace A370173

/-- `A026729(n)-A026729(1+n)` -/
def P1844919110254157762.Spec : Prop :=
  ∀ n, P1844919110254157762.a n = A370173 n

end A370173

/-!
# A370174: Triangle read by rows: Riordan array (1/(1 - x), x*(1 + x)/(1 - x - x^2)).

The programs for A370174, the canonical program `A370174.P1788241038717116247` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370174 has offset 0).

The definition of A370174 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370174.P1788241038717116247

`A155112(n)+T(n-1,k)` with `a(0)=1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370174

/-- `A155112(n)+T(n-1,k)` -/
def P1788241038717116247.Spec : Prop :=
  ∀ n, P1788241038717116247.a n = A370174 n

theorem P1788241038717116247.correct : P1788241038717116247.Spec := by
  intro n
  simp only [A370174]

end A370174

/-! ## A370174.P3858985534424940102

`T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)-A028310(T(n-1,k-1))` with `a(0)=1, a(1)=1`
-/

namespace A370174.P3858985534424940102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp2 a n + SequenceMachineLib.triUp2Left a n) - A028310 (SequenceMachineLib.triUpLeft a n).toNat

end

end A370174.P3858985534424940102

namespace A370174

/-- `T(n-1,k)+T(n-1,k-1)+T(n-1,k-1)+T(n-2,k)+T(n-2,k-1)-A028310(T(n-1,k-1))` -/
def P3858985534424940102.Spec : Prop :=
  ∀ n, P3858985534424940102.a n = A370174 n

end A370174

/-! ## A370174.P15164662247165238886

`A295662(A155171(n+2))+A204330(A263859(n+1))`
-/

namespace A370174.P15164662247165238886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295662 (A155171 (n + 2)).toNat + A204330 (A263859 (n + 1)).toNat

end

end A370174.P15164662247165238886

namespace A370174

/-- `A295662(A155171(n+2))+A204330(A263859(n+1))` -/
def P15164662247165238886.Spec : Prop :=
  ∀ n, P15164662247165238886.a n = A370174 n

end A370174

/-! ## A370174.P5330985773123176206

`A228720(A080416(n))`
-/

namespace A370174.P5330985773123176206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228720 (A080416 n).toNat

end

end A370174.P5330985773123176206

namespace A370174

/-- `A228720(A080416(n))` -/
def P5330985773123176206.Spec : Prop :=
  ∀ n, P5330985773123176206.a n = A370174 n

end A370174

/-!
# A370175: a(n) = floor(x*a(n-1)) for n > 0 where x = (5+3*sqrt(5))/2, a(0) = 1.

The programs for A370175, the canonical program `A370175.P3786392147285437156` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370175 has offset 0).

The definition of A370175 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370175.P8813455709054499029

`ogf((1-x-x^2)/(1-6x+5x^3))`
-/

namespace A370175.P8813455709054499029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -6, 0, 5] n

end

end A370175.P8813455709054499029

namespace A370175

/-- `ogf((1-x-x^2)/(1-6x+5x^3))` -/
def P8813455709054499029.Spec : Prop :=
  ∀ n, P8813455709054499029.a n = A370175 n

/-- Found by the tactic `generating_function`. -/
theorem P8813455709054499029.correct : P8813455709054499029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370175, Nat.add_sub_cancel, A370175.P8813455709054499029.a, A370175.P3786392147285437156.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A370175

/-! ## A370175.P3786392147285437156

`6*a(n-1)-5*a(n-3)` with `a(0)=1, a(1)=5, a(2)=29`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370175

/-- `6*a(n-1)-5*a(n-3)` -/
def P3786392147285437156.Spec : Prop :=
  ∀ n, P3786392147285437156.a n = A370175 n

theorem P3786392147285437156.correct : P3786392147285437156.Spec := by
  intro n
  simp only [A370175]

end A370175

/-! ## A370175.P7131205501071503538

`∑{#}[n, A370174(C(n+1, 2)+#)*4^#]`
-/

namespace A370175.P7131205501071503538
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370174 (Nat.choose (n + 1) 2 + k) * (4 ^ k : ℤ)

end

end A370175.P7131205501071503538

namespace A370175

/-- `∑{#}[n, A370174(C(n+1, 2)+#)*4^#]` -/
def P7131205501071503538.Spec : Prop :=
  ∀ n, P7131205501071503538.a n = A370175 n

end A370175

/-! ## A370175.P2107136461226371116

`∑[ogf((-1+x+x^2)/(-1+5x+5x^2))]`
-/

namespace A370175.P2107136461226371116
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -5, -5] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370175.P2107136461226371116

namespace A370175

/-- `∑[ogf((-1+x+x^2)/(-1+5x+5x^2))]` -/
def P2107136461226371116.Spec : Prop :=
  ∀ n, P2107136461226371116.a n = A370175 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2107136461226371116.correct : P2107136461226371116.Spec := by
  sequence_tactic Tactics.keepers_merged [A370175] [A370175.P2107136461226371116.f1, A370175.P2107136461226371116.a, A370175.P3786392147285437156.a] []

end A370175

/-! ## A370175.P12858130727057008474

`floor((ϕ+2)*ϕ*a(n-1))` with `a(0)=1`
-/

namespace A370175.P12858130727057008474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(Real.goldenRatio + 2) * (Real.goldenRatio * (a (n - 1) : ℝ))⌋

end

end A370175.P12858130727057008474

namespace A370175

/-- `floor((ϕ+2)*ϕ*a(n-1))` -/
def P12858130727057008474.Spec : Prop :=
  ∀ n, P12858130727057008474.a n = A370175 n

end A370175

/-! ## A370175.P10598580371544932800

`floor((ϕ²²-1)*a(n-1))` with `a(0)=1`
-/

namespace A370175.P10598580371544932800
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊((Real.goldenRatio ^ 2) ^ 2 - 1) * (a (n - 1) : ℝ)⌋

end

end A370175.P10598580371544932800

namespace A370175

/-- `floor((ϕ²²-1)*a(n-1))` -/
def P10598580371544932800.Spec : Prop :=
  ∀ n, P10598580371544932800.a n = A370175 n

end A370175

/-! ## A370175.P13244131290648063826

`5*(a(n-1)+a(n-2))-1` with `a(0)=1, a(1)=5`
-/

namespace A370175.P13244131290648063826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  5 * (a (n - 1) + a (n - 2)) - 1

end

end A370175.P13244131290648063826

namespace A370175

/-- `5*(a(n-1)+a(n-2))-1` -/
def P13244131290648063826.Spec : Prop :=
  ∀ n, P13244131290648063826.a n = A370175 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13244131290648063826.correct : P13244131290648063826.Spec := by
  sequence_tactic Tactics.keepers_merged [A370175] [A370175.P13244131290648063826.a, A370175.P3786392147285437156.a] []

end A370175

/-! ## A370175.P16058390357536291303

`∑[A155119(n)]`
-/

namespace A370175.P16058390357536291303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155119 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370175.P16058390357536291303

namespace A370175

/-- `∑[A155119(n)]` -/
def P16058390357536291303.Spec : Prop :=
  ∀ n, P16058390357536291303.a n = A370175 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16058390357536291303.correct : P16058390357536291303.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370175] [A370175.P16058390357536291303.f1, A370175.P16058390357536291303.a, A370175.P3786392147285437156.a] [A155119, A155119.P13486849663267032112.a]

end A370175

/-!
# A370176: a(n) = floor(x*a(n-1)) for n > 0 where x = 3+sqrt(15), a(0) = 1.

The programs for A370176, the canonical program `A370176.P13697922646488093336` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370176 has offset 0).

The definition of A370176 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370176.P3683883655889718992

`ogf((1-x-x^2)/(1-7x+6x^3))`
-/

namespace A370176.P3683883655889718992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -7, 0, 6] n

end

end A370176.P3683883655889718992

namespace A370176

/-- `ogf((1-x-x^2)/(1-7x+6x^3))` -/
def P3683883655889718992.Spec : Prop :=
  ∀ n, P3683883655889718992.a n = A370176 n

/-- Found by the tactic `generating_function`. -/
theorem P3683883655889718992.correct : P3683883655889718992.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370176, Nat.add_sub_cancel, A370176.P3683883655889718992.a, A370176.P13697922646488093336.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A370176

/-! ## A370176.P13697922646488093336

`7*a(n-1)-6*a(n-3)` with `a(0)=1, a(1)=6, a(2)=41`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370176

/-- `7*a(n-1)-6*a(n-3)` -/
def P13697922646488093336.Spec : Prop :=
  ∀ n, P13697922646488093336.a n = A370176 n

theorem P13697922646488093336.correct : P13697922646488093336.Spec := by
  intro n
  simp only [A370176]

end A370176

/-! ## A370176.P11058270283129263695

`∑{#}[n, A370174(C(n+1, 2)+#)*5^#]`
-/

namespace A370176.P11058270283129263695
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370174 (Nat.choose (n + 1) 2 + k) * (5 ^ k : ℤ)

end

end A370176.P11058270283129263695

namespace A370176

/-- `∑{#}[n, A370174(C(n+1, 2)+#)*5^#]` -/
def P11058270283129263695.Spec : Prop :=
  ∀ n, P11058270283129263695.a n = A370176 n

end A370176

/-! ## A370176.P6373638544685505545

`((30-7*sqrt(15))*(3-sqrt(15))^n+(30+7*sqrt(15))*(3+sqrt(15))^n+6)/66`
-/

namespace A370176.P6373638544685505545
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((30 - 7 * Real.sqrt (15 : ℝ)) * (3 - Real.sqrt (15 : ℝ)) ^ n + (30 + 7 * Real.sqrt (15 : ℝ)) * (3 + Real.sqrt (15 : ℝ)) ^ n + 6) / 66

end

end A370176.P6373638544685505545

namespace A370176

/-- `((30-7*sqrt(15))*(3-sqrt(15))^n+(30+7*sqrt(15))*(3+sqrt(15))^n+6)/66` -/
def P6373638544685505545.Spec : Prop :=
  ∀ n, P6373638544685505545.a n = (A370176 n : ℝ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P6373638544685505545.correct : P6373638544685505545.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A370176, Nat.add_sub_cancel, A370176.P6373638544685505545.a, A370176.P13697922646488093336.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h3 := ih m (by omega)
      simp only [A370176, Nat.add_sub_cancel, A370176.P6373638544685505545.a, A370176.P13697922646488093336.a, SequenceMachineLib.memo_apply] at h1 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h3 ⊢
      rw [← h1, ← h3]
      first | ((try field_simp); ring_nf; (try simp (disch := positivity) only [Real.sq_sqrt, SequenceMachineLib.sqrt_pow_three, SequenceMachineLib.sqrt_pow_four, SequenceMachineLib.sqrt_pow_five, SequenceMachineLib.sqrt_pow_six]); (try ring_nf))

end A370176

/-! ## A370176.P3679535136672650094

`∑[ogf((-1+x+x^2)/(-1+6x+6x^2))]`
-/

namespace A370176.P3679535136672650094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -6, -6] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370176.P3679535136672650094

namespace A370176

/-- `∑[ogf((-1+x+x^2)/(-1+6x+6x^2))]` -/
def P3679535136672650094.Spec : Prop :=
  ∀ n, P3679535136672650094.a n = A370176 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3679535136672650094.correct : P3679535136672650094.Spec := by
  sequence_tactic Tactics.keepers_merged [A370176] [A370176.P3679535136672650094.f1, A370176.P3679535136672650094.a, A370176.P13697922646488093336.a] []

end A370176

/-! ## A370176.P4758526384115793533

`6*(a(n-1)+a(n-2))-1` with `a(0)=1, a(1)=6`
-/

namespace A370176.P4758526384115793533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6] fun n a =>
  6 * (a (n - 1) + a (n - 2)) - 1

end

end A370176.P4758526384115793533

namespace A370176

/-- `6*(a(n-1)+a(n-2))-1` -/
def P4758526384115793533.Spec : Prop :=
  ∀ n, P4758526384115793533.a n = A370176 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4758526384115793533.correct : P4758526384115793533.Spec := by
  sequence_tactic Tactics.keepers_merged [A370176] [A370176.P4758526384115793533.a, A370176.P13697922646488093336.a] []

end A370176

/-! ## A370176.P11963077642145168799

`∑[A155127(n)]`
-/

namespace A370176.P11963077642145168799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155127 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370176.P11963077642145168799

namespace A370176

/-- `∑[A155127(n)]` -/
def P11963077642145168799.Spec : Prop :=
  ∀ n, P11963077642145168799.a n = A370176 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11963077642145168799.correct : P11963077642145168799.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370176] [A370176.P11963077642145168799.f1, A370176.P11963077642145168799.a, A370176.P13697922646488093336.a] [A155127, A155127.P4307539489232502270.a]

end A370176

/-!
# A370177: a(n) = floor(x*a(n-1)) for n > 0 where x = (7 + sqrt(77))/2, a(0) = 1.

The programs for A370177, the canonical program `A370177.P6279114644926676527` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370177 has offset 0).

The definition of A370177 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370177.P7805623516091034172

`ogf((1-x-x^2)/(1-8x+7x^3))`
-/

namespace A370177.P7805623516091034172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -8, 0, 7] n

end

end A370177.P7805623516091034172

namespace A370177

/-- `ogf((1-x-x^2)/(1-8x+7x^3))` -/
def P7805623516091034172.Spec : Prop :=
  ∀ n, P7805623516091034172.a n = A370177 n

/-- Found by the tactic `generating_function`. -/
theorem P7805623516091034172.correct : P7805623516091034172.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370177, Nat.add_sub_cancel, A370177.P7805623516091034172.a, A370177.P6279114644926676527.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A370177

/-! ## A370177.P6279114644926676527

`8*a(n-1)-7*a(n-3)` with `a(0)=1, a(1)=7, a(2)=55`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370177

/-- `8*a(n-1)-7*a(n-3)` -/
def P6279114644926676527.Spec : Prop :=
  ∀ n, P6279114644926676527.a n = A370177 n

theorem P6279114644926676527.correct : P6279114644926676527.Spec := by
  intro n
  simp only [A370177]

end A370177

/-! ## A370177.P4589069046354385936

`∑{#}[n, A370174(C(n+1, 2)+#)*6^#]`
-/

namespace A370177.P4589069046354385936
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370174 (Nat.choose (n + 1) 2 + k) * (6 ^ k : ℤ)

end

end A370177.P4589069046354385936

namespace A370177

/-- `∑{#}[n, A370174(C(n+1, 2)+#)*6^#]` -/
def P4589069046354385936.Spec : Prop :=
  ∀ n, P4589069046354385936.a n = A370177 n

end A370177

/-! ## A370177.P2723432243362398474

`∑[ogf((-1+x+x^2)/(-1+7x+7x^2))]`
-/

namespace A370177.P2723432243362398474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -7, -7] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370177.P2723432243362398474

namespace A370177

/-- `∑[ogf((-1+x+x^2)/(-1+7x+7x^2))]` -/
def P2723432243362398474.Spec : Prop :=
  ∀ n, P2723432243362398474.a n = A370177 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2723432243362398474.correct : P2723432243362398474.Spec := by
  sequence_tactic Tactics.keepers_merged [A370177] [A370177.P2723432243362398474.f1, A370177.P2723432243362398474.a, A370177.P6279114644926676527.a] []

end A370177

/-! ## A370177.P10763450901296746887

`7*(a(n-1)+a(n-2))-1` with `a(0)=1, a(1)=7`
-/

namespace A370177.P10763450901296746887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7] fun n a =>
  7 * (a (n - 1) + a (n - 2)) - 1

end

end A370177.P10763450901296746887

namespace A370177

/-- `7*(a(n-1)+a(n-2))-1` -/
def P10763450901296746887.Spec : Prop :=
  ∀ n, P10763450901296746887.a n = A370177 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10763450901296746887.correct : P10763450901296746887.Spec := by
  sequence_tactic Tactics.keepers_merged [A370177] [A370177.P10763450901296746887.a, A370177.P6279114644926676527.a] []

end A370177

/-! ## A370177.P7601474412722261069

`∑[A155130(n)]`
-/

namespace A370177.P7601474412722261069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155130 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370177.P7601474412722261069

namespace A370177

/-- `∑[A155130(n)]` -/
def P7601474412722261069.Spec : Prop :=
  ∀ n, P7601474412722261069.a n = A370177 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7601474412722261069.correct : P7601474412722261069.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370177] [A370177.P7601474412722261069.f1, A370177.P7601474412722261069.a, A370177.P6279114644926676527.a] [A155130, A155130.P7791367495976852363.a]

end A370177

/-!
# A370178: a(n) = floor(x*a(n-1)) for n > 0 where x = 4 + 2*sqrt(6), a(0) = 1.

The programs for A370178, the canonical program `A370178.P18190965325194108617` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370178 has offset 0).

The definition of A370178 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370178.P8460395218596066738

`ogf((1-x-x^2)/(1-9x+8x^3))`
-/

namespace A370178.P8460395218596066738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -9, 0, 8] n

end

end A370178.P8460395218596066738

namespace A370178

/-- `ogf((1-x-x^2)/(1-9x+8x^3))` -/
def P8460395218596066738.Spec : Prop :=
  ∀ n, P8460395218596066738.a n = A370178 n

/-- Found by the tactic `generating_function`. -/
theorem P8460395218596066738.correct : P8460395218596066738.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370178, Nat.add_sub_cancel, A370178.P8460395218596066738.a, A370178.P18190965325194108617.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A370178

/-! ## A370178.P18190965325194108617

`9*a(n-1)-8*a(n-3)` with `a(0)=1, a(1)=8, a(2)=71`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370178

/-- `9*a(n-1)-8*a(n-3)` -/
def P18190965325194108617.Spec : Prop :=
  ∀ n, P18190965325194108617.a n = A370178 n

theorem P18190965325194108617.correct : P18190965325194108617.Spec := by
  intro n
  simp only [A370178]

end A370178

/-! ## A370178.P12704637979457945760

`∑{#}[n, A370174(C(n+1, 2)+#)*7^#]`
-/

namespace A370178.P12704637979457945760
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370174 (Nat.choose (n + 1) 2 + k) * (7 ^ k : ℤ)

end

end A370178.P12704637979457945760

namespace A370178

/-- `∑{#}[n, A370174(C(n+1, 2)+#)*7^#]` -/
def P12704637979457945760.Spec : Prop :=
  ∀ n, P12704637979457945760.a n = A370178 n

end A370178

/-! ## A370178.P15068810237844885651

`∑[ogf((-1+x+x^2)/(-1+8x+8x^2))]`
-/

namespace A370178.P15068810237844885651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -8, -8] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370178.P15068810237844885651

namespace A370178

/-- `∑[ogf((-1+x+x^2)/(-1+8x+8x^2))]` -/
def P15068810237844885651.Spec : Prop :=
  ∀ n, P15068810237844885651.a n = A370178 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15068810237844885651.correct : P15068810237844885651.Spec := by
  sequence_tactic Tactics.keepers_merged [A370178] [A370178.P15068810237844885651.f1, A370178.P15068810237844885651.a, A370178.P18190965325194108617.a] []

end A370178

/-! ## A370178.P15031076372479466724

`8*(a(n-1)+a(n-2))-1` with `a(0)=1, a(1)=8`
-/

namespace A370178.P15031076372479466724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8] fun n a =>
  8 * (a (n - 1) + a (n - 2)) - 1

end

end A370178.P15031076372479466724

namespace A370178

/-- `8*(a(n-1)+a(n-2))-1` -/
def P15031076372479466724.Spec : Prop :=
  ∀ n, P15031076372479466724.a n = A370178 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15031076372479466724.correct : P15031076372479466724.Spec := by
  sequence_tactic Tactics.keepers_merged [A370178] [A370178.P15031076372479466724.a, A370178.P18190965325194108617.a] []

end A370178

/-! ## A370178.P5949523657222363463

`∑[A155132(n)]`
-/

namespace A370178.P5949523657222363463
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155132 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370178.P5949523657222363463

namespace A370178

/-- `∑[A155132(n)]` -/
def P5949523657222363463.Spec : Prop :=
  ∀ n, P5949523657222363463.a n = A370178 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5949523657222363463.correct : P5949523657222363463.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370178] [A370178.P5949523657222363463.f1, A370178.P5949523657222363463.a, A370178.P18190965325194108617.a] [A155132, A155132.P6245764454362967706.a]

end A370178

/-!
# A370179: a(n) = floor(x*a(n-1)) for n > 0 where x = (9 + 3*sqrt(13))/2, a(0) = 1.

The programs for A370179, the canonical program `A370179.P9530412253200602903` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370179 has offset 0).

The definition of A370179 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370179.P9535390418381360508

`ogf((1-x-x^2)/(1-10x+9x^3))`
-/

namespace A370179.P9535390418381360508
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -10, 0, 9] n

end

end A370179.P9535390418381360508

namespace A370179

/-- `ogf((1-x-x^2)/(1-10x+9x^3))` -/
def P9535390418381360508.Spec : Prop :=
  ∀ n, P9535390418381360508.a n = A370179 n

/-- Found by the tactic `generating_function`. -/
theorem P9535390418381360508.correct : P9535390418381360508.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370179, Nat.add_sub_cancel, A370179.P9535390418381360508.a, A370179.P9530412253200602903.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A370179

/-! ## A370179.P9530412253200602903

`10*a(n-1)-9*a(n-3)` with `a(0)=1, a(1)=9, a(2)=89`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370179

/-- `10*a(n-1)-9*a(n-3)` -/
def P9530412253200602903.Spec : Prop :=
  ∀ n, P9530412253200602903.a n = A370179 n

theorem P9530412253200602903.correct : P9530412253200602903.Spec := by
  intro n
  simp only [A370179]

end A370179

/-! ## A370179.P15201309165654992010

`∑{#}[n, A370174(C(n+1, 2)+#)*8^#]`
-/

namespace A370179.P15201309165654992010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A370174 (Nat.choose (n + 1) 2 + k) * (8 ^ k : ℤ)

end

end A370179.P15201309165654992010

namespace A370179

/-- `∑{#}[n, A370174(C(n+1, 2)+#)*8^#]` -/
def P15201309165654992010.Spec : Prop :=
  ∀ n, P15201309165654992010.a n = A370179 n

end A370179

/-! ## A370179.P12134138983323648534

`∑[ogf((-1+x+x^2)/(-1+9x+9x^2))]`
-/

namespace A370179.P12134138983323648534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1] [1, -9, -9] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370179.P12134138983323648534

namespace A370179

/-- `∑[ogf((-1+x+x^2)/(-1+9x+9x^2))]` -/
def P12134138983323648534.Spec : Prop :=
  ∀ n, P12134138983323648534.a n = A370179 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12134138983323648534.correct : P12134138983323648534.Spec := by
  sequence_tactic Tactics.keepers_merged [A370179] [A370179.P12134138983323648534.f1, A370179.P12134138983323648534.a, A370179.P9530412253200602903.a] []

end A370179

/-! ## A370179.P3792027336017269224

`∑[A155144(n)]`
-/

namespace A370179.P3792027336017269224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155144 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370179.P3792027336017269224

namespace A370179

/-- `∑[A155144(n)]` -/
def P3792027336017269224.Spec : Prop :=
  ∀ n, P3792027336017269224.a n = A370179 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3792027336017269224.correct : P3792027336017269224.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370179] [A370179.P3792027336017269224.f1, A370179.P3792027336017269224.a, A370179.P9530412253200602903.a] [A155144, A155144.P2336757377884699321.a]

end A370179

/-! ## A370179.P2250445418298732023

`A155144(n)+a(A028310(n)-1)` with `a(0)=1`
-/

namespace A370179.P2250445418298732023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A155144 n + a (A028310 n - 1).toNat

end

end A370179.P2250445418298732023

namespace A370179

/-- `A155144(n)+a(A028310(n)-1)` -/
def P2250445418298732023.Spec : Prop :=
  ∀ n, P2250445418298732023.a n = A370179 n

end A370179

/-!
# A370180: Size of the group Z_3*/(Z_3*)^n, where Z_3 is the ring of 3-adic integers.

The programs for A370180, the canonical program `A370180.P11085315799731063641` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370180 has offset 1).

The definition of A370180 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370180.P7930753751446199944

`gcd(n+1, 2*3^dr(n))`
-/

namespace A370180.P7930753751446199944
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (n + 1) (2 * 3 ^ SequenceMachineLib.digitalRoot (n : ℤ))

end

end A370180.P7930753751446199944

namespace A370180

/-- `gcd(n+1, 2*3^dr(n))` -/
def P7930753751446199944.Spec : Prop :=
  ∀ n, (P7930753751446199944.a n : ℤ) = A370180 (n + 1)

end A370180

/-! ## A370180.P1874907800598186639

`(1+n%2)*3^val(n+1, 3)`
-/

namespace A370180.P1874907800598186639
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (1 + n % 2) * 3 ^ SequenceMachineLib.valuation (n + 1) 3

end

end A370180.P1874907800598186639

namespace A370180

/-- `(1+n%2)*3^val(n+1, 3)` -/
def P1874907800598186639.Spec : Prop :=
  ∀ n, (P1874907800598186639.a n : ℤ) = A370180 (n + 1)

end A370180

/-! ## A370180.P4913738632955247866

`3^val(n+1, 3)*Δ[floor(3*n/2)]`
-/

namespace A370180.P4913738632955247866
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(3 * n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 ^ SequenceMachineLib.valuation (n + 1) 3 : ℤ) * (f1 (n + 1) - f1 n)

end

end A370180.P4913738632955247866

namespace A370180

/-- `3^val(n+1, 3)*Δ[floor(3*n/2)]` -/
def P4913738632955247866.Spec : Prop :=
  ∀ n, P4913738632955247866.a n = A370180 (n + 1)

end A370180

/-! ## A370180.P11085315799731063641

`gcd(n+1, A259364(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370180

/-- `gcd(n+1, A259364(n))` -/
def P11085315799731063641.Spec : Prop :=
  ∀ n, (P11085315799731063641.a n : ℤ) = A370180 (n + 1)

theorem P11085315799731063641.correct : P11085315799731063641.Spec := by
  intro n
  simp only [A370180, Nat.add_sub_cancel]

end A370180

/-! ## A370180.P11851811433141067275

`gcd(1+n, A008776(row(n)))`
-/

namespace A370180.P11851811433141067275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A008776 (SequenceMachineLib.triRow n))

end

end A370180.P11851811433141067275

namespace A370180

/-- `gcd(1+n, A008776(row(n)))` -/
def P11851811433141067275.Spec : Prop :=
  ∀ n, (P11851811433141067275.a n : ℤ) = A370180 (n + 1)

end A370180

/-! ## A370180.P2724472635268602124

`A370565(n+1)/(n+1)`
-/

namespace A370180.P2724472635268602124
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370565 (n + 1) : ℚ) / (n + 1 : ℚ)

end

end A370180.P2724472635268602124

namespace A370180

/-- `A370565(n+1)/(n+1)` -/
def P2724472635268602124.Spec : Prop :=
  ∀ n, P2724472635268602124.a n = (A370180 (n + 1) : ℚ)

end A370180

/-! ## A370180.P5692398829169483429

`lcm(n%2+1, A038500(n+1))`
-/

namespace A370180.P5692398829169483429
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n % 2 + 1 : ℕ) : ℤ) (A038500 (n + 1))

end

end A370180.P5692398829169483429

namespace A370180

/-- `lcm(n%2+1, A038500(n+1))` -/
def P5692398829169483429.Spec : Prop :=
  ∀ n, (P5692398829169483429.a n : ℤ) = A370180 (n + 1)

end A370180

/-! ## A370180.P10606309110800777880

`A259445(A065331(n+1))`
-/

namespace A370180.P10606309110800777880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259445 (A065331 (n + 1)).toNat

end

end A370180.P10606309110800777880

namespace A370180

/-- `A259445(A065331(n+1))` -/
def P10606309110800777880.Spec : Prop :=
  ∀ n, P10606309110800777880.a n = A370180 (n + 1)

end A370180

/-! ## A370180.P7700199413810276558

`A000034(n)*A038500(n+1)`
-/

namespace A370180.P7700199413810276558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 n * A038500 (n + 1)

end

end A370180.P7700199413810276558

namespace A370180

/-- `A000034(n)*A038500(n+1)` -/
def P7700199413810276558.Spec : Prop :=
  ∀ n, P7700199413810276558.a n = A370180 (n + 1)

end A370180

/-! ## A370180.P16568489528464605610

`gcd(A006047(n), A259445(n+1))`
-/

namespace A370180.P16568489528464605610
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A006047 n) (A259445 (n + 1))

end

end A370180.P16568489528464605610

namespace A370180

/-- `gcd(A006047(n), A259445(n+1))` -/
def P16568489528464605610.Spec : Prop :=
  ∀ n, (P16568489528464605610.a n : ℤ) = A370180 (n + 1)

end A370180

/-! ## A370180.P4598110353129560678

`gcd(A258806(n), A367481(n+1))`
-/

namespace A370180.P4598110353129560678
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A258806 n) (A367481 (n + 1))

end

end A370180.P4598110353129560678

namespace A370180

/-- `gcd(A258806(n), A367481(n+1))` -/
def P4598110353129560678.Spec : Prop :=
  ∀ n, (P4598110353129560678.a n : ℤ) = A370180 (n + 1)

end A370180

/-! ## A370180.P7972321281037668984

`(A000035(n)+1)*A038500(n+1)`
-/

namespace A370180.P7972321281037668984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A000035 n + 1) * A038500 (n + 1)

end

end A370180.P7972321281037668984

namespace A370180

/-- `(A000035(n)+1)*A038500(n+1)` -/
def P7972321281037668984.Spec : Prop :=
  ∀ n, P7972321281037668984.a n = A370180 (n + 1)

end A370180

/-! ## A370180.P1007801344934378647

`A065331(n+1)/A160467(n+1)`
-/

namespace A370180.P1007801344934378647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065331 (n + 1) : ℚ) / (A160467 (n + 1) : ℚ)

end

end A370180.P1007801344934378647

namespace A370180

/-- `A065331(n+1)/A160467(n+1)` -/
def P1007801344934378647.Spec : Prop :=
  ∀ n, P1007801344934378647.a n = (A370180 (n + 1) : ℚ)

end A370180

/-! ## A370180.P16976718155039832534

`A259445(n+1)/A065330(n+1)`
-/

namespace A370180.P16976718155039832534
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A259445 (n + 1) : ℚ) / (A065330 (n + 1) : ℚ)

end

end A370180.P16976718155039832534

namespace A370180

/-- `A259445(n+1)/A065330(n+1)` -/
def P16976718155039832534.Spec : Prop :=
  ∀ n, P16976718155039832534.a n = (A370180 (n + 1) : ℚ)

end A370180

/-! ## A370180.P12381058861895116823

`(n+1)/A384042(A038502(n+1))`
-/

namespace A370180.P12381058861895116823
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A384042 (A038502 (n + 1)).toNat : ℚ)

end

end A370180.P12381058861895116823

namespace A370180

/-- `(n+1)/A384042(A038502(n+1))` -/
def P12381058861895116823.Spec : Prop :=
  ∀ n, P12381058861895116823.a n = (A370180 (n + 1) : ℚ)

end A370180

/-! ## A370180.P13887870376997492313

`A038500(n+1)*A100661(A006519(n+1))`
-/

namespace A370180.P13887870376997492313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038500 (n + 1) * A100661 (A006519 (n + 1)).toNat

end

end A370180.P13887870376997492313

namespace A370180

/-- `A038500(n+1)*A100661(A006519(n+1))` -/
def P13887870376997492313.Spec : Prop :=
  ∀ n, P13887870376997492313.a n = A370180 (n + 1)

end A370180

/-! ## A370180.P1684279005136757927

`A000265(n+1)/A065330(n+1)*A000034(n)`
-/

namespace A370180.P1684279005136757927
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000265 (n + 1) : ℚ) / (A065330 (n + 1) : ℚ) * (A000034 n : ℚ)

end

end A370180.P1684279005136757927

namespace A370180

/-- `A000265(n+1)/A065330(n+1)*A000034(n)` -/
def P1684279005136757927.Spec : Prop :=
  ∀ n, P1684279005136757927.a n = (A370180 (n + 1) : ℚ)

end A370180

/-! ## A370180.P17289594903131460577

`A065331(n+1)/A006519(n+1)*A000034(n)`
-/

namespace A370180.P17289594903131460577
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A065331 (n + 1) : ℚ) / (A006519 (n + 1) : ℚ) * (A000034 n : ℚ)

end

end A370180.P17289594903131460577

namespace A370180

/-- `A065331(n+1)/A006519(n+1)*A000034(n)` -/
def P17289594903131460577.Spec : Prop :=
  ∀ n, P17289594903131460577.a n = (A370180 (n + 1) : ℚ)

end A370180

/-! ## A370180.P9647718341003355290

`(A001651(n+2)-A001651(n+1))*A038500(n+1)`
-/

namespace A370180.P9647718341003355290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001651 (n + 2) - A001651 (n + 1)) * A038500 (n + 1)

end

end A370180.P9647718341003355290

namespace A370180

/-- `(A001651(n+2)-A001651(n+1))*A038500(n+1)` -/
def P9647718341003355290.Spec : Prop :=
  ∀ n, P9647718341003355290.a n = A370180 (n + 1)

end A370180

/-! ## A370180.P6669143999503965092

`gcd(A274601(n+1), A274601(A274601(n+1)))`
-/

namespace A370180.P6669143999503965092
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A274601 (n + 1)) (A274601 (A274601 (n + 1)).toNat)

end

end A370180.P6669143999503965092

namespace A370180

/-- `gcd(A274601(n+1), A274601(A274601(n+1)))` -/
def P6669143999503965092.Spec : Prop :=
  ∀ n, (P6669143999503965092.a n : ℤ) = A370180 (n + 1)

end A370180

/-!
# A370181: Size of the group Z_5*/(Z_5*)^n, where Z_5 is the ring of 5-adic integers.

The programs for A370181, the canonical program `A370181.P1112331727695384531` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370181 has offset 1).

The definition of A370181 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370181.P5920493946854480833

`A370566(1+n)/(n+1)`
-/

namespace A370181.P5920493946854480833
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370566 (1 + n) : ℚ) / (n + 1 : ℚ)

end

end A370181.P5920493946854480833

namespace A370181

/-- `A370566(1+n)/(n+1)` -/
def P5920493946854480833.Spec : Prop :=
  ∀ n, P5920493946854480833.a n = (A370181 (n + 1) : ℚ)

end A370181

/-! ## A370181.P13503271809088762881

`A377518(A132741(1+n))`
-/

namespace A370181.P13503271809088762881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377518 (A132741 (1 + n)).toNat

end

end A370181.P13503271809088762881

namespace A370181

/-- `A377518(A132741(1+n))` -/
def P13503271809088762881.Spec : Prop :=
  ∀ n, P13503271809088762881.a n = A370181 (n + 1)

end A370181

/-! ## A370181.P5365036283542644619

`gcd(A017273(n), A377518(n+1))`
-/

namespace A370181.P5365036283542644619
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A017273 n) (A377518 (n + 1))

end

end A370181.P5365036283542644619

namespace A370181

/-- `gcd(A017273(n), A377518(n+1))` -/
def P5365036283542644619.Spec : Prop :=
  ∀ n, (P5365036283542644619.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P1112331727695384531

`lcm(A060904(n+1), A133186(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370181

/-- `lcm(A060904(n+1), A133186(n))` -/
def P1112331727695384531.Spec : Prop :=
  ∀ n, (P1112331727695384531.a n : ℤ) = A370181 (n + 1)

theorem P1112331727695384531.correct : P1112331727695384531.Spec := by
  intro n
  simp only [A370181, Nat.add_sub_cancel]

end A370181

/-! ## A370181.P16687266097444218007

`(1+n)/A132739(A060819(n+1))`
-/

namespace A370181.P16687266097444218007
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + n : ℚ) / (A132739 (A060819 (n + 1)).toNat : ℚ)

end

end A370181.P16687266097444218007

namespace A370181

/-- `(1+n)/A132739(A060819(n+1))` -/
def P16687266097444218007.Spec : Prop :=
  ∀ n, P16687266097444218007.a n = (A370181 (n + 1) : ℚ)

end A370181

/-! ## A370181.P3355491129849895044

`(n+1)/A132739(A106621(n+1))`
-/

namespace A370181.P3355491129849895044
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A132739 (A106621 (n + 1)).toNat : ℚ)

end

end A370181.P3355491129849895044

namespace A370181

/-- `(n+1)/A132739(A106621(n+1))` -/
def P3355491129849895044.Spec : Prop :=
  ∀ n, P3355491129849895044.a n = (A370181 (n + 1) : ℚ)

end A370181

/-! ## A370181.P3998692853425566254

`gcd(A038502(n+1), A140730(n))`
-/

namespace A370181.P3998692853425566254
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A038502 (n + 1)) (A140730 n)

end

end A370181.P3998692853425566254

namespace A370181

/-- `gcd(A038502(n+1), A140730(n))` -/
def P3998692853425566254.Spec : Prop :=
  ∀ n, (P3998692853425566254.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P15984023604772773380

`gcd(A072436(n+1), A223346(A072436(n+1)))`
-/

namespace A370181.P15984023604772773380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072436 (n + 1)) (A223346 (A072436 (n + 1)).toNat)

end

end A370181.P15984023604772773380

namespace A370181

/-- `gcd(A072436(n+1), A223346(A072436(n+1)))` -/
def P15984023604772773380.Spec : Prop :=
  ∀ n, (P15984023604772773380.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P4125749993591432602

`gcd(n+1, A133632(n+1))`
-/

namespace A370181.P4125749993591432602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A133632 (n + 1))

end

end A370181.P4125749993591432602

namespace A370181

/-- `gcd(n+1, A133632(n+1))` -/
def P4125749993591432602.Spec : Prop :=
  ∀ n, (P4125749993591432602.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P18392537865312174298

`gcd(n+1, A026395(n+1))`
-/

namespace A370181.P18392537865312174298
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A026395 (n + 1))

end

end A370181.P18392537865312174298

namespace A370181

/-- `gcd(n+1, A026395(n+1))` -/
def P18392537865312174298.Spec : Prop :=
  ∀ n, (P18392537865312174298.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P16683472196560629578

`gcd(A005915(n), A117857(n+1))`
-/

namespace A370181.P16683472196560629578
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005915 n) (A117857 (n + 1))

end

end A370181.P16683472196560629578

namespace A370181

/-- `gcd(A005915(n), A117857(n+1))` -/
def P16683472196560629578.Spec : Prop :=
  ∀ n, (P16683472196560629578.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P11331250313062987076

`gcd(A072436(n+1), A223346(n+1))`
-/

namespace A370181.P11331250313062987076
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072436 (n + 1)) (A223346 (n + 1))

end

end A370181.P11331250313062987076

namespace A370181

/-- `gcd(A072436(n+1), A223346(n+1))` -/
def P11331250313062987076.Spec : Prop :=
  ∀ n, (P11331250313062987076.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P6112229397669872693

`gcd(A099603(n), A140730(n))`
-/

namespace A370181.P6112229397669872693
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A099603 n) (A140730 n)

end

end A370181.P6112229397669872693

namespace A370181

/-- `gcd(A099603(n), A140730(n))` -/
def P6112229397669872693.Spec : Prop :=
  ∀ n, (P6112229397669872693.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P4645474124176721174

`gcd(A003163(n), A132741(n+1))`
-/

namespace A370181.P4645474124176721174
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003163 n) (A132741 (n + 1))

end

end A370181.P4645474124176721174

namespace A370181

/-- `gcd(A003163(n), A132741(n+1))` -/
def P4645474124176721174.Spec : Prop :=
  ∀ n, (P4645474124176721174.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P8836459930741029199

`gcd(A063727(n), A140730(n))`
-/

namespace A370181.P8836459930741029199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A063727 n) (A140730 n)

end

end A370181.P8836459930741029199

namespace A370181

/-- `gcd(A063727(n), A140730(n))` -/
def P8836459930741029199.Spec : Prop :=
  ∀ n, (P8836459930741029199.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P15750769089162330267

`gcd(A041031(n), A140730(n))`
-/

namespace A370181.P15750769089162330267
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A041031 n) (A140730 n)

end

end A370181.P15750769089162330267

namespace A370181

/-- `gcd(A041031(n), A140730(n))` -/
def P15750769089162330267.Spec : Prop :=
  ∀ n, (P15750769089162330267.a n : ℤ) = A370181 (n + 1)

end A370181

/-! ## A370181.P558945440291465641

`gcd(n+1, 4*5^abs(n-1))`
-/

namespace A370181.P558945440291465641
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (4 * (5 : ℚ) ^ (|(n : ℤ) - 1| : ℤ)))

end

end A370181.P558945440291465641

namespace A370181

/-- `gcd(n+1, 4*5^abs(n-1))` -/
def P558945440291465641.Spec : Prop :=
  ∀ n, (P558945440291465641.a n : ℤ) = A370181 (n + 1)

end A370181

/-!
# A370182: Size of the group Z_7*/(Z_7*)^n, where Z_7 is the ring of 7-adic integers.

The programs for A370182, the canonical program `A370182.P17915311671938409757` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370182 has offset 1).

The definition of A370182 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370182.P16474795136828041403

`A370567(1+n)/(n+1)`
-/

namespace A370182.P16474795136828041403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370567 (1 + n) : ℚ) / (n + 1 : ℚ)

end

end A370182.P16474795136828041403

namespace A370182

/-- `A370567(1+n)/(n+1)` -/
def P16474795136828041403.Spec : Prop :=
  ∀ n, P16474795136828041403.a n = (A370182 (n + 1) : ℚ)

end A370182

/-! ## A370182.P11658942598975158352

`7^val(n+1, 7)*A065331(∏{p}[n+1, #])`
-/

namespace A370182.P11658942598975158352
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 ^ SequenceMachineLib.valuation (n + 1) 7 : ℤ) * A065331 (∏ p ∈ Nat.primeFactors (f1 n), p)

end

end A370182.P11658942598975158352

namespace A370182

/-- `7^val(n+1, 7)*A065331(∏{p}[n+1, #])` -/
def P11658942598975158352.Spec : Prop :=
  ∀ n, P11658942598975158352.a n = A370182 (n + 1)

end A370182

/-! ## A370182.P15096354784640744173

`A385555(n+1)/A242603(n+1)`
-/

namespace A370182.P15096354784640744173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A385555 (n + 1) : ℚ) / (A242603 (n + 1) : ℚ)

end

end A370182.P15096354784640744173

namespace A370182

/-- `A385555(n+1)/A242603(n+1)` -/
def P15096354784640744173.Spec : Prop :=
  ∀ n, P15096354784640744173.a n = (A370182 (n + 1) : ℚ)

end A370182

/-! ## A370182.P17915311671938409757

`gcd(n+1, A055272(A001227(n+1)))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370182

/-- `gcd(n+1, A055272(A001227(n+1)))` -/
def P17915311671938409757.Spec : Prop :=
  ∀ n, (P17915311671938409757.a n : ℤ) = A370182 (n + 1)

theorem P17915311671938409757.correct : P17915311671938409757.Spec := by
  intro n
  simp only [A370182, Nat.add_sub_cancel]

end A370182

/-! ## A370182.P8146641682669512856

`A132739(A268354(n+1)*A385555(n+1)/A132739(n+1))`
-/

namespace A370182.P8146641682669512856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132739 (SequenceMachineLib.roundAway ((A268354 (n + 1) * A385555 (n + 1) : ℚ) / (A132739 (n + 1) : ℚ))).toNat

end

end A370182.P8146641682669512856

namespace A370182

/-- `A132739(A268354(n+1)*A385555(n+1)/A132739(n+1))` -/
def P8146641682669512856.Spec : Prop :=
  ∀ n, P8146641682669512856.a n = A370182 (n + 1)

end A370182

/-! ## A370182.P6426422314477852913

`A259445(A268354(n+1)*A385555(n+1)/A259445(n+1))`
-/

namespace A370182.P6426422314477852913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259445 (SequenceMachineLib.roundAway ((A268354 (n + 1) * A385555 (n + 1) : ℚ) / (A259445 (n + 1) : ℚ))).toNat

end

end A370182.P6426422314477852913

namespace A370182

/-- `A259445(A268354(n+1)*A385555(n+1)/A259445(n+1))` -/
def P6426422314477852913.Spec : Prop :=
  ∀ n, P6426422314477852913.a n = A370182 (n + 1)

end A370182

/-! ## A370182.P12053613886577837631

`gcd(n+1, A055272(A003056(n)))`
-/

namespace A370182.P12053613886577837631
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A055272 (A003056 n).toNat)

end

end A370182.P12053613886577837631

namespace A370182

/-- `gcd(n+1, A055272(A003056(n)))` -/
def P12053613886577837631.Spec : Prop :=
  ∀ n, (P12053613886577837631.a n : ℤ) = A370182 (n + 1)

end A370182

/-! ## A370182.P15678524939828900998

`gcd(xor(n, -1), A085538(A016777(2*(n+2))))`
-/

namespace A370182.P15678524939828900998
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (Int.xor (n : ℤ) (-1)) (A085538 (A016777 (2 * (n + 2))).toNat)

end

end A370182.P15678524939828900998

namespace A370182

/-- `gcd(xor(n, -1), A085538(A016777(2*(n+2))))` -/
def P15678524939828900998.Spec : Prop :=
  ∀ n, (P15678524939828900998.a n : ℤ) = A370182 (n + 1)

end A370182

/-! ## A370182.P9194322601776440566

`gcd(n+1, A117859(n+1))`
-/

namespace A370182.P9194322601776440566
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A117859 (n + 1))

end

end A370182.P9194322601776440566

namespace A370182

/-- `gcd(n+1, A117859(n+1))` -/
def P9194322601776440566.Spec : Prop :=
  ∀ n, (P9194322601776440566.a n : ℤ) = A370182 (n + 1)

end A370182

/-! ## A370182.P16666785321289656279

`gcd(n+1, A055272(n))`
-/

namespace A370182.P16666785321289656279
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A055272 n)

end

end A370182.P16666785321289656279

namespace A370182

/-- `gcd(n+1, A055272(n))` -/
def P16666785321289656279.Spec : Prop :=
  ∀ n, (P16666785321289656279.a n : ℤ) = A370182 (n + 1)

end A370182

/-! ## A370182.P14099407660627502522

`gcd(n+1, Δ[7^n])`
-/

namespace A370182.P14099407660627502522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A370182.P14099407660627502522

namespace A370182

/-- `gcd(n+1, Δ[7^n])` -/
def P14099407660627502522.Spec : Prop :=
  ∀ n, (P14099407660627502522.a n : ℤ) = A370182 (n + 1)

end A370182

/-!
# A370183: Coefficient of x^n in the expansion of ( (1+x) * (1+x+x^3) )^n.

The programs for A370183, the canonical program `A370183.P1252371818534337820` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370183 has offset 0).

The definition of A370183 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370183.P1252371818534337820

`∑{#}[floor(n/3), C(n, #)*C(2*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370183

/-- `∑{#}[floor(n/3), C(n, #)*C(2*n-#, n-3*#)]` -/
def P1252371818534337820.Spec : Prop :=
  ∀ n, (P1252371818534337820.a n : ℤ) = A370183 n

theorem P1252371818534337820.correct : P1252371818534337820.Spec := by
  intro n
  simp only [A370183]

end A370183

/-! ## A370183.P12045648005908017138

`∑{#}[n, C(n, #)*A187925(#)]`
-/

namespace A370183.P12045648005908017138
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A187925 k

end

end A370183.P12045648005908017138

namespace A370183

/-- `∑{#}[n, C(n, #)*A187925(#)]` -/
def P12045648005908017138.Spec : Prop :=
  ∀ n, P12045648005908017138.a n = A370183 n

end A370183

/-!
# A370184: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x+x^3) )^n.

The programs for A370184, the canonical program `A370184.P8099722777705016119` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370184 has offset 0).

The definition of A370184 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370184.P8099722777705016119

`∑{#}[floor(n/3), C(n, #)*C(3*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370184

/-- `∑{#}[floor(n/3), C(n, #)*C(3*n-#, n-3*#)]` -/
def P8099722777705016119.Spec : Prop :=
  ∀ n, (P8099722777705016119.a n : ℤ) = A370184 n

theorem P8099722777705016119.correct : P8099722777705016119.Spec := by
  intro n
  simp only [A370184]

end A370184

/-!
# A370185: Coefficient of x^n in the expansion of (1+x+x^3)^(2*n).

The programs for A370185, the canonical program `A370185.P15676865343058281984` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370185 has offset 0).

The definition of A370185 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370185.P15676865343058281984

`∑{#}[floor(n/3), C(2*n, #)*C(2*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370185

/-- `∑{#}[floor(n/3), C(2*n, #)*C(2*n-#, n-3*#)]` -/
def P15676865343058281984.Spec : Prop :=
  ∀ n, (P15676865343058281984.a n : ℤ) = A370185 n

theorem P15676865343058281984.correct : P15676865343058281984.Spec := by
  intro n
  simp only [A370185]

end A370185

/-! ## A370185.P11200126534202023293

`A192440(2*n)`
-/

namespace A370185.P11200126534202023293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192440 (2 * n)

end

end A370185.P11200126534202023293

namespace A370185

/-- `A192440(2*n)` -/
def P11200126534202023293.Spec : Prop :=
  ∀ n, P11200126534202023293.a n = A370185 n

end A370185

/-! ## A370185.P3280947724769635284

`record[A192440(n)/(-1)^n]`
-/

namespace A370185.P3280947724769635284
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A192440 n : ℚ) / ((-1) ^ n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370185.P3280947724769635284

namespace A370185

/-- `record[A192440(n)/(-1)^n]` -/
def P3280947724769635284.Spec : Prop :=
  ∀ n, P3280947724769635284.a n = (A370185 n : ℚ)

end A370185

/-! ## A370185.P8927634047598359298

`A038717(6*n²)`
-/

namespace A370185.P8927634047598359298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038717 (6 * n ^ 2)

end

end A370185.P8927634047598359298

namespace A370185

/-- `A038717(6*n²)` -/
def P8927634047598359298.Spec : Prop :=
  ∀ n, P8927634047598359298.a n = A370185 n

end A370185

/-!
# A370186: Coefficient of x^n in the expansion of ( (1+x) * (1+x+x^3)^2 )^n.

The programs for A370186, the canonical program `A370186.P16736977756412482769` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370186 has offset 0).

The definition of A370186 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370186.P16736977756412482769

`∑{#}[floor(n/3), C(2*n, #)*C(3*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370186

/-- `∑{#}[floor(n/3), C(2*n, #)*C(3*n-#, n-3*#)]` -/
def P16736977756412482769.Spec : Prop :=
  ∀ n, (P16736977756412482769.a n : ℤ) = A370186 n

theorem P16736977756412482769.correct : P16736977756412482769.Spec := by
  intro n
  simp only [A370186]

end A370186

/-! ## A370186.P16394790355079964069

`A005843(A370184(n))-A005809(n)`
-/

namespace A370186.P16394790355079964069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A370184 n).toNat - A005809 n

end

end A370186.P16394790355079964069

namespace A370186

/-- `A005843(A370184(n))-A005809(n)` -/
def P16394790355079964069.Spec : Prop :=
  ∀ n, P16394790355079964069.a n = A370186 n

end A370186

/-!
# A370187: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x+x^3)^2 )^n.

The programs for A370187, the canonical program `A370187.P3369100309103882873` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370187 has offset 0).

The definition of A370187 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370187.P3369100309103882873

`∑{#}[floor(n/3), C(2*n, #)*C(4*n-#, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370187

/-- `∑{#}[floor(n/3), C(2*n, #)*C(4*n-#, n-3*#)]` -/
def P3369100309103882873.Spec : Prop :=
  ∀ n, (P3369100309103882873.a n : ℤ) = A370187 n

theorem P3369100309103882873.correct : P3369100309103882873.Spec := by
  intro n
  simp only [A370187]

end A370187

/-!
# A370188: a(n) = sqrt((A114052(n)^2 - 1)/27)/5.

The programs for A370188, the canonical program `A370188.P15568161150400754513` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370188 has offset 0).

The definition of A370188 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370188.P12792397903643742272

`ogf(x/(1-52x+x^2))`
-/

namespace A370188.P12792397903643742272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -52, 1] n

end

end A370188.P12792397903643742272

namespace A370188

/-- `ogf(x/(1-52x+x^2))` -/
def P12792397903643742272.Spec : Prop :=
  ∀ n, P12792397903643742272.a n = A370188 n

end A370188

/-! ## A370188.P15568161150400754513

`sqrt((A114052(n)²-1)/27)/5`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370188

/-- `sqrt((A114052(n)²-1)/27)/5` -/
def P15568161150400754513.Spec : Prop :=
  ∀ n, P15568161150400754513.a n = (A370188 n : ℝ)

end A370188

/-! ## A370188.P96032736224012860

`52*a(n-1)-a(n-2)` with `a(0)=0, a(1)=1`
-/

namespace A370188.P96032736224012860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1] fun n a =>
  52 * a (n - 1) - a (n - 2)

end

end A370188.P96032736224012860

namespace A370188

/-- `52*a(n-1)-a(n-2)` -/
def P96032736224012860.Spec : Prop :=
  ∀ n, P96032736224012860.a n = A370188 n

end A370188

/-! ## A370188.P8781434917460829952

`A001353(3*n)/15`
-/

namespace A370188.P8781434917460829952
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001353 (3 * n) : ℚ) / 15

end

end A370188.P8781434917460829952

namespace A370188

/-- `A001353(3*n)/15` -/
def P8781434917460829952.Spec : Prop :=
  ∀ n, P8781434917460829952.a n = (A370188 n : ℚ)

end A370188

/-! ## A370188.P16671178350867643903

`A052530(3*n)/30`
-/

namespace A370188.P16671178350867643903
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052530 (3 * n) : ℚ) / 30

end

end A370188.P16671178350867643903

namespace A370188

/-- `A052530(3*n)/30` -/
def P16671178350867643903.Spec : Prop :=
  ∀ n, P16671178350867643903.a n = (A370188 n : ℚ)

end A370188

/-! ## A370188.P3954136952850770548

`∑[A041043(2*n)]-A041043(2*n)`
-/

namespace A370188.P3954136952850770548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041043 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A041043 (2 * n)

end

end A370188.P3954136952850770548

namespace A370188

/-- `∑[A041043(2*n)]-A041043(2*n)` -/
def P3954136952850770548.Spec : Prop :=
  ∀ n, P3954136952850770548.a n = A370188 n

end A370188

/-! ## A370188.P18089194657060995928

`A042299(2*n+1)-A042299(2*n)`
-/

namespace A370188.P18089194657060995928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042299 (2 * n + 1) - A042299 (2 * n)

end

end A370188.P18089194657060995928

namespace A370188

/-- `A042299(2*n+1)-A042299(2*n)` -/
def P18089194657060995928.Spec : Prop :=
  ∀ n, P18089194657060995928.a n = A370188 n

end A370188

/-!
# A370189: Imaginary part of (1 + n*i)^n, where i is the imaginary unit.

The programs for A370189, the canonical program `A370189.P9734201600516408835` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370189 has offset 0).

The definition of A370189 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370189.P9734201600516408835

`∑{#}[floor((n-1)/2), C(n, 2*#+1)*n^(2*#+1)*(-1)^#]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370189

/-- `∑{#}[floor((n-1)/2), C(n, 2*#+1)*n^(2*#+1)*(-1)^#]` -/
def P9734201600516408835.Spec : Prop :=
  ∀ n, P9734201600516408835.a n = A370189 n

theorem P9734201600516408835.correct : P9734201600516408835.Spec := by
  intro n
  simp only [A370189]

end A370189

/-!
# A370191: a(n) is the numerator of the real part of 1/(1+i/2)^n, where i is the imaginary unit.

The programs for A370191, the canonical program `A370191.P15879030152017860517` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370191 has offset 0).

The definition of A370191 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 155 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370191.P10541178542015006094

`ogf((1-4x)/(1-8x+20x^2))`
-/

namespace A370191.P10541178542015006094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -4] [1, -8, 20] n

end

end A370191.P10541178542015006094

namespace A370191

/-- `ogf((1-4x)/(1-8x+20x^2))` -/
def P10541178542015006094.Spec : Prop :=
  ∀ n, P10541178542015006094.a n = A370191 n

/-- Found by the tactic `generating_function`. -/
theorem P10541178542015006094.correct : P10541178542015006094.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370191, Nat.add_sub_cancel, A370191.P10541178542015006094.a, A370191.P15879030152017860517.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A370191

/-! ## A370191.P15879030152017860517

`8*a(n-1)-20*a(n-2)` with `a(0)=1, a(1)=4`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370191

/-- `8*a(n-1)-20*a(n-2)` -/
def P15879030152017860517.Spec : Prop :=
  ∀ n, P15879030152017860517.a n = A370191 n

theorem P15879030152017860517.correct : P15879030152017860517.Spec := by
  intro n
  simp only [A370191]

end A370191

/-! ## A370191.P5221949231224429643

`2^n*A139011(n)`
-/

namespace A370191.P5221949231224429643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) * A139011 n

end

end A370191.P5221949231224429643

namespace A370191

/-- `2^n*A139011(n)` -/
def P5221949231224429643.Spec : Prop :=
  ∀ n, P5221949231224429643.a n = A370191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5221949231224429643.correct : P5221949231224429643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370191] [A370191.P5221949231224429643.a, A370191.P15879030152017860517.a] [A139011, A139011.P7080815601701033623.a]

end A370191

/-! ## A370191.P7459334447561238215

`Δ[A102486(n)]/4*2^n`
-/

namespace A370191.P7459334447561238215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102486 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / 4 * (2 ^ n : ℚ)

end

end A370191.P7459334447561238215

namespace A370191

/-- `Δ[A102486(n)]/4*2^n` -/
def P7459334447561238215.Spec : Prop :=
  ∀ n, P7459334447561238215.a n = (A370191 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7459334447561238215.correct : P7459334447561238215.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370191] [A370191.P7459334447561238215.f1, A370191.P7459334447561238215.a, A370191.P15879030152017860517.a] [A102486, A102486.P13871036396575024077.a]

end A370191

/-! ## A370191.P863387366019298078

`A139011(n)*A152166(2*n)`
-/

namespace A370191.P863387366019298078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139011 n * A152166 (2 * n)

end

end A370191.P863387366019298078

namespace A370191

/-- `A139011(n)*A152166(2*n)` -/
def P863387366019298078.Spec : Prop :=
  ∀ n, P863387366019298078.a n = A370191 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P863387366019298078.correct : P863387366019298078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370191] [A370191.P863387366019298078.a, A370191.P15879030152017860517.a] [A139011, A139011.P7080815601701033623.a, A152166, A152166.P11103362206813854241.a]

end A370191

/-! ## A370191.P13453342682660183071

`∑{#}[n, C(n, #)*A121622(#)]`
-/

namespace A370191.P13453342682660183071
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A121622 k

end

end A370191.P13453342682660183071

namespace A370191

/-- `∑{#}[n, C(n, #)*A121622(#)]` -/
def P13453342682660183071.Spec : Prop :=
  ∀ n, P13453342682660183071.a n = A370191 n

end A370191

/-!
# A370192: a(n) is the numerator of the imaginary part of 1/(1+i/2)^n, where i is the imaginary unit.

The programs for A370192, the canonical program `A370192.P4336511319577685218` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370192 has offset 0).

The definition of A370192 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370192.P4336511319577685218

`ogf(-2x/(1-8x+20x^2))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370192

/-- `ogf(-2x/(1-8x+20x^2))` -/
def P4336511319577685218.Spec : Prop :=
  ∀ n, P4336511319577685218.a n = A370192 n

theorem P4336511319577685218.correct : P4336511319577685218.Spec := by
  intro n
  simp only [A370192]

end A370192

/-! ## A370192.P17544403639133625234

`8*a(n-1)-20*a(n-2)` with `a(0)=0, a(1)=-2`
-/

namespace A370192.P17544403639133625234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, -2] fun n a =>
  8 * a (n - 1) - 20 * a (n - 2)

end

end A370192.P17544403639133625234

namespace A370192

/-- `8*a(n-1)-20*a(n-2)` -/
def P17544403639133625234.Spec : Prop :=
  ∀ n, P17544403639133625234.a n = A370192 n

/-- Found by the tactic `generating_function`. -/
theorem P17544403639133625234.correct : P17544403639133625234.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370192, Nat.add_sub_cancel, A370192.P17544403639133625234.a, A370192.P4336511319577685218.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A370192

/-!
# A370194: Coefficient of x^n in the expansion of ( (1+x) * (1+x^2)^2 )^n.

The programs for A370194, the canonical program `A370194.P15910960394625504435` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370194 has offset 0).

The definition of A370194 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370194.P15910960394625504435

`∑{#}[floor(n/2), C(2*n, #)*C(n, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370194

/-- `∑{#}[floor(n/2), C(2*n, #)*C(n, n-2*#)]` -/
def P15910960394625504435.Spec : Prop :=
  ∀ n, (P15910960394625504435.a n : ℤ) = A370194 n

theorem P15910960394625504435.correct : P15910960394625504435.Spec := by
  intro n
  simp only [A370194]

end A370194

/-! ## A370194.P12679143977485905863

`A048040(A233583(3*n+1))+1`
-/

namespace A370194.P12679143977485905863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048040 (A233583 (3 * n + 1)).toNat + 1

end

end A370194.P12679143977485905863

namespace A370194

/-- `A048040(A233583(3*n+1))+1` -/
def P12679143977485905863.Spec : Prop :=
  ∀ n, P12679143977485905863.a n = A370194 n

end A370194

/-! ## A370194.P11605427457180333624

`A116382(∑[4*n])`
-/

namespace A370194.P11605427457180333624
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116382 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370194.P11605427457180333624

namespace A370194

/-- `A116382(∑[4*n])` -/
def P11605427457180333624.Spec : Prop :=
  ∀ n, P11605427457180333624.a n = A370194 n

end A370194

/-!
# A370195: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x^2)^2 )^n.

The programs for A370195, the canonical program `A370195.P8935208415639856617` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370195 has offset 0).

The definition of A370195 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370195.P8935208415639856617

`∑{#}[floor(n/2), C(2*n, #)*C(2*n, n-2*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370195

/-- `∑{#}[floor(n/2), C(2*n, #)*C(2*n, n-2*#)]` -/
def P8935208415639856617.Spec : Prop :=
  ∀ n, (P8935208415639856617.a n : ℤ) = A370195 n

theorem P8935208415639856617.correct : P8935208415639856617.Spec := by
  intro n
  simp only [A370195]

end A370195

/-! ## A370195.P12882339010615042678

`A213742(∑[4*n])`
-/

namespace A370195.P12882339010615042678
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213742 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370195.P12882339010615042678

namespace A370195

/-- `A213742(∑[4*n])` -/
def P12882339010615042678.Spec : Prop :=
  ∀ n, P12882339010615042678.a n = A370195 n

end A370195

/-! ## A370195.P11264616813059410995

`A008287(6*n²)`
-/

namespace A370195.P11264616813059410995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008287 (6 * n ^ 2)

end

end A370195.P11264616813059410995

namespace A370195

/-- `A008287(6*n²)` -/
def P11264616813059410995.Spec : Prop :=
  ∀ n, P11264616813059410995.a n = A370195 n

end A370195

/-! ## A370195.P10891806130873165396

`A213887(A062728(n))`
-/

namespace A370195.P10891806130873165396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213887 (A062728 n).toNat

end

end A370195.P10891806130873165396

namespace A370195

/-- `A213887(A062728(n))` -/
def P10891806130873165396.Spec : Prop :=
  ∀ n, P10891806130873165396.a n = A370195 n

end A370195

/-! ## A370195.P11198196962212330804

`A295555(A062728(2*n)+n)`
-/

namespace A370195.P11198196962212330804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295555 (A062728 (2 * n) + (n : ℤ)).toNat

end

end A370195.P11198196962212330804

namespace A370195

/-- `A295555(A062728(2*n)+n)` -/
def P11198196962212330804.Spec : Prop :=
  ∀ n, P11198196962212330804.a n = A370195 n

end A370195

/-!
# A370196: Coefficient of x^n in the expansion of ( (1+x)^2 * (1+x^3) )^n.

The programs for A370196, the canonical program `A370196.P10057493527078058200` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370196 has offset 0).

The definition of A370196 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370196.P10057493527078058200

`∑{#}[floor(n/3), C(n, #)*C(2*n, n-3*#)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370196

/-- `∑{#}[floor(n/3), C(n, #)*C(2*n, n-3*#)]` -/
def P10057493527078058200.Spec : Prop :=
  ∀ n, (P10057493527078058200.a n : ℤ) = A370196 n

theorem P10057493527078058200.correct : P10057493527078058200.Spec := by
  intro n
  simp only [A370196]

end A370196

/-!
# A370197: a(n) is the number of ways to place n indistinguishable balls into n distinguishable boxes with at least 4 boxes remaining empty.

The programs for A370197, there is no canonical definition to state claims against.
-/

/-! ## A370197.P5282285350439752447

`A179792(n+1)%A374618(A108917(n))`
-/

namespace A370197.P5282285350439752447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A179792 (n + 1)) (A374618 (A108917 n).toNat)

end

end A370197.P5282285350439752447

/-!
# A370199: a(n) is the number of odd polyominoes with n cells.

The programs for A370199, there is no canonical definition to state claims against.
-/

/-! ## A370199.P2031599469970623856

`A267303(floor(sqrt(106)^(n/3)))-1`
-/

namespace A370199.P2031599469970623856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267303 ⌊Real.sqrt (106 : ℝ) ^ ((n : ℚ) / 3 : ℝ)⌋.toNat - 1

end

end A370199.P2031599469970623856

/-! ## A370199.P15656636336758609162

`A267302(floor(5*2^n/3)-n)`
-/

namespace A370199.P15656636336758609162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267302 (⌊5 * ((2 ^ n : ℚ) / 3)⌋ - (n : ℤ)).toNat

end

end A370199.P15656636336758609162

