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
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C013
import Seq.B000.C015
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C042
import Seq.B000.C046
import Seq.B000.C050
import Seq.B000.C053
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C004
import Seq.B001.C009
import Seq.B001.C010
import Seq.B002.C000
import Seq.B002.C001
import Seq.B003.C000
import Seq.B004.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C003
import Seq.B006.C000
import Seq.B007.C000
import Seq.Opaque.C000
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C010
import Seq.Opaque.C011
import Seq.Opaque.C012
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A199100: Number of nX7 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and every element equal to two or fewer horizontal or vertical neighbors.

The programs for A199100, there is no canonical definition to state claims against.
-/

/-! ## A199100.P4517905961655081994

`A199101(A374008(n+1))`
-/

namespace A199100.P4517905961655081994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199101 (A374008 (n + 1)).toNat

end

end A199100.P4517905961655081994

/-!
# A199102: G.f. satisfies: A(x) = exp( Sum_{n>=1} x^n/n * Sum_{k=0..n} C(n,k)*A(x^(n+k)) ).

The programs for A199102, there is no canonical definition to state claims against.
-/

/-! ## A199102.P9907889092752730984

`A112689(∑[A111566(n)+A008805(n)])`
-/

namespace A199102.P9907889092752730984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111566 n + A008805 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112689 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A199102.P9907889092752730984

/-! ## A199102.P430940533064303424

`A033270(A117545(n+2)+A083330(n))`
-/

namespace A199102.P430940533064303424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033270 (A117545 (n + 2) + A083330 n).toNat

end

end A199102.P430940533064303424

/-!
# A199103: G.f. satisfies: A(x) = exp( Sum_{n>=1} (1+x)^n * A(x^n) * x^n/n ).

The programs for A199103, there is no canonical definition to state claims against.
-/

/-! ## A199103.P4721890789534546883

`A054404(3*ceil(∑[3^(n-1)/2]))`
-/

namespace A199103.P4721890789534546883
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ ((n : ℤ) - 1 : ℤ) / 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054404 (3 * ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉).toNat

end

end A199103.P4721890789534546883

/-! ## A199103.P11677384315151272048

`floor(sqrt(A007093((n+1)/(2*n+1)*C(3*n, n))))`
-/

namespace A199103.P11677384315151272048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A007093 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 * n + 1 : ℚ) * (Nat.choose (3 * n) n : ℚ))).toNat)

end

end A199103.P11677384315151272048

/-! ## A199103.P10284168670023572406

`A247357(A114465(n))`
-/

namespace A199103.P10284168670023572406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247357 (A114465 n).toNat

end

end A199103.P10284168670023572406

/-!
# A199104: G.f. satisfies: A(x) = exp( Sum_{n>=1} A(x^n)/(1-x)^n * x^n/n ).

The programs for A199104, there is no canonical definition to state claims against.
-/

/-! ## A199104.P989179876799183840

`A001462(A366176(n))`
-/

namespace A199104.P989179876799183840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (A366176 n).toNat

end

end A199104.P989179876799183840

/-! ## A199104.P18404451441545002317

`A226762(A401319(n+1))`
-/

namespace A199104.P18404451441545002317
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226762 (A401319 (n + 1)).toNat

end

end A199104.P18404451441545002317

/-! ## A199104.P16555627280588774522

`A081753(A223006(n+2))`
-/

namespace A199104.P16555627280588774522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081753 (A223006 (n + 2)).toNat

end

end A199104.P16555627280588774522

/-!
# A199105: Numbers k such that lambda(k) < A011773(k) < phi(k), where lambda is the Carmichael reduced totient function and phi the Euler totient function.

The programs for A199105, there is no canonical definition to state claims against.
-/

/-! ## A199105.P6851663018832216060

`8*eq[1, A025924(3*n+1)]`
-/

namespace A199105.P6851663018832216060
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025924 (3 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A199105.P6851663018832216060

/-! ## A199105.P13954154372846575898

`∑[4*A000005(9*n!+11)]`
-/

namespace A199105.P13954154372846575898
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A000005 (9 * Nat.factorial n + 11)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199105.P13954154372846575898

/-! ## A199105.P5069341302584070681

`8*lt[1, A033879(A355850(n))]`
-/

namespace A199105.P5069341302584070681
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033879 (A355850 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A199105.P5069341302584070681

/-!
# A199106: a(n) = 4*12^n - 1.

The programs for A199106, the canonical program `A199106.P7137659470193310895` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199106 has offset 0).

The definition of A199106 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*12^n-1` (program `A199106.P7137659470193310895`, by `A199106.P7137659470193310895.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199106.P7137659470193310895

`4*12^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199106

/-- `4*12^n-1` -/
def P7137659470193310895.Spec : Prop :=
  ∀ n, P7137659470193310895.a n = A199106 n

theorem P7137659470193310895.correct : P7137659470193310895.Spec := by
  intro n
  simp only [A199106]

end A199106

/-! ## A199106.P5009105073925585396

`ogf((3+8x)/(1-13x+12x^2))`
-/

namespace A199106.P5009105073925585396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 8] [1, -13, 12] n

end

end A199106.P5009105073925585396

namespace A199106

/-- `ogf((3+8x)/(1-13x+12x^2))` -/
def P5009105073925585396.Spec : Prop :=
  ∀ n, P5009105073925585396.a n = A199106 n

/-- Found by the tactic `generating_function`. -/
theorem P5009105073925585396.correct : P5009105073925585396.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199106, Nat.add_sub_cancel, A199106.P5009105073925585396.a, A199106.P7137659470193310895.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199106

/-! ## A199106.P7280893873146786041

`12*a(n-1)+11` with `a(0)=3`
-/

namespace A199106.P7280893873146786041
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  12 * a (n - 1) + 11

end

end A199106.P7280893873146786041

namespace A199106

/-- `12*a(n-1)+11` -/
def P7280893873146786041.Spec : Prop :=
  ∀ n, (P7280893873146786041.a n : ℤ) = A199106 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7280893873146786041.correct : P7280893873146786041.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199106, Nat.add_sub_cancel, A199106.P7280893873146786041.a, A199106.P7137659470193310895.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199106, Nat.add_sub_cancel, A199106.P7280893873146786041.a, A199106.P7137659470193310895.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199106

/-! ## A199106.P3786746822796753717

`record[11+12*T(n-1,k)]` with `a(0)=3`
-/

namespace A199106.P3786746822796753717
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3] fun n f1 =>
  11 + 12 * SequenceMachineLib.triUp f1 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199106.P3786746822796753717

namespace A199106

/-- `record[11+12*T(n-1,k)]` -/
def P3786746822796753717.Spec : Prop :=
  ∀ n, (P3786746822796753717.a n : ℤ) = A199106 n

end A199106

/-! ## A199106.P1897940314842965898

`record[12*T(n-1,k-1)+11]` with `a(0)=3, a(1)=1`
-/

namespace A199106.P1897940314842965898
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 1] fun n f1 =>
  12 * SequenceMachineLib.triUpLeft f1 n + 11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199106.P1897940314842965898

namespace A199106

/-- `record[12*T(n-1,k-1)+11]` -/
def P1897940314842965898.Spec : Prop :=
  ∀ n, (P1897940314842965898.a n : ℤ) = A199106 n

end A199106

/-! ## A199106.P1419901705760164319

`or(11, 12*a(n-1))` with `a(0)=3`
-/

namespace A199106.P1419901705760164319
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.lor 11 (12 * a (n - 1))

end

end A199106.P1419901705760164319

namespace A199106

/-- `or(11, 12*a(n-1))` -/
def P1419901705760164319.Spec : Prop :=
  ∀ n, (P1419901705760164319.a n : ℤ) = A199106 n

end A199106

/-! ## A199106.P17073398107964350077

`xor(11, 12*a(n-1))` with `a(0)=3`
-/

namespace A199106.P17073398107964350077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3] fun n a =>
  Nat.xor 11 (12 * a (n - 1))

end

end A199106.P17073398107964350077

namespace A199106

/-- `xor(11, 12*a(n-1))` -/
def P17073398107964350077.Spec : Prop :=
  ∀ n, (P17073398107964350077.a n : ℤ) = A199106 n

end A199106

/-! ## A199106.P3105640722400023262

`∑[12*a(n-1)]` with `a(0)=3, a(1)=44`
-/

namespace A199106.P3105640722400023262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 44] fun n f1 =>
  12 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199106.P3105640722400023262

namespace A199106

/-- `∑[12*a(n-1)]` -/
def P3105640722400023262.Spec : Prop :=
  ∀ n, (P3105640722400023262.a n : ℤ) = A199106 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3105640722400023262.correct : P3105640722400023262.Spec := by
  sequence_tactic Tactics.keepers_merged [A199106] [A199106.P3105640722400023262.f1, A199106.P3105640722400023262.a, A199106.P7137659470193310895.a] []

end A199106

/-! ## A199106.P4186596948465048920

`or(1, 2*A199031(n))`
-/

namespace A199106.P4186596948465048920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 * A199031 n)

end

end A199106.P4186596948465048920

namespace A199106

/-- `or(1, 2*A199031(n))` -/
def P4186596948465048920.Spec : Prop :=
  ∀ n, P4186596948465048920.a n = A199106 n

end A199106

/-! ## A199106.P9475383161337265990

`record[Δ[A282023(n*and(1, n))]]`
-/

namespace A199106.P9475383161337265990
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282023 (n * Nat.land 1 n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199106.P9475383161337265990

namespace A199106

/-- `record[Δ[A282023(n*and(1, n))]]` -/
def P9475383161337265990.Spec : Prop :=
  ∀ n, P9475383161337265990.a n = A199106 n

end A199106

/-!
# A199107: a(n) = 5*12^n - 1.

The programs for A199107, the canonical program `A199107.P1233943977852573305` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199107 has offset 0).

The definition of A199107 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*12^n-1` (program `A199107.P1233943977852573305`, by `A199107.P1233943977852573305.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199107.P1233943977852573305

`5*12^n-1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199107

/-- `5*12^n-1` -/
def P1233943977852573305.Spec : Prop :=
  ∀ n, P1233943977852573305.a n = A199107 n

theorem P1233943977852573305.correct : P1233943977852573305.Spec := by
  intro n
  simp only [A199107]

end A199107

/-! ## A199107.P14553373312034715478

`ogf((4+7x)/(1-13x+12x^2))`
-/

namespace A199107.P14553373312034715478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 7] [1, -13, 12] n

end

end A199107.P14553373312034715478

namespace A199107

/-- `ogf((4+7x)/(1-13x+12x^2))` -/
def P14553373312034715478.Spec : Prop :=
  ∀ n, P14553373312034715478.a n = A199107 n

/-- Found by the tactic `generating_function`. -/
theorem P14553373312034715478.correct : P14553373312034715478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199107, Nat.add_sub_cancel, A199107.P14553373312034715478.a, A199107.P1233943977852573305.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199107

/-! ## A199107.P4155389548187497946

`12*a(n-1)+11` with `a(0)=4`
-/

namespace A199107.P4155389548187497946
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  12 * a (n - 1) + 11

end

end A199107.P4155389548187497946

namespace A199107

/-- `12*a(n-1)+11` -/
def P4155389548187497946.Spec : Prop :=
  ∀ n, (P4155389548187497946.a n : ℤ) = A199107 n

/-- Found by the tactic `recursion_induction`. -/
theorem P4155389548187497946.correct : P4155389548187497946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199107, Nat.add_sub_cancel, A199107.P4155389548187497946.a, A199107.P1233943977852573305.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199107, Nat.add_sub_cancel, A199107.P4155389548187497946.a, A199107.P1233943977852573305.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199107

/-! ## A199107.P3063324601475825747

`record[12*T(n-1,k-1)+11]` with `a(0)=4, a(1)=1`
-/

namespace A199107.P3063324601475825747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [4, 1] fun n f1 =>
  12 * SequenceMachineLib.triUpLeft f1 n + 11

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199107.P3063324601475825747

namespace A199107

/-- `record[12*T(n-1,k-1)+11]` -/
def P3063324601475825747.Spec : Prop :=
  ∀ n, (P3063324601475825747.a n : ℤ) = A199107 n

end A199107

/-! ## A199107.P3084175877369226400

`or(11, 12*a(n-1))` with `a(0)=4`
-/

namespace A199107.P3084175877369226400
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Nat.lor 11 (12 * a (n - 1))

end

end A199107.P3084175877369226400

namespace A199107

/-- `or(11, 12*a(n-1))` -/
def P3084175877369226400.Spec : Prop :=
  ∀ n, (P3084175877369226400.a n : ℤ) = A199107 n

end A199107

/-! ## A199107.P10552807903753204158

`xor(11, 12*a(n-1))` with `a(0)=4`
-/

namespace A199107.P10552807903753204158
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [4] fun n a =>
  Nat.xor 11 (12 * a (n - 1))

end

end A199107.P10552807903753204158

namespace A199107

/-- `xor(11, 12*a(n-1))` -/
def P10552807903753204158.Spec : Prop :=
  ∀ n, (P10552807903753204158.a n : ℤ) = A199107 n

end A199107

/-! ## A199107.P7435938224279852975

`Δ[A173535(n)-n]`
-/

namespace A199107.P7435938224279852975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173535 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199107.P7435938224279852975

namespace A199107

/-- `Δ[A173535(n)-n]` -/
def P7435938224279852975.Spec : Prop :=
  ∀ n, P7435938224279852975.a n = A199107 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7435938224279852975.correct : P7435938224279852975.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199107] [A199107.P7435938224279852975.f1, A199107.P7435938224279852975.a, A199107.P1233943977852573305.a] [A173535, A173535.P7135530818864063878.a]

end A199107

/-! ## A199107.P6360877165345401128

`Δ[∑[A011782(n)*A052934(n)]-n]`
-/

namespace A199107.P6360877165345401128
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n * A052934 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199107.P6360877165345401128

namespace A199107

/-- `Δ[∑[A011782(n)*A052934(n)]-n]` -/
def P6360877165345401128.Spec : Prop :=
  ∀ n, P6360877165345401128.a n = A199107 n

end A199107

/-!
# A199108: a(n) = 4*3^n + 1.

The programs for A199108, the canonical program `A199108.P18019774811813591843` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199108 has offset 0).

The definition of A199108 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `4*3^n+1` (program `A199108.P18019774811813591843`, by `A199108.P18019774811813591843.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199108.P18019774811813591843

`4*3^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199108

/-- `4*3^n+1` -/
def P18019774811813591843.Spec : Prop :=
  ∀ n, (P18019774811813591843.a n : ℤ) = A199108 n

theorem P18019774811813591843.correct : P18019774811813591843.Spec := by
  intro n
  simp only [A199108]

end A199108

/-! ## A199108.P4801861257465488082

`ogf((5-7x)/(1-4x+3x^2))`
-/

namespace A199108.P4801861257465488082
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [5, -7] [1, -4, 3] n

end

end A199108.P4801861257465488082

namespace A199108

/-- `ogf((5-7x)/(1-4x+3x^2))` -/
def P4801861257465488082.Spec : Prop :=
  ∀ n, P4801861257465488082.a n = A199108 n

/-- Found by the tactic `generating_function`. -/
theorem P4801861257465488082.correct : P4801861257465488082.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199108, Nat.add_sub_cancel, A199108.P4801861257465488082.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199108

/-! ## A199108.P9119554997328697975

`3*a(n-1)-2` with `a(0)=5`
-/

namespace A199108.P9119554997328697975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  3 * a (n - 1) - 2

end

end A199108.P9119554997328697975

namespace A199108

/-- `3*a(n-1)-2` -/
def P9119554997328697975.Spec : Prop :=
  ∀ n, P9119554997328697975.a n = A199108 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9119554997328697975.correct : P9119554997328697975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199108, Nat.add_sub_cancel, A199108.P9119554997328697975.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199108, Nat.add_sub_cancel, A199108.P9119554997328697975.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199108

/-! ## A199108.P9142312747509962271

`or(1, 4*3^n)`
-/

namespace A199108.P9142312747509962271
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 * 3 ^ n)

end

end A199108.P9142312747509962271

namespace A199108

/-- `or(1, 4*3^n)` -/
def P9142312747509962271.Spec : Prop :=
  ∀ n, (P9142312747509962271.a n : ℤ) = A199108 n

end A199108

/-! ## A199108.P11712408561644054111

`xor(1, 4*3^n)`
-/

namespace A199108.P11712408561644054111
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (4 * 3 ^ n)

end

end A199108.P11712408561644054111

namespace A199108

/-- `xor(1, 4*3^n)` -/
def P11712408561644054111.Spec : Prop :=
  ∀ n, (P11712408561644054111.a n : ℤ) = A199108 n

end A199108

/-! ## A199108.P3377074139159561758

`lcm(3, a(n-1))-2` with `a(0)=5`
-/

namespace A199108.P3377074139159561758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - 2

end

end A199108.P3377074139159561758

namespace A199108

/-- `lcm(3, a(n-1))-2` -/
def P3377074139159561758.Spec : Prop :=
  ∀ n, P3377074139159561758.a n = A199108 n

end A199108

/-! ## A199108.P1264037989478136948

`∑[a(n-1)+a(n-1)+a(n-1)]` with `a(0)=5, a(1)=8`
-/

namespace A199108.P1264037989478136948
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [5, 8] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A199108.P1264037989478136948

namespace A199108

/-- `∑[a(n-1)+a(n-1)+a(n-1)]` -/
def P1264037989478136948.Spec : Prop :=
  ∀ n, (P1264037989478136948.a n : ℤ) = A199108 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P1264037989478136948.correct : P1264037989478136948.Spec := by
  sequence_tactic Tactics.offset_window_closers [A199108] [A199108.P1264037989478136948.f1, A199108.P1264037989478136948.a, A199108.P18019774811813591843.a] []

end A199108

/-! ## A199108.P14111221750757337063

`floor(a(n-1)+a(n-1)+a(n-1)-2)` with `a(0)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A199108.P14111221750757337063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - 2))

end

end A199108.P14111221750757337063

namespace A199108

/-- `floor(a(n-1)+a(n-1)+a(n-1)-2)` -/
def P14111221750757337063.Spec : Prop :=
  ∀ n, P14111221750757337063.a n = A199108 n

/-- Found by the tactic `recursion_induction`. -/
theorem P14111221750757337063.correct : P14111221750757337063.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199108, Nat.add_sub_cancel, A199108.P14111221750757337063.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199108, Nat.add_sub_cancel, A199108.P14111221750757337063.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199108

/-! ## A199108.P17588116706399491937

`floor(a(n-1)-(2-a(n-1)-a(n-1)))` with `a(0)=5`

`floor` is left out, it is the identity on integers.
-/

namespace A199108.P17588116706399491937
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [5] fun n a =>
  a (n - 1) - (2 - a (n - 1) - a (n - 1))

end

end A199108.P17588116706399491937

namespace A199108

/-- `floor(a(n-1)-(2-a(n-1)-a(n-1)))` -/
def P17588116706399491937.Spec : Prop :=
  ∀ n, P17588116706399491937.a n = A199108 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17588116706399491937.correct : P17588116706399491937.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199108, Nat.add_sub_cancel, A199108.P17588116706399491937.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199108, Nat.add_sub_cancel, A199108.P17588116706399491937.a, A199108.P18019774811813591843.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199108

/-! ## A199108.P4493950632744985092

`record[A162766(n+1)+1]`
-/

namespace A199108.P4493950632744985092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162766 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199108.P4493950632744985092

namespace A199108

/-- `record[A162766(n+1)+1]` -/
def P4493950632744985092.Spec : Prop :=
  ∀ n, P4493950632744985092.a n = A199108 n

end A199108

/-! ## A199108.P12568741410573596485

`record[A166552(n+2)+1]`
-/

namespace A199108.P12568741410573596485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166552 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199108.P12568741410573596485

namespace A199108

/-- `record[A166552(n+2)+1]` -/
def P12568741410573596485.Spec : Prop :=
  ∀ n, P12568741410573596485.a n = A199108 n

end A199108

/-! ## A199108.P12271803469456452846

`(A199111(n)+1)/2`
-/

namespace A199108.P12271803469456452846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199111 n + 1 : ℚ) / 2

end

end A199108.P12271803469456452846

namespace A199108

/-- `(A199111(n)+1)/2` -/
def P12271803469456452846.Spec : Prop :=
  ∀ n, P12271803469456452846.a n = (A199108 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12271803469456452846.correct : P12271803469456452846.Spec := by
  intro n
  simp only [A199108, Nat.add_sub_cancel, A199108.P12271803469456452846.a, A199108.P18019774811813591843.a, A199111, A199111.P16186390846937489639.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199108

/-! ## A199108.P2647617348858212814

`(A198644(n)+3)/2`
-/

namespace A199108.P2647617348858212814
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A198644 n + 3 : ℚ) / 2

end

end A199108.P2647617348858212814

namespace A199108

/-- `(A198644(n)+3)/2` -/
def P2647617348858212814.Spec : Prop :=
  ∀ n, P2647617348858212814.a n = (A199108 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P2647617348858212814.correct : P2647617348858212814.Spec := by
  intro n
  simp only [A199108, Nat.add_sub_cancel, A199108.P2647617348858212814.a, A199108.P18019774811813591843.a, A198644, A198644.P1212691084711322894.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199108

/-! ## A199108.P5524680292311637507

`(A205248(n+1)-1)/3`
-/

namespace A199108.P5524680292311637507
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A205248 (n + 1) - 1 : ℚ) / 3

end

end A199108.P5524680292311637507

namespace A199108

/-- `(A205248(n+1)-1)/3` -/
def P5524680292311637507.Spec : Prop :=
  ∀ n, P5524680292311637507.a n = (A199108 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5524680292311637507.correct : P5524680292311637507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199108] [A199108.P5524680292311637507.a, A199108.P18019774811813591843.a] [A205248, A205248.P11845377750671828887.a]

end A199108

/-! ## A199108.P2787339273306517413

`A199114(n)%A005032(n)`
-/

namespace A199108.P2787339273306517413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A199114 n) (A005032 n)

end

end A199108.P2787339273306517413

namespace A199108

/-- `A199114(n)%A005032(n)` -/
def P2787339273306517413.Spec : Prop :=
  ∀ n, P2787339273306517413.a n = A199108 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2787339273306517413.correct : P2787339273306517413.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199108] [A199108.P2787339273306517413.a, A199108.P18019774811813591843.a] [A005032, A005032.P3193663565037443634.a, A199114, A199114.P12823177751072762605.a]

end A199108

/-! ## A199108.P12663950659041326066

`A258598(n)%A238055(n)`
-/

namespace A199108.P12663950659041326066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A258598 n) (A238055 n)

end

end A199108.P12663950659041326066

namespace A199108

/-- `A258598(n)%A238055(n)` -/
def P12663950659041326066.Spec : Prop :=
  ∀ n, P12663950659041326066.a n = A199108 n

end A199108

/-! ## A199108.P5387991540688803555

`A094617(A034856(n+2))`
-/

namespace A199108.P5387991540688803555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094617 (A034856 (n + 2)).toNat

end

end A199108.P5387991540688803555

namespace A199108

/-- `A094617(A034856(n+2))` -/
def P5387991540688803555.Spec : Prop :=
  ∀ n, P5387991540688803555.a n = A199108 n

end A199108

/-! ## A199108.P455433750530607316

`(A025551(n+1)-A025551(n))/A000244(n)`
-/

namespace A199108.P455433750530607316
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A025551 (n + 1) - A025551 n : ℚ) / (A000244 n : ℚ)

end

end A199108.P455433750530607316

namespace A199108

/-- `(A025551(n+1)-A025551(n))/A000244(n)` -/
def P455433750530607316.Spec : Prop :=
  ∀ n, P455433750530607316.a n = (A199108 n : ℚ)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P455433750530607316.correct : P455433750530607316.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A199108] [A199108.P455433750530607316.a, A199108.P18019774811813591843.a] [A000244, A000244.P17162167222172810417.a, A025551, A025551.P139496393551194041.a]

end A199108

/-! ## A199108.P13410793499536694000

`(A212703(n+1)+A212697(n+1))/A212697(n+1)`
-/

namespace A199108.P13410793499536694000
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212703 (n + 1) + A212697 (n + 1) : ℚ) / (A212697 (n + 1) : ℚ)

end

end A199108.P13410793499536694000

namespace A199108

/-- `(A212703(n+1)+A212697(n+1))/A212697(n+1)` -/
def P13410793499536694000.Spec : Prop :=
  ∀ n, P13410793499536694000.a n = (A199108 n : ℚ)

end A199108

/-!
# A199109: a(n) = (7*3^n + 1)/2.

The programs for A199109, the canonical program `A199109.P6137584353103682020` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199109 has offset 0).

The definition of A199109 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(7*3^n+1)/2` (program `A199109.P1380724493336933800`, by `A199109.P1380724493336933800.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199109.P7131107077943282478

`ogf((4-5x)/(1-4x+3x^2))`
-/

namespace A199109.P7131107077943282478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -5] [1, -4, 3] n

end

end A199109.P7131107077943282478

namespace A199109

/-- `ogf((4-5x)/(1-4x+3x^2))` -/
def P7131107077943282478.Spec : Prop :=
  ∀ n, P7131107077943282478.a n = A199109 n

/-- Found by the tactic `generating_function`. -/
theorem P7131107077943282478.correct : P7131107077943282478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199109, Nat.add_sub_cancel, A199109.P7131107077943282478.a, A199109.P6137584353103682020.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199109

/-! ## A199109.P6137584353103682020

`3*a(n-1)-1` with `a(0)=4`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199109

/-- `3*a(n-1)-1` -/
def P6137584353103682020.Spec : Prop :=
  ∀ n, P6137584353103682020.a n = A199109 n

theorem P6137584353103682020.correct : P6137584353103682020.Spec := by
  intro n
  simp only [A199109]

end A199109

/-! ## A199109.P10742991251689156809

`A237930(n)+1`
-/

namespace A199109.P10742991251689156809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237930 n + 1

end

end A199109.P10742991251689156809

namespace A199109

/-- `A237930(n)+1` -/
def P10742991251689156809.Spec : Prop :=
  ∀ n, P10742991251689156809.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10742991251689156809.correct : P10742991251689156809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P10742991251689156809.a, A199109.P6137584353103682020.a] [A237930, A237930.P5739970659027604130.a]

end A199109

/-! ## A199109.P11924690050632449983

`A000244(n+1)+A003462(n)+1`
-/

namespace A199109.P11924690050632449983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (n + 1) + A003462 n + 1

end

end A199109.P11924690050632449983

namespace A199109

/-- `A000244(n+1)+A003462(n)+1` -/
def P11924690050632449983.Spec : Prop :=
  ∀ n, P11924690050632449983.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11924690050632449983.correct : P11924690050632449983.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P11924690050632449983.a, A199109.P6137584353103682020.a] [A000244, A000244.P17162167222172810417.a, A003462, A003462.P13985754852886705544.a]

end A199109

/-! ## A199109.P1380724493336933800

`(7*3^n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199109.P1380724493336933800
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (7 * 3 ^ n + 1 : ℚ) / 2

end

end A199109.P1380724493336933800

namespace A199109

/-- `(7*3^n+1)/2` -/
def P1380724493336933800.Spec : Prop :=
  ∀ n, P1380724493336933800.a n = (A199109 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P1380724493336933800.correct : P1380724493336933800.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199109, Nat.add_sub_cancel, A199109.P1380724493336933800.a, A199109.P6137584353103682020.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199109, Nat.add_sub_cancel, A199109.P1380724493336933800.a, A199109.P6137584353103682020.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199109

/-! ## A199109.P13832903284136543998

`lcm(3, a(n-1))-1` with `a(0)=4`
-/

namespace A199109.P13832903284136543998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - 1

end

end A199109.P13832903284136543998

namespace A199109

/-- `lcm(3, a(n-1))-1` -/
def P13832903284136543998.Spec : Prop :=
  ∀ n, P13832903284136543998.a n = A199109 n

end A199109

/-! ## A199109.P14628090525684710955

`a(n-1)/cot(atan(3))-1` with `a(0)=4`
-/

namespace A199109.P14628090525684710955
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) / Real.cot (Real.arctan (3 : ℝ)) - 1

end

end A199109.P14628090525684710955

namespace A199109

/-- `a(n-1)/cot(atan(3))-1` -/
def P14628090525684710955.Spec : Prop :=
  ∀ n, P14628090525684710955.a n = (A199109 n : ℝ)

end A199109

/-! ## A199109.P14562554525111641946

`a(n-1)+a(n-1)+a(n-1)-1` with `a(0)=4`
-/

namespace A199109.P14562554525111641946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - 1))

end

end A199109.P14562554525111641946

namespace A199109

/-- `a(n-1)+a(n-1)+a(n-1)-1` -/
def P14562554525111641946.Spec : Prop :=
  ∀ n, P14562554525111641946.a n = A199109 n

/-- Found by the tactic `unfold_ring`. -/
theorem P14562554525111641946.correct : P14562554525111641946.Spec := by
  intro n
  simp only [A199109, Nat.add_sub_cancel, A199109.P14562554525111641946.a, A199109.P6137584353103682020.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A199109

/-! ## A199109.P3202639646672520652

`a(n-1)-(1-a(n-1)-a(n-1))` with `a(0)=4`
-/

namespace A199109.P3202639646672520652
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) - (1 - a (n - 1) - a (n - 1))

end

end A199109.P3202639646672520652

namespace A199109

/-- `a(n-1)-(1-a(n-1)-a(n-1))` -/
def P3202639646672520652.Spec : Prop :=
  ∀ n, P3202639646672520652.a n = A199109 n

/-- Found by the tactic `unfold_ring`. -/
theorem P3202639646672520652.correct : P3202639646672520652.Spec := by
  intro n
  simp only [A199109, Nat.add_sub_cancel, A199109.P3202639646672520652.a, A199109.P6137584353103682020.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A199109

/-! ## A199109.P11357255909533506128

`Δ[A103177(n)]`
-/

namespace A199109.P11357255909533506128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103177 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199109.P11357255909533506128

namespace A199109

/-- `Δ[A103177(n)]` -/
def P11357255909533506128.Spec : Prop :=
  ∀ n, P11357255909533506128.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11357255909533506128.correct : P11357255909533506128.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P11357255909533506128.f1, A199109.P11357255909533506128.a, A199109.P6137584353103682020.a] [A103177, A103177.P11141601484557505012.a]

end A199109

/-! ## A199109.P8172291716157528507

`A116952(n)+3`
-/

namespace A199109.P8172291716157528507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116952 n + 3

end

end A199109.P8172291716157528507

namespace A199109

/-- `A116952(n)+3` -/
def P8172291716157528507.Spec : Prop :=
  ∀ n, P8172291716157528507.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8172291716157528507.correct : P8172291716157528507.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P8172291716157528507.a, A199109.P6137584353103682020.a] [A116952, A116952.P6732855399248185630.a]

end A199109

/-! ## A199109.P14815362578210680830

`Δ[A108765(n)]+1`
-/

namespace A199109.P14815362578210680830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108765 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + 1

end

end A199109.P14815362578210680830

namespace A199109

/-- `Δ[A108765(n)]+1` -/
def P14815362578210680830.Spec : Prop :=
  ∀ n, P14815362578210680830.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14815362578210680830.correct : P14815362578210680830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P14815362578210680830.f1, A199109.P14815362578210680830.a, A199109.P6137584353103682020.a] [A108765, A108765.P12933998016334532285.a]

end A199109

/-! ## A199109.P13925080040195079880

`∑[A082541(n)]+3`
-/

namespace A199109.P13925080040195079880
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082541 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 3

end

end A199109.P13925080040195079880

namespace A199109

/-- `∑[A082541(n)]+3` -/
def P13925080040195079880.Spec : Prop :=
  ∀ n, P13925080040195079880.a n = A199109 n

end A199109

/-! ## A199109.P1816861345914103876

`∑[A141495(n+1)]+1`
-/

namespace A199109.P1816861345914103876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141495 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A199109.P1816861345914103876

namespace A199109

/-- `∑[A141495(n+1)]+1` -/
def P1816861345914103876.Spec : Prop :=
  ∀ n, P1816861345914103876.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1816861345914103876.correct : P1816861345914103876.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P1816861345914103876.f1, A199109.P1816861345914103876.a, A199109.P6137584353103682020.a] [A141495, A141495.P3765445858878700180.a]

end A199109

/-! ## A199109.P12937466036176501357

`∑[A027107(n)+1]+2`
-/

namespace A199109.P12937466036176501357
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027107 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 2

end

end A199109.P12937466036176501357

namespace A199109

/-- `∑[A027107(n)+1]+2` -/
def P12937466036176501357.Spec : Prop :=
  ∀ n, P12937466036176501357.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12937466036176501357.correct : P12937466036176501357.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P12937466036176501357.f1, A199109.P12937466036176501357.a, A199109.P6137584353103682020.a] [A027107, A027107.P16778851292589090352.a]

end A199109

/-! ## A199109.P8241734458131467950

`A007051(n)+3^(n+1)`
-/

namespace A199109.P8241734458131467950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n + (3 ^ (n + 1) : ℤ)

end

end A199109.P8241734458131467950

namespace A199109

/-- `A007051(n)+3^(n+1)` -/
def P8241734458131467950.Spec : Prop :=
  ∀ n, P8241734458131467950.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8241734458131467950.correct : P8241734458131467950.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P8241734458131467950.a, A199109.P6137584353103682020.a] [A007051, A007051.P7538091996316338365.a]

end A199109

/-! ## A199109.P14182675677604485773

`A057198(n+1)+3^n`
-/

namespace A199109.P14182675677604485773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057198 (n + 1) + (3 ^ n : ℤ)

end

end A199109.P14182675677604485773

namespace A199109

/-- `A057198(n+1)+3^n` -/
def P14182675677604485773.Spec : Prop :=
  ∀ n, P14182675677604485773.a n = A199109 n

end A199109

/-! ## A199109.P631763485847006121

`A134931(n)+3^n+2`
-/

namespace A199109.P631763485847006121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134931 n + (3 ^ n + 2 : ℤ)

end

end A199109.P631763485847006121

namespace A199109

/-- `A134931(n)+3^n+2` -/
def P631763485847006121.Spec : Prop :=
  ∀ n, P631763485847006121.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P631763485847006121.correct : P631763485847006121.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P631763485847006121.a, A199109.P6137584353103682020.a] [A134931, A134931.P9279205162419742414.a]

end A199109

/-! ## A199109.P2078742698859132685

`A124302(n+1)+3^(n+1)`
-/

namespace A199109.P2078742698859132685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124302 (n + 1) + (3 ^ (n + 1) : ℤ)

end

end A199109.P2078742698859132685

namespace A199109

/-- `A124302(n+1)+3^(n+1)` -/
def P2078742698859132685.Spec : Prop :=
  ∀ n, P2078742698859132685.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2078742698859132685.correct : P2078742698859132685.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P2078742698859132685.a, A199109.P6137584353103682020.a] [A124302, A124302.P7197067930557024172.a]

end A199109

/-! ## A199109.P1284362300518180863

`A067771(n)+A048473(n)`
-/

namespace A199109.P1284362300518180863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067771 n + A048473 n

end

end A199109.P1284362300518180863

namespace A199109

/-- `A067771(n)+A048473(n)` -/
def P1284362300518180863.Spec : Prop :=
  ∀ n, P1284362300518180863.a n = A199109 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1284362300518180863.correct : P1284362300518180863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199109] [A199109.P1284362300518180863.a, A199109.P6137584353103682020.a] [A048473, A048473.P18137977496735268190.a, A067771, A067771.P15536293959813524838.a]

end A199109

/-!
# A199110: a(n) = 7*3^n + 1.

The programs for A199110, the canonical program `A199110.P7196430325754821755` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199110 has offset 0).

The definition of A199110 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7*3^n+1` (program `A199110.P7196430325754821755`, by `A199110.P7196430325754821755.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199110.P7196430325754821755

`7*3^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199110

/-- `7*3^n+1` -/
def P7196430325754821755.Spec : Prop :=
  ∀ n, (P7196430325754821755.a n : ℤ) = A199110 n

theorem P7196430325754821755.correct : P7196430325754821755.Spec := by
  intro n
  simp only [A199110]

end A199110

/-! ## A199110.P67987164411690651

`ogf((8-10x)/(1-4x+3x^2))`
-/

namespace A199110.P67987164411690651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [8, -10] [1, -4, 3] n

end

end A199110.P67987164411690651

namespace A199110

/-- `ogf((8-10x)/(1-4x+3x^2))` -/
def P67987164411690651.Spec : Prop :=
  ∀ n, P67987164411690651.a n = A199110 n

/-- Found by the tactic `generating_function`. -/
theorem P67987164411690651.correct : P67987164411690651.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199110, Nat.add_sub_cancel, A199110.P67987164411690651.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199110

/-! ## A199110.P10431757313922812312

`3*a(n-1)-2` with `a(0)=8`
-/

namespace A199110.P10431757313922812312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  3 * a (n - 1) - 2

end

end A199110.P10431757313922812312

namespace A199110

/-- `3*a(n-1)-2` -/
def P10431757313922812312.Spec : Prop :=
  ∀ n, P10431757313922812312.a n = A199110 n

/-- Found by the tactic `recursion_induction`. -/
theorem P10431757313922812312.correct : P10431757313922812312.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199110, Nat.add_sub_cancel, A199110.P10431757313922812312.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199110, Nat.add_sub_cancel, A199110.P10431757313922812312.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199110

/-! ## A199110.P15598014568578060831

`2*A199109(n)`
-/

namespace A199110.P15598014568578060831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199109 n

end

end A199110.P15598014568578060831

namespace A199110

/-- `2*A199109(n)` -/
def P15598014568578060831.Spec : Prop :=
  ∀ n, P15598014568578060831.a n = A199110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15598014568578060831.correct : P15598014568578060831.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199110] [A199110.P15598014568578060831.a, A199110.P7196430325754821755.a] [A199109, A199109.P6137584353103682020.a]

end A199110

/-! ## A199110.P10695759176688448667

`record[3*T(n-1,k)-2]` with `a(0)=8`
-/

namespace A199110.P10695759176688448667
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [8] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199110.P10695759176688448667

namespace A199110

/-- `record[3*T(n-1,k)-2]` -/
def P10695759176688448667.Spec : Prop :=
  ∀ n, P10695759176688448667.a n = A199110 n

end A199110

/-! ## A199110.P6631761536667286485

`lcm(3, a(n-1))-2` with `a(0)=8`
-/

namespace A199110.P6631761536667286485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - 2

end

end A199110.P6631761536667286485

namespace A199110

/-- `lcm(3, a(n-1))-2` -/
def P6631761536667286485.Spec : Prop :=
  ∀ n, P6631761536667286485.a n = A199110 n

end A199110

/-! ## A199110.P2335210591007733179

`abs(xor(7*3^n, -1))`
-/

namespace A199110.P2335210591007733179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |Int.xor (7 * 3 ^ n : ℤ) (-1)|

end

end A199110.P2335210591007733179

namespace A199110

/-- `abs(xor(7*3^n, -1))` -/
def P2335210591007733179.Spec : Prop :=
  ∀ n, P2335210591007733179.a n = A199110 n

end A199110

/-! ## A199110.P12412275724213112429

`floor(a(n-1)+a(n-1)+a(n-1)-2)` with `a(0)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A199110.P12412275724213112429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  a (n - 1) + (a (n - 1) + (a (n - 1) - 2))

end

end A199110.P12412275724213112429

namespace A199110

/-- `floor(a(n-1)+a(n-1)+a(n-1)-2)` -/
def P12412275724213112429.Spec : Prop :=
  ∀ n, P12412275724213112429.a n = A199110 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12412275724213112429.correct : P12412275724213112429.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199110, Nat.add_sub_cancel, A199110.P12412275724213112429.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199110, Nat.add_sub_cancel, A199110.P12412275724213112429.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199110

/-! ## A199110.P3719569854370274723

`floor(a(n-1)-(2-a(n-1)-a(n-1)))` with `a(0)=8`

`floor` is left out, it is the identity on integers.
-/

namespace A199110.P3719569854370274723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [8] fun n a =>
  a (n - 1) - (2 - a (n - 1) - a (n - 1))

end

end A199110.P3719569854370274723

namespace A199110

/-- `floor(a(n-1)-(2-a(n-1)-a(n-1)))` -/
def P3719569854370274723.Spec : Prop :=
  ∀ n, P3719569854370274723.a n = A199110 n

/-- Found by the tactic `recursion_induction`. -/
theorem P3719569854370274723.correct : P3719569854370274723.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199110, Nat.add_sub_cancel, A199110.P3719569854370274723.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199110, Nat.add_sub_cancel, A199110.P3719569854370274723.a, A199110.P7196430325754821755.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199110

/-! ## A199110.P9002470648169356828

`Δ[2*A103177(n)]`
-/

namespace A199110.P9002470648169356828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A103177 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199110.P9002470648169356828

namespace A199110

/-- `Δ[2*A103177(n)]` -/
def P9002470648169356828.Spec : Prop :=
  ∀ n, P9002470648169356828.a n = A199110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9002470648169356828.correct : P9002470648169356828.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199110] [A199110.P9002470648169356828.f1, A199110.P9002470648169356828.a, A199110.P7196430325754821755.a] [A103177, A103177.P11141601484557505012.a]

end A199110

/-! ## A199110.P4160511776284473809

`2*(A237930(n)+1)`
-/

namespace A199110.P4160511776284473809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A237930 n + 1)

end

end A199110.P4160511776284473809

namespace A199110

/-- `2*(A237930(n)+1)` -/
def P4160511776284473809.Spec : Prop :=
  ∀ n, P4160511776284473809.a n = A199110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4160511776284473809.correct : P4160511776284473809.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199110] [A199110.P4160511776284473809.a, A199110.P7196430325754821755.a] [A237930, A237930.P5739970659027604130.a]

end A199110

/-! ## A199110.P18154902949129119009

`2*(A116952(n)+3)`
-/

namespace A199110.P18154902949129119009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A116952 n + 3)

end

end A199110.P18154902949129119009

namespace A199110

/-- `2*(A116952(n)+3)` -/
def P18154902949129119009.Spec : Prop :=
  ∀ n, P18154902949129119009.a n = A199110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18154902949129119009.correct : P18154902949129119009.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199110] [A199110.P18154902949129119009.a, A199110.P7196430325754821755.a] [A116952, A116952.P6732855399248185630.a]

end A199110

/-! ## A199110.P10271447083743969856

`2*(Δ[A108765(n)]+1)`
-/

namespace A199110.P10271447083743969856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108765 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f1 (n + 1) - f1 n + 1)

end

end A199110.P10271447083743969856

namespace A199110

/-- `2*(Δ[A108765(n)]+1)` -/
def P10271447083743969856.Spec : Prop :=
  ∀ n, P10271447083743969856.a n = A199110 n

end A199110

/-! ## A199110.P16061304259931193032

`record[A166481(n+2)+1]`
-/

namespace A199110.P16061304259931193032
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166481 (n + 2) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199110.P16061304259931193032

namespace A199110

/-- `record[A166481(n+2)+1]` -/
def P16061304259931193032.Spec : Prop :=
  ∀ n, P16061304259931193032.a n = A199110 n

end A199110

/-! ## A199110.P8217333953472772680

`A258598(n)%A198645(n)`
-/

namespace A199110.P8217333953472772680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A258598 n) (A198645 n)

end

end A199110.P8217333953472772680

namespace A199110

/-- `A258598(n)%A198645(n)` -/
def P8217333953472772680.Spec : Prop :=
  ∀ n, P8217333953472772680.a n = A199110 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8217333953472772680.correct : P8217333953472772680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199110] [A199110.P8217333953472772680.a, A199110.P7196430325754821755.a] [A198645, A198645.P3842985802180507859.a, A258598, A258598.P3388897089090813611.a]

end A199110

/-! ## A199110.P12611280718581141735

`(A011782(n+1)+A003949(n+1))/A011782(n+1)`
-/

namespace A199110.P12611280718581141735
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A011782 (n + 1) + A003949 (n + 1) : ℚ) / (A011782 (n + 1) : ℚ)

end

end A199110.P12611280718581141735

namespace A199110

/-- `(A011782(n+1)+A003949(n+1))/A011782(n+1)` -/
def P12611280718581141735.Spec : Prop :=
  ∀ n, P12611280718581141735.a n = (A199110 n : ℚ)

end A199110

/-!
# A199111: a(n) = 8*3^n + 1.

The programs for A199111, the canonical program `A199111.P16186390846937489639` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199111 has offset 0).

The definition of A199111 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `8*3^n+1` (program `A199111.P16186390846937489639`, by `A199111.P16186390846937489639.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199111.P16186390846937489639

`8*3^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199111

/-- `8*3^n+1` -/
def P16186390846937489639.Spec : Prop :=
  ∀ n, (P16186390846937489639.a n : ℤ) = A199111 n

theorem P16186390846937489639.correct : P16186390846937489639.Spec := by
  intro n
  simp only [A199111]

end A199111

/-! ## A199111.P12703109450595347180

`ogf((9-11x)/(1-4x+3x^2))`
-/

namespace A199111.P12703109450595347180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [9, -11] [1, -4, 3] n

end

end A199111.P12703109450595347180

namespace A199111

/-- `ogf((9-11x)/(1-4x+3x^2))` -/
def P12703109450595347180.Spec : Prop :=
  ∀ n, P12703109450595347180.a n = A199111 n

/-- Found by the tactic `generating_function`. -/
theorem P12703109450595347180.correct : P12703109450595347180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199111, Nat.add_sub_cancel, A199111.P12703109450595347180.a, A199111.P16186390846937489639.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199111

/-! ## A199111.P233950157729994754

`3*a(n-1)-2` with `a(0)=9`
-/

namespace A199111.P233950157729994754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [9] fun n a =>
  3 * a (n - 1) - 2

end

end A199111.P233950157729994754

namespace A199111

/-- `3*a(n-1)-2` -/
def P233950157729994754.Spec : Prop :=
  ∀ n, P233950157729994754.a n = A199111 n

/-- Found by the tactic `recursion_induction`. -/
theorem P233950157729994754.correct : P233950157729994754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199111, Nat.add_sub_cancel, A199111.P233950157729994754.a, A199111.P16186390846937489639.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199111, Nat.add_sub_cancel, A199111.P233950157729994754.a, A199111.P16186390846937489639.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199111

/-! ## A199111.P9199593376263070115

`or(1, 8*3^n)`
-/

namespace A199111.P9199593376263070115
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (8 * 3 ^ n)

end

end A199111.P9199593376263070115

namespace A199111

/-- `or(1, 8*3^n)` -/
def P9199593376263070115.Spec : Prop :=
  ∀ n, (P9199593376263070115.a n : ℤ) = A199111 n

end A199111

/-! ## A199111.P1733883280428626107

`xor(1, 8*3^n)`
-/

namespace A199111.P1733883280428626107
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (8 * 3 ^ n)

end

end A199111.P1733883280428626107

namespace A199111

/-- `xor(1, 8*3^n)` -/
def P1733883280428626107.Spec : Prop :=
  ∀ n, (P1733883280428626107.a n : ℤ) = A199111 n

end A199111

/-! ## A199111.P12110500133654246778

`Δ[lcm(4, 3^n)+n]`
-/

namespace A199111.P12110500133654246778
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (3 ^ n) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199111.P12110500133654246778

namespace A199111

/-- `Δ[lcm(4, 3^n)+n]` -/
def P12110500133654246778.Spec : Prop :=
  ∀ n, P12110500133654246778.a n = A199111 n

end A199111

/-! ## A199111.P7565954022404596991

`Δ[A003946(n+1)+n]`
-/

namespace A199111.P7565954022404596991
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003946 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199111.P7565954022404596991

namespace A199111

/-- `Δ[A003946(n+1)+n]` -/
def P7565954022404596991.Spec : Prop :=
  ∀ n, P7565954022404596991.a n = A199111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7565954022404596991.correct : P7565954022404596991.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199111] [A199111.P7565954022404596991.f1, A199111.P7565954022404596991.a, A199111.P16186390846937489639.a] [A003946, A003946.P16906267465822723131.a]

end A199111

/-! ## A199111.P9094508716320833805

`Δ[A083313(n+1)+A005056(n)+n]`
-/

namespace A199111.P9094508716320833805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083313 (n + 1) + A005056 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199111.P9094508716320833805

namespace A199111

/-- `Δ[A083313(n+1)+A005056(n)+n]` -/
def P9094508716320833805.Spec : Prop :=
  ∀ n, P9094508716320833805.a n = A199111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9094508716320833805.correct : P9094508716320833805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199111] [A199111.P9094508716320833805.f1, A199111.P9094508716320833805.a, A199111.P16186390846937489639.a] [A005056, A005056.P15191753107222166333.a, A083313, A083313.P17753142552359292385.a]

end A199111

/-! ## A199111.P5335576742847946847

`A176413(n)%A198646(n)`
-/

namespace A199111.P5335576742847946847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A176413 n) (A198646 n)

end

end A199111.P5335576742847946847

namespace A199111

/-- `A176413(n)%A198646(n)` -/
def P5335576742847946847.Spec : Prop :=
  ∀ n, P5335576742847946847.a n = A199111 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5335576742847946847.correct : P5335576742847946847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199111] [A199111.P5335576742847946847.a, A199111.P16186390846937489639.a] [A176413, A176413.P13743259955619831512.a, A198646, A198646.P8836749511217288864.a]

end A199111

/-! ## A199111.P16792003524502563193

`Δ[A052944(n)+Δ[A027649(n)]]`
-/

namespace A199111.P16792003524502563193
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027649 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052944 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199111.P16792003524502563193

namespace A199111

/-- `Δ[A052944(n)+Δ[A027649(n)]]` -/
def P16792003524502563193.Spec : Prop :=
  ∀ n, P16792003524502563193.a n = A199111 n

/-- Found by the tactic `unfold_references`. -/
theorem P16792003524502563193.correct : P16792003524502563193.Spec := by
  intro n
  simp only [A199111, Nat.add_sub_cancel, A199111.P16792003524502563193.f2, A199111.P16792003524502563193.f1, A199111.P16792003524502563193.a, A199111.P16186390846937489639.a, A027649, A027649.P2434933350896167885.a, A052944, A052944.P8155758912192775135.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199111

/-! ## A199111.P797563931714891910

`Δ[4*(sqrt(A001019(n))+2)+n]`
-/

namespace A199111.P797563931714891910
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  4 * (Real.sqrt (A001019 n : ℝ) + 2) + (n : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199111.P797563931714891910

namespace A199111

/-- `Δ[4*(sqrt(A001019(n))+2)+n]` -/
def P797563931714891910.Spec : Prop :=
  ∀ n, P797563931714891910.a n = (A199111 n : ℝ)

end A199111

/-! ## A199111.P3571238273281734598

`(A212703(n+1)+A027471(n+2))/A027471(n+2)`
-/

namespace A199111.P3571238273281734598
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A212703 (n + 1) + A027471 (n + 2) : ℚ) / (A027471 (n + 2) : ℚ)

end

end A199111.P3571238273281734598

namespace A199111

/-- `(A212703(n+1)+A027471(n+2))/A027471(n+2)` -/
def P3571238273281734598.Spec : Prop :=
  ∀ n, P3571238273281734598.a n = (A199111 n : ℚ)

end A199111

/-!
# A199112: a(n) = 10*3^n+1.

The programs for A199112, the canonical program `A199112.P3820334855337971107` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199112 has offset 0).

The definition of A199112 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*3^n+1` (program `A199112.P3820334855337971107`, by `A199112.P3820334855337971107.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199112.P3820334855337971107

`10*3^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199112

/-- `10*3^n+1` -/
def P3820334855337971107.Spec : Prop :=
  ∀ n, (P3820334855337971107.a n : ℤ) = A199112 n

theorem P3820334855337971107.correct : P3820334855337971107.Spec := by
  intro n
  simp only [A199112]

end A199112

/-! ## A199112.P5971087240262299392

`ogf((11-13x)/(1-4x+3x^2))`
-/

namespace A199112.P5971087240262299392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [11, -13] [1, -4, 3] n

end

end A199112.P5971087240262299392

namespace A199112

/-- `ogf((11-13x)/(1-4x+3x^2))` -/
def P5971087240262299392.Spec : Prop :=
  ∀ n, P5971087240262299392.a n = A199112 n

/-- Found by the tactic `generating_function`. -/
theorem P5971087240262299392.correct : P5971087240262299392.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199112, Nat.add_sub_cancel, A199112.P5971087240262299392.a, A199112.P3820334855337971107.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199112

/-! ## A199112.P7980344487151694279

`3*a(n-1)-2` with `a(0)=11`
-/

namespace A199112.P7980344487151694279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [11] fun n a =>
  3 * a (n - 1) - 2

end

end A199112.P7980344487151694279

namespace A199112

/-- `3*a(n-1)-2` -/
def P7980344487151694279.Spec : Prop :=
  ∀ n, P7980344487151694279.a n = A199112 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7980344487151694279.correct : P7980344487151694279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199112, Nat.add_sub_cancel, A199112.P7980344487151694279.a, A199112.P3820334855337971107.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199112, Nat.add_sub_cancel, A199112.P7980344487151694279.a, A199112.P3820334855337971107.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199112

/-! ## A199112.P18101895960549247641

`or(1, 3^n*10)`
-/

namespace A199112.P18101895960549247641
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (3 ^ n * 10)

end

end A199112.P18101895960549247641

namespace A199112

/-- `or(1, 3^n*10)` -/
def P18101895960549247641.Spec : Prop :=
  ∀ n, (P18101895960549247641.a n : ℤ) = A199112 n

end A199112

/-! ## A199112.P100242375629234896

`xor(1, 10*3^n)`
-/

namespace A199112.P100242375629234896
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (10 * 3 ^ n)

end

end A199112.P100242375629234896

namespace A199112

/-- `xor(1, 10*3^n)` -/
def P100242375629234896.Spec : Prop :=
  ∀ n, (P100242375629234896.a n : ℤ) = A199112 n

end A199112

/-! ## A199112.P9992070922395364671

`record[3*T(n-1,k)-2]` with `a(0)=11`
-/

namespace A199112.P9992070922395364671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [11] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199112.P9992070922395364671

namespace A199112

/-- `record[3*T(n-1,k)-2]` -/
def P9992070922395364671.Spec : Prop :=
  ∀ n, P9992070922395364671.a n = A199112 n

end A199112

/-! ## A199112.P10151439704939122789

`Δ[lcm(5, 3^n)+n]`
-/

namespace A199112.P10151439704939122789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 5 (3 ^ n) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199112.P10151439704939122789

namespace A199112

/-- `Δ[lcm(5, 3^n)+n]` -/
def P10151439704939122789.Spec : Prop :=
  ∀ n, P10151439704939122789.a n = A199112 n

end A199112

/-! ## A199112.P9852459755733503790

`A188793(2*n+5)`
-/

namespace A199112.P9852459755733503790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188793 (2 * n + 5)

end

end A199112.P9852459755733503790

namespace A199112

/-- `A188793(2*n+5)` -/
def P9852459755733503790.Spec : Prop :=
  ∀ n, P9852459755733503790.a n = A199112 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9852459755733503790.correct : P9852459755733503790.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199112] [A199112.P9852459755733503790.a, A199112.P3820334855337971107.a] [A188793, A188793.P12829911171154948300.a]

end A199112

/-! ## A199112.P6489991209647046858

`record[2*A162813(n+1)+1]`
-/

namespace A199112.P6489991209647046858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A162813 (n + 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199112.P6489991209647046858

namespace A199112

/-- `record[2*A162813(n+1)+1]` -/
def P6489991209647046858.Spec : Prop :=
  ∀ n, P6489991209647046858.a n = A199112 n

end A199112

/-! ## A199112.P4174479208358268939

`(A116530(n+1)+2)/2`
-/

namespace A199112.P4174479208358268939
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A116530 (n + 1) + 2 : ℚ) / 2

end

end A199112.P4174479208358268939

namespace A199112

/-- `(A116530(n+1)+2)/2` -/
def P4174479208358268939.Spec : Prop :=
  ∀ n, P4174479208358268939.a n = (A199112 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4174479208358268939.correct : P4174479208358268939.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199112] [A199112.P4174479208358268939.a, A199112.P3820334855337971107.a] [A116530, A116530.P8045235601578368166.a]

end A199112

/-! ## A199112.P5681548155684049621

`Δ[A057198(n+1)²]/Δ[A057198(n+1)]`
-/

namespace A199112.P5681548155684049621
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057198 (n + 1) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057198 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) / (f2 (n + 1) - f2 n : ℚ)

end

end A199112.P5681548155684049621

namespace A199112

/-- `Δ[A057198(n+1)²]/Δ[A057198(n+1)]` -/
def P5681548155684049621.Spec : Prop :=
  ∀ n, P5681548155684049621.a n = (A199112 n : ℚ)

end A199112

/-!
# A199113: a(n) = (11*3^n+1)/2.

The programs for A199113, the canonical program `A199113.P8564963332754865843` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199113 has offset 0).

The definition of A199113 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(11*3^n+1)/2` (program `A199113.P9921092473701571148`, by `A199113.P9921092473701571148.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199113.P15806288706874940739

`ogf((6-7x)/(1-4x+3x^2))`
-/

namespace A199113.P15806288706874940739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -7] [1, -4, 3] n

end

end A199113.P15806288706874940739

namespace A199113

/-- `ogf((6-7x)/(1-4x+3x^2))` -/
def P15806288706874940739.Spec : Prop :=
  ∀ n, P15806288706874940739.a n = A199113 n

/-- Found by the tactic `generating_function`. -/
theorem P15806288706874940739.correct : P15806288706874940739.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199113, Nat.add_sub_cancel, A199113.P15806288706874940739.a, A199113.P8564963332754865843.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 2) _ _ (by simp)]
        simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199113

/-! ## A199113.P8564963332754865843

`3*a(n-1)-1` with `a(0)=6`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199113

/-- `3*a(n-1)-1` -/
def P8564963332754865843.Spec : Prop :=
  ∀ n, P8564963332754865843.a n = A199113 n

theorem P8564963332754865843.correct : P8564963332754865843.Spec := by
  intro n
  simp only [A199113]

end A199113

/-! ## A199113.P9921092473701571148

`(11*3^n+1)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A199113.P9921092473701571148
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (11 * 3 ^ n + 1 : ℚ) / 2

end

end A199113.P9921092473701571148

namespace A199113

/-- `(11*3^n+1)/2` -/
def P9921092473701571148.Spec : Prop :=
  ∀ n, P9921092473701571148.a n = (A199113 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P9921092473701571148.correct : P9921092473701571148.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199113, Nat.add_sub_cancel, A199113.P9921092473701571148.a, A199113.P8564963332754865843.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199113, Nat.add_sub_cancel, A199113.P9921092473701571148.a, A199113.P8564963332754865843.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199113

/-! ## A199113.P3358798735088131036

`record[3*T(n-1,k)-1]` with `a(0)=6`
-/

namespace A199113.P3358798735088131036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  3 * SequenceMachineLib.triUp f1 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199113.P3358798735088131036

namespace A199113

/-- `record[3*T(n-1,k)-1]` -/
def P3358798735088131036.Spec : Prop :=
  ∀ n, P3358798735088131036.a n = A199113 n

end A199113

/-! ## A199113.P12322698547053354665

`lcm(3, a(n-1))-1` with `a(0)=6, a(1)=17`
-/

namespace A199113.P12322698547053354665
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6, 17] fun n a =>
  (Int.lcm 3 (a (n - 1)) : ℤ) - 1

end

end A199113.P12322698547053354665

namespace A199113

/-- `lcm(3, a(n-1))-1` -/
def P12322698547053354665.Spec : Prop :=
  ∀ n, P12322698547053354665.a n = A199113 n

end A199113

/-! ## A199113.P7580014536189469367

`a(n-1)/cot(atan(3))-1` with `a(0)=6`
-/

namespace A199113.P7580014536189469367
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) / Real.cot (Real.arctan (3 : ℝ)) - 1

end

end A199113.P7580014536189469367

namespace A199113

/-- `a(n-1)/cot(atan(3))-1` -/
def P7580014536189469367.Spec : Prop :=
  ∀ n, P7580014536189469367.a n = (A199113 n : ℝ)

end A199113

/-! ## A199113.P7127961416166506120

`A052909(n+1)+1`
-/

namespace A199113.P7127961416166506120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052909 (n + 1) + 1

end

end A199113.P7127961416166506120

namespace A199113

/-- `A052909(n+1)+1` -/
def P7127961416166506120.Spec : Prop :=
  ∀ n, P7127961416166506120.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7127961416166506120.correct : P7127961416166506120.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P7127961416166506120.a, A199113.P8564963332754865843.a] [A052909, A052909.P9641342594808510780.a]

end A199113

/-! ## A199113.P12814588121957852902

`A224785(2*n)+5`
-/

namespace A199113.P12814588121957852902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224785 (2 * n) + 5

end

end A199113.P12814588121957852902

namespace A199113

/-- `A224785(2*n)+5` -/
def P12814588121957852902.Spec : Prop :=
  ∀ n, P12814588121957852902.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12814588121957852902.correct : P12814588121957852902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P12814588121957852902.a, A199113.P8564963332754865843.a] [A224785, A224785.P11923518171645727570.a]

end A199113

/-! ## A199113.P15326092865261668144

`A239288(3*(n+1))+2`
-/

namespace A199113.P15326092865261668144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239288 (3 * (n + 1)) + 2

end

end A199113.P15326092865261668144

namespace A199113

/-- `A239288(3*(n+1))+2` -/
def P15326092865261668144.Spec : Prop :=
  ∀ n, P15326092865261668144.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15326092865261668144.correct : P15326092865261668144.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P15326092865261668144.a, A199113.P8564963332754865843.a] [A239288, A239288.P4175178068735540835.a]

end A199113

/-! ## A199113.P1910065110072244723

`A057198(n+1)+3^(n+1)`
-/

namespace A199113.P1910065110072244723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057198 (n + 1) + (3 ^ (n + 1) : ℤ)

end

end A199113.P1910065110072244723

namespace A199113

/-- `A057198(n+1)+3^(n+1)` -/
def P1910065110072244723.Spec : Prop :=
  ∀ n, P1910065110072244723.a n = A199113 n

end A199113

/-! ## A199113.P14214073361856150249

`A007051(n)+A005030(n)`
-/

namespace A199113.P14214073361856150249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007051 n + A005030 n

end

end A199113.P14214073361856150249

namespace A199113

/-- `A007051(n)+A005030(n)` -/
def P14214073361856150249.Spec : Prop :=
  ∀ n, P14214073361856150249.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14214073361856150249.correct : P14214073361856150249.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P14214073361856150249.a, A199113.P8564963332754865843.a] [A005030, A005030.P15967928547537346890.a, A007051, A007051.P7538091996316338365.a]

end A199113

/-! ## A199113.P888848478703476176

`A199109(n)+A008776(n)`
-/

namespace A199113.P888848478703476176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199109 n + A008776 n

end

end A199113.P888848478703476176

namespace A199113

/-- `A199109(n)+A008776(n)` -/
def P888848478703476176.Spec : Prop :=
  ∀ n, P888848478703476176.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P888848478703476176.correct : P888848478703476176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P888848478703476176.a, A199113.P8564963332754865843.a] [A008776, A008776.P11088121667404015999.a, A199109, A199109.P6137584353103682020.a]

end A199113

/-! ## A199113.P8153678876466053962

`A171498(n)+A067771(n)`
-/

namespace A199113.P8153678876466053962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171498 n + A067771 n

end

end A199113.P8153678876466053962

namespace A199113

/-- `A171498(n)+A067771(n)` -/
def P8153678876466053962.Spec : Prop :=
  ∀ n, P8153678876466053962.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8153678876466053962.correct : P8153678876466053962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P8153678876466053962.a, A199113.P8564963332754865843.a] [A067771, A067771.P15536293959813524838.a, A171498, A171498.P16617065330167147573.a]

end A199113

/-! ## A199113.P11568326383137593594

`A198643(n)+A115098(n)`
-/

namespace A199113.P11568326383137593594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198643 n + A115098 n

end

end A199113.P11568326383137593594

namespace A199113

/-- `A198643(n)+A115098(n)` -/
def P11568326383137593594.Spec : Prop :=
  ∀ n, P11568326383137593594.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11568326383137593594.correct : P11568326383137593594.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P11568326383137593594.a, A199113.P8564963332754865843.a] [A115098, A115098.P17482726207794591744.a, A198643, A198643.P10051608865040273514.a]

end A199113

/-! ## A199113.P12564852213198462066

`A168610(n)+A168569(n)`
-/

namespace A199113.P12564852213198462066
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168610 n + A168569 n

end

end A199113.P12564852213198462066

namespace A199113

/-- `A168610(n)+A168569(n)` -/
def P12564852213198462066.Spec : Prop :=
  ∀ n, P12564852213198462066.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12564852213198462066.correct : P12564852213198462066.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P12564852213198462066.a, A199113.P8564963332754865843.a] [A168569, A168569.P13969219728979856736.a, A168610, A168610.P14704023943450790163.a]

end A199113

/-! ## A199113.P4735695848687719096

`A003462(n)+A005030(n)+1`
-/

namespace A199113.P4735695848687719096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003462 n + (A005030 n + 1)

end

end A199113.P4735695848687719096

namespace A199113

/-- `A003462(n)+A005030(n)+1` -/
def P4735695848687719096.Spec : Prop :=
  ∀ n, P4735695848687719096.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4735695848687719096.correct : P4735695848687719096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P4735695848687719096.a, A199113.P8564963332754865843.a] [A003462, A003462.P13985754852886705544.a, A005030, A005030.P15967928547537346890.a]

end A199113

/-! ## A199113.P5468382059575068033

`A067771(n+1)+A024023(n)`
-/

namespace A199113.P5468382059575068033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067771 (n + 1) + A024023 n

end

end A199113.P5468382059575068033

namespace A199113

/-- `A067771(n+1)+A024023(n)` -/
def P5468382059575068033.Spec : Prop :=
  ∀ n, P5468382059575068033.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5468382059575068033.correct : P5468382059575068033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P5468382059575068033.a, A199113.P8564963332754865843.a] [A024023, A024023.P3457506902639293536.a, A067771, A067771.P15536293959813524838.a]

end A199113

/-! ## A199113.P12975742942619603821

`A115099(n)+A116952(n)+1`
-/

namespace A199113.P12975742942619603821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115099 n + (A116952 n + 1)

end

end A199113.P12975742942619603821

namespace A199113

/-- `A115099(n)+A116952(n)+1` -/
def P12975742942619603821.Spec : Prop :=
  ∀ n, P12975742942619603821.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12975742942619603821.correct : P12975742942619603821.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P12975742942619603821.a, A199113.P8564963332754865843.a] [A115099, A115099.P16349918366020435609.a, A116952, A116952.P6732855399248185630.a]

end A199113

/-! ## A199113.P638060938765932485

`A237930(n)+A052919(n+1)`
-/

namespace A199113.P638060938765932485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A237930 n + A052919 (n + 1)

end

end A199113.P638060938765932485

namespace A199113

/-- `A237930(n)+A052919(n+1)` -/
def P638060938765932485.Spec : Prop :=
  ∀ n, P638060938765932485.a n = A199113 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P638060938765932485.correct : P638060938765932485.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199113] [A199113.P638060938765932485.a, A199113.P8564963332754865843.a] [A052919, A052919.P10447713765188693554.a, A237930, A237930.P5739970659027604130.a]

end A199113

/-! ## A199113.P14925518494096379095

`A259821(n+1)+A134931(n)`
-/

namespace A199113.P14925518494096379095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259821 (n + 1) + A134931 n

end

end A199113.P14925518494096379095

namespace A199113

/-- `A259821(n+1)+A134931(n)` -/
def P14925518494096379095.Spec : Prop :=
  ∀ n, P14925518494096379095.a n = A199113 n

end A199113

/-!
# A199114: a(n) = 11*3^n+1.

The programs for A199114, the canonical program `A199114.P12823177751072762605` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199114 has offset 0).

The definition of A199114 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*3^n+1` (program `A199114.P12823177751072762605`, by `A199114.P12823177751072762605.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199114.P12823177751072762605

`11*3^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199114

/-- `11*3^n+1` -/
def P12823177751072762605.Spec : Prop :=
  ∀ n, (P12823177751072762605.a n : ℤ) = A199114 n

theorem P12823177751072762605.correct : P12823177751072762605.Spec := by
  intro n
  simp only [A199114]

end A199114

/-! ## A199114.P7093915952375386472

`ogf((12-14x)/(1-4x+3x^2))`
-/

namespace A199114.P7093915952375386472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [12, -14] [1, -4, 3] n

end

end A199114.P7093915952375386472

namespace A199114

/-- `ogf((12-14x)/(1-4x+3x^2))` -/
def P7093915952375386472.Spec : Prop :=
  ∀ n, P7093915952375386472.a n = A199114 n

/-- Found by the tactic `generating_function`. -/
theorem P7093915952375386472.correct : P7093915952375386472.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199114, Nat.add_sub_cancel, A199114.P7093915952375386472.a, A199114.P12823177751072762605.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199114

/-! ## A199114.P5091203544807429204

`3*a(n-1)-2` with `a(0)=12`
-/

namespace A199114.P5091203544807429204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [12] fun n a =>
  3 * a (n - 1) - 2

end

end A199114.P5091203544807429204

namespace A199114

/-- `3*a(n-1)-2` -/
def P5091203544807429204.Spec : Prop :=
  ∀ n, P5091203544807429204.a n = A199114 n

/-- Found by the tactic `recursion_induction`. -/
theorem P5091203544807429204.correct : P5091203544807429204.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199114, Nat.add_sub_cancel, A199114.P5091203544807429204.a, A199114.P12823177751072762605.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199114, Nat.add_sub_cancel, A199114.P5091203544807429204.a, A199114.P12823177751072762605.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199114

/-! ## A199114.P16917468309737273916

`2*A199113(n)`
-/

namespace A199114.P16917468309737273916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A199113 n

end

end A199114.P16917468309737273916

namespace A199114

/-- `2*A199113(n)` -/
def P16917468309737273916.Spec : Prop :=
  ∀ n, P16917468309737273916.a n = A199114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16917468309737273916.correct : P16917468309737273916.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199114] [A199114.P16917468309737273916.a, A199114.P12823177751072762605.a] [A199113, A199113.P8564963332754865843.a]

end A199114

/-! ## A199114.P15423808043476803927

`xor(1, A198646(n)+3)`
-/

namespace A199114.P15423808043476803927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A198646 n + 3)

end

end A199114.P15423808043476803927

namespace A199114

/-- `xor(1, A198646(n)+3)` -/
def P15423808043476803927.Spec : Prop :=
  ∀ n, P15423808043476803927.a n = A199114 n

end A199114

/-! ## A199114.P17793964886444709112

`2*(A052909(n+1)+1)`
-/

namespace A199114.P17793964886444709112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A052909 (n + 1) + 1)

end

end A199114.P17793964886444709112

namespace A199114

/-- `2*(A052909(n+1)+1)` -/
def P17793964886444709112.Spec : Prop :=
  ∀ n, P17793964886444709112.a n = A199114 n

end A199114

/-! ## A199114.P14693949983944205150

`2*(A224785(2*n+1)+2)`
-/

namespace A199114.P14693949983944205150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A224785 (2 * n + 1) + 2)

end

end A199114.P14693949983944205150

namespace A199114

/-- `2*(A224785(2*n+1)+2)` -/
def P14693949983944205150.Spec : Prop :=
  ∀ n, P14693949983944205150.a n = A199114 n

end A199114

/-! ## A199114.P1274070625153178460

`lcm(A105397(n), A199113(n))`
-/

namespace A199114.P1274070625153178460
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A105397 n) (A199113 n)

end

end A199114.P1274070625153178460

namespace A199114

/-- `lcm(A105397(n), A199113(n))` -/
def P1274070625153178460.Spec : Prop :=
  ∀ n, (P1274070625153178460.a n : ℤ) = A199114 n

end A199114

/-! ## A199114.P2524555327188344035

`2*(A007051(n)+A005030(n))`
-/

namespace A199114.P2524555327188344035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A007051 n + A005030 n)

end

end A199114.P2524555327188344035

namespace A199114

/-- `2*(A007051(n)+A005030(n))` -/
def P2524555327188344035.Spec : Prop :=
  ∀ n, P2524555327188344035.a n = A199114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2524555327188344035.correct : P2524555327188344035.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199114] [A199114.P2524555327188344035.a, A199114.P12823177751072762605.a] [A005030, A005030.P15967928547537346890.a, A007051, A007051.P7538091996316338365.a]

end A199114

/-! ## A199114.P143398451449297738

`2*(A199109(n)+A008776(n))`
-/

namespace A199114.P143398451449297738
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A199109 n + A008776 n)

end

end A199114.P143398451449297738

namespace A199114

/-- `2*(A199109(n)+A008776(n))` -/
def P143398451449297738.Spec : Prop :=
  ∀ n, P143398451449297738.a n = A199114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P143398451449297738.correct : P143398451449297738.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199114] [A199114.P143398451449297738.a, A199114.P12823177751072762605.a] [A008776, A008776.P11088121667404015999.a, A199109, A199109.P6137584353103682020.a]

end A199114

/-! ## A199114.P17027682105336735162

`2*(A171498(n)+A067771(n))`
-/

namespace A199114.P17027682105336735162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A171498 n + A067771 n)

end

end A199114.P17027682105336735162

namespace A199114

/-- `2*(A171498(n)+A067771(n))` -/
def P17027682105336735162.Spec : Prop :=
  ∀ n, P17027682105336735162.a n = A199114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17027682105336735162.correct : P17027682105336735162.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199114] [A199114.P17027682105336735162.a, A199114.P12823177751072762605.a] [A067771, A067771.P15536293959813524838.a, A171498, A171498.P16617065330167147573.a]

end A199114

/-! ## A199114.P6212371583448778100

`2*(A198643(n)+A115098(n))`
-/

namespace A199114.P6212371583448778100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A198643 n + A115098 n)

end

end A199114.P6212371583448778100

namespace A199114

/-- `2*(A198643(n)+A115098(n))` -/
def P6212371583448778100.Spec : Prop :=
  ∀ n, P6212371583448778100.a n = A199114 n

end A199114

/-! ## A199114.P3051851139580768990

`2*(A168610(n)+A168569(n))`
-/

namespace A199114.P3051851139580768990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A168610 n + A168569 n)

end

end A199114.P3051851139580768990

namespace A199114

/-- `2*(A168610(n)+A168569(n))` -/
def P3051851139580768990.Spec : Prop :=
  ∀ n, P3051851139580768990.a n = A199114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3051851139580768990.correct : P3051851139580768990.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199114] [A199114.P3051851139580768990.a, A199114.P12823177751072762605.a] [A168569, A168569.P13969219728979856736.a, A168610, A168610.P14704023943450790163.a]

end A199114

/-! ## A199114.P11851113445182441736

`2*(A198644(n)-A134931(n))`
-/

namespace A199114.P11851113445182441736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A198644 n - A134931 n)

end

end A199114.P11851113445182441736

namespace A199114

/-- `2*(A198644(n)-A134931(n))` -/
def P11851113445182441736.Spec : Prop :=
  ∀ n, P11851113445182441736.a n = A199114 n

end A199114

/-! ## A199114.P5646831156932198883

`Δ[A233656(n+2)+A034472(n)]`
-/

namespace A199114.P5646831156932198883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233656 (n + 2) + A034472 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199114.P5646831156932198883

namespace A199114

/-- `Δ[A233656(n+2)+A034472(n)]` -/
def P5646831156932198883.Spec : Prop :=
  ∀ n, P5646831156932198883.a n = A199114 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5646831156932198883.correct : P5646831156932198883.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199114] [A199114.P5646831156932198883.f1, A199114.P5646831156932198883.a, A199114.P12823177751072762605.a] [A034472, A034472.P6935477064191477456.a, A233656, A233656.P9766195256551268886.a]

end A199114

/-! ## A199114.P9535150618720161924

`(A120354(n)+A120353(n+1))/A120354(n)`
-/

namespace A199114.P9535150618720161924
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A120354 n + A120353 (n + 1) : ℚ) / (A120354 n : ℚ)

end

end A199114.P9535150618720161924

namespace A199114

/-- `(A120354(n)+A120353(n+1))/A120354(n)` -/
def P9535150618720161924.Spec : Prop :=
  ∀ n, P9535150618720161924.a n = (A199114 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9535150618720161924.correct : P9535150618720161924.Spec := by
  sequence_tactic Tactics.window7_closers_references [A199114] [A199114.P9535150618720161924.a, A199114.P12823177751072762605.a] [A120353, A120353.P14065190886964983014.a, A120354, A120354.P15435024084218546282.a]

end A199114

/-!
# A199115: a(n) = 5*4^n+1.

The programs for A199115, the canonical program `A199115.P17558246874276297654` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199115 has offset 0).

The definition of A199115 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `5*4^n+1` (program `A199115.P17558246874276297654`, by `A199115.P17558246874276297654.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199115.P17558246874276297654

`5*4^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199115

/-- `5*4^n+1` -/
def P17558246874276297654.Spec : Prop :=
  ∀ n, (P17558246874276297654.a n : ℤ) = A199115 n

theorem P17558246874276297654.correct : P17558246874276297654.Spec := by
  intro n
  simp only [A199115]

end A199115

/-! ## A199115.P5546513617671297348

`ogf((6-9x)/(1-5x+4x^2))`
-/

namespace A199115.P5546513617671297348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [6, -9] [1, -5, 4] n

end

end A199115.P5546513617671297348

namespace A199115

/-- `ogf((6-9x)/(1-5x+4x^2))` -/
def P5546513617671297348.Spec : Prop :=
  ∀ n, P5546513617671297348.a n = A199115 n

/-- Found by the tactic `generating_function`. -/
theorem P5546513617671297348.correct : P5546513617671297348.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199115, Nat.add_sub_cancel, A199115.P5546513617671297348.a, A199115.P17558246874276297654.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199115

/-! ## A199115.P18310959254564087977

`4*a(n-1)-3` with `a(0)=6`
-/

namespace A199115.P18310959254564087977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [6] fun n a =>
  4 * a (n - 1) - 3

end

end A199115.P18310959254564087977

namespace A199115

/-- `4*a(n-1)-3` -/
def P18310959254564087977.Spec : Prop :=
  ∀ n, P18310959254564087977.a n = A199115 n

/-- Found by the tactic `recursion_induction`. -/
theorem P18310959254564087977.correct : P18310959254564087977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199115, Nat.add_sub_cancel, A199115.P18310959254564087977.a, A199115.P17558246874276297654.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199115, Nat.add_sub_cancel, A199115.P18310959254564087977.a, A199115.P17558246874276297654.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199115

/-! ## A199115.P12793492300114991219

`3*A136412(n)`
-/

namespace A199115.P12793492300114991219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A136412 n

end

end A199115.P12793492300114991219

namespace A199115

/-- `3*A136412(n)` -/
def P12793492300114991219.Spec : Prop :=
  ∀ n, P12793492300114991219.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12793492300114991219.correct : P12793492300114991219.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P12793492300114991219.a, A199115.P17558246874276297654.a] [A136412, A136412.P16690639814129564488.a]

end A199115

/-! ## A199115.P17263059462708643487

`record[4*T(n-1,k)-3]` with `a(0)=6`
-/

namespace A199115.P17263059462708643487
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199115.P17263059462708643487

namespace A199115

/-- `record[4*T(n-1,k)-3]` -/
def P17263059462708643487.Spec : Prop :=
  ∀ n, P17263059462708643487.a n = A199115 n

end A199115

/-! ## A199115.P13760153115448249283

`record[4*T(n-1,k-1)-3]` with `a(0)=6`
-/

namespace A199115.P13760153115448249283
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [6] fun n f1 =>
  4 * SequenceMachineLib.triUpLeft f1 n - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199115.P13760153115448249283

namespace A199115

/-- `record[4*T(n-1,k-1)-3]` -/
def P13760153115448249283.Spec : Prop :=
  ∀ n, P13760153115448249283.a n = A199115 n

end A199115

/-! ## A199115.P4315003366918683689

`a(n-1)/(1/2)²-3` with `a(0)=6`
-/

namespace A199115.P4315003366918683689
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [6] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - 3

end

end A199115.P4315003366918683689

namespace A199115

/-- `a(n-1)/(1/2)²-3` -/
def P4315003366918683689.Spec : Prop :=
  ∀ n, P4315003366918683689.a n = (A199115 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P4315003366918683689.correct : P4315003366918683689.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199115, Nat.add_sub_cancel, A199115.P4315003366918683689.a, A199115.P17558246874276297654.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199115, Nat.add_sub_cancel, A199115.P4315003366918683689.a, A199115.P17558246874276297654.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199115

/-! ## A199115.P2887234015636780732

`A083575(2*n)`
-/

namespace A199115.P2887234015636780732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083575 (2 * n)

end

end A199115.P2887234015636780732

namespace A199115

/-- `A083575(2*n)` -/
def P2887234015636780732.Spec : Prop :=
  ∀ n, P2887234015636780732.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2887234015636780732.correct : P2887234015636780732.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P2887234015636780732.a, A199115.P17558246874276297654.a] [A083575, A083575.P14884547013397812456.a]

end A199115

/-! ## A199115.P12002617672660281307

`Δ[3*A164044(n)]`
-/

namespace A199115.P12002617672660281307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A164044 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199115.P12002617672660281307

namespace A199115

/-- `Δ[3*A164044(n)]` -/
def P12002617672660281307.Spec : Prop :=
  ∀ n, P12002617672660281307.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12002617672660281307.correct : P12002617672660281307.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P12002617672660281307.f1, A199115.P12002617672660281307.a, A199115.P17558246874276297654.a] [A164044, A164044.P1040865053773046633.a]

end A199115

/-! ## A199115.P4058092080269818578

`record[3*A255138(n)]`
-/

namespace A199115.P4058092080269818578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A255138 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199115.P4058092080269818578

namespace A199115

/-- `record[3*A255138(n)]` -/
def P4058092080269818578.Spec : Prop :=
  ∀ n, P4058092080269818578.a n = A199115 n

end A199115

/-! ## A199115.P5547938690742875476

`3*(A020989(n)+1)`
-/

namespace A199115.P5547938690742875476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A020989 n + 1)

end

end A199115.P5547938690742875476

namespace A199115

/-- `3*(A020989(n)+1)` -/
def P5547938690742875476.Spec : Prop :=
  ∀ n, P5547938690742875476.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5547938690742875476.correct : P5547938690742875476.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P5547938690742875476.a, A199115.P17558246874276297654.a] [A020989, A020989.P9732876431631059566.a]

end A199115

/-! ## A199115.P6860997111812730864

`A122973(n+1)/2`
-/

namespace A199115.P6860997111812730864
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A122973 (n + 1) : ℚ) / 2

end

end A199115.P6860997111812730864

namespace A199115

/-- `A122973(n+1)/2` -/
def P6860997111812730864.Spec : Prop :=
  ∀ n, P6860997111812730864.a n = (A199115 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6860997111812730864.correct : P6860997111812730864.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P6860997111812730864.a, A199115.P17558246874276297654.a] [A122973, A122973.P8884996453562385531.a]

end A199115

/-! ## A199115.P7154211489416456439

`(A199209(n)+1)/2`
-/

namespace A199115.P7154211489416456439
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A199209 n + 1 : ℚ) / 2

end

end A199115.P7154211489416456439

namespace A199115

/-- `(A199209(n)+1)/2` -/
def P7154211489416456439.Spec : Prop :=
  ∀ n, P7154211489416456439.a n = (A199115 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P7154211489416456439.correct : P7154211489416456439.Spec := by
  intro n
  simp only [A199115, Nat.add_sub_cancel, A199115.P7154211489416456439.a, A199115.P17558246874276297654.a, A199209, A199209.P9937275797404371116.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199115

/-! ## A199115.P4772018057665756644

`3*(A135583(n)-1)`
-/

namespace A199115.P4772018057665756644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (A135583 n - 1)

end

end A199115.P4772018057665756644

namespace A199115

/-- `3*(A135583(n)-1)` -/
def P4772018057665756644.Spec : Prop :=
  ∀ n, P4772018057665756644.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4772018057665756644.correct : P4772018057665756644.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P4772018057665756644.a, A199115.P17558246874276297654.a] [A135583, A135583.P5233325972027640022.a]

end A199115

/-! ## A199115.P15788735316441447096

`3*A048573(2*n)`
-/

namespace A199115.P15788735316441447096
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A048573 (2 * n)

end

end A199115.P15788735316441447096

namespace A199115

/-- `3*A048573(2*n)` -/
def P15788735316441447096.Spec : Prop :=
  ∀ n, P15788735316441447096.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15788735316441447096.correct : P15788735316441447096.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P15788735316441447096.a, A199115.P17558246874276297654.a] [A048573, A048573.P2715505086605759479.a]

end A199115

/-! ## A199115.P10801120586245354030

`3*(3-A165752(n))`
-/

namespace A199115.P10801120586245354030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (3 - A165752 n)

end

end A199115.P10801120586245354030

namespace A199115

/-- `3*(3-A165752(n))` -/
def P10801120586245354030.Spec : Prop :=
  ∀ n, P10801120586245354030.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10801120586245354030.correct : P10801120586245354030.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P10801120586245354030.a, A199115.P17558246874276297654.a] [A165752, A165752.P7370415444370669443.a]

end A199115

/-! ## A199115.P13546150867153377383

`3*A171231(2*n)`
-/

namespace A199115.P13546150867153377383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A171231 (2 * n)

end

end A199115.P13546150867153377383

namespace A199115

/-- `3*A171231(2*n)` -/
def P13546150867153377383.Spec : Prop :=
  ∀ n, P13546150867153377383.a n = A199115 n

end A199115

/-! ## A199115.P2925195252118689561

`3*A255138(2*n)`
-/

namespace A199115.P2925195252118689561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A255138 (2 * n)

end

end A199115.P2925195252118689561

namespace A199115

/-- `3*A255138(2*n)` -/
def P2925195252118689561.Spec : Prop :=
  ∀ n, P2925195252118689561.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2925195252118689561.correct : P2925195252118689561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P2925195252118689561.a, A199115.P17558246874276297654.a] [A255138, A255138.P7440242567589312820.a]

end A199115

/-! ## A199115.P7578140676907973702

`3*A136336(2*n+1)`
-/

namespace A199115.P7578140676907973702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A136336 (2 * n + 1)

end

end A199115.P7578140676907973702

namespace A199115

/-- `3*A136336(2*n+1)` -/
def P7578140676907973702.Spec : Prop :=
  ∀ n, P7578140676907973702.a n = A199115 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7578140676907973702.correct : P7578140676907973702.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199115] [A199115.P7578140676907973702.a, A199115.P17558246874276297654.a] [A136336, A136336.P16388555283271138487.a]

end A199115

/-! ## A199115.P18079680953905649212

`3*A136408(2*n+1)`
-/

namespace A199115.P18079680953905649212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A136408 (2 * n + 1)

end

end A199115.P18079680953905649212

namespace A199115

/-- `3*A136408(2*n+1)` -/
def P18079680953905649212.Spec : Prop :=
  ∀ n, P18079680953905649212.a n = A199115 n

end A199115

/-!
# A199116: a(n) = 6*4^n + 1.

The programs for A199116, the canonical program `A199116.P5574724828079957201` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199116 has offset 0).

The definition of A199116 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `6*4^n+1` (program `A199116.P5574724828079957201`, by `A199116.P5574724828079957201.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A199116.P5574724828079957201

`6*4^n+1`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199116

/-- `6*4^n+1` -/
def P5574724828079957201.Spec : Prop :=
  ∀ n, (P5574724828079957201.a n : ℤ) = A199116 n

theorem P5574724828079957201.correct : P5574724828079957201.Spec := by
  intro n
  simp only [A199116]

end A199116

/-! ## A199116.P2442278981970507954

`ogf((7-10x)/(1-5x+4x^2))`
-/

namespace A199116.P2442278981970507954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [7, -10] [1, -5, 4] n

end

end A199116.P2442278981970507954

namespace A199116

/-- `ogf((7-10x)/(1-5x+4x^2))` -/
def P2442278981970507954.Spec : Prop :=
  ∀ n, P2442278981970507954.a n = A199116 n

/-- Found by the tactic `generating_function`. -/
theorem P2442278981970507954.correct : P2442278981970507954.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199116, Nat.add_sub_cancel, A199116.P2442278981970507954.a, A199116.P5574724828079957201.a, SequenceMachineLib.memo_apply] at ih ⊢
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
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A199116

/-! ## A199116.P58930710628517542

`4*a(n-1)-3` with `a(0)=7`
-/

namespace A199116.P58930710628517542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  4 * a (n - 1) - 3

end

end A199116.P58930710628517542

namespace A199116

/-- `4*a(n-1)-3` -/
def P58930710628517542.Spec : Prop :=
  ∀ n, P58930710628517542.a n = A199116 n

/-- Found by the tactic `recursion_induction`. -/
theorem P58930710628517542.correct : P58930710628517542.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199116, Nat.add_sub_cancel, A199116.P58930710628517542.a, A199116.P5574724828079957201.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199116, Nat.add_sub_cancel, A199116.P58930710628517542.a, A199116.P5574724828079957201.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199116

/-! ## A199116.P2401180966597593642

`or(1, 4^n*6)`
-/

namespace A199116.P2401180966597593642
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (4 ^ n * 6)

end

end A199116.P2401180966597593642

namespace A199116

/-- `or(1, 4^n*6)` -/
def P2401180966597593642.Spec : Prop :=
  ∀ n, (P2401180966597593642.a n : ℤ) = A199116 n

end A199116

/-! ## A199116.P11445550021397608157

`xor(1, 6*4^n)`
-/

namespace A199116.P11445550021397608157
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (6 * 4 ^ n)

end

end A199116.P11445550021397608157

namespace A199116

/-- `xor(1, 6*4^n)` -/
def P11445550021397608157.Spec : Prop :=
  ∀ n, (P11445550021397608157.a n : ℤ) = A199116 n

end A199116

/-! ## A199116.P1014328577838654557

`record[4*T(n-1,k)-3]` with `a(0)=7`
-/

namespace A199116.P1014328577838654557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [7] fun n f1 =>
  4 * SequenceMachineLib.triUp f1 n - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199116.P1014328577838654557

namespace A199116

/-- `record[4*T(n-1,k)-3]` -/
def P1014328577838654557.Spec : Prop :=
  ∀ n, P1014328577838654557.a n = A199116 n

end A199116

/-! ## A199116.P7568075491427772

`lcm(4, a(n-1))-3` with `a(0)=7`
-/

namespace A199116.P7568075491427772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  (Int.lcm 4 (a (n - 1)) : ℤ) - 3

end

end A199116.P7568075491427772

namespace A199116

/-- `lcm(4, a(n-1))-3` -/
def P7568075491427772.Spec : Prop :=
  ∀ n, P7568075491427772.a n = A199116 n

end A199116

/-! ## A199116.P216922229816122890

`or(2, Δ[4^(n+1)])/2`
-/

namespace A199116.P216922229816122890
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 2

end

end A199116.P216922229816122890

namespace A199116

/-- `or(2, Δ[4^(n+1)])/2` -/
def P216922229816122890.Spec : Prop :=
  ∀ n, P216922229816122890.a n = (A199116 n : ℚ)

end A199116

/-! ## A199116.P6925029231604167275

`xor(2, Δ[4^(n+1)])/2`
-/

namespace A199116.P6925029231604167275
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 ^ (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor 2 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℚ) / 2

end

end A199116.P6925029231604167275

namespace A199116

/-- `xor(2, Δ[4^(n+1)])/2` -/
def P6925029231604167275.Spec : Prop :=
  ∀ n, P6925029231604167275.a n = (A199116 n : ℚ)

end A199116

/-! ## A199116.P17613939475771530556

`record[Δ[(-2)^(n+1)]+1]`
-/

namespace A199116.P17613939475771530556
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-2) ^ (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199116.P17613939475771530556

namespace A199116

/-- `record[Δ[(-2)^(n+1)]+1]` -/
def P17613939475771530556.Spec : Prop :=
  ∀ n, P17613939475771530556.a n = A199116 n

end A199116

/-! ## A199116.P3491979362315957444

`Δ[or(n, 2^(n+1+n))]`
-/

namespace A199116.P3491979362315957444
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (2 ^ (n + 1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199116.P3491979362315957444

namespace A199116

/-- `Δ[or(n, 2^(n+1+n))]` -/
def P3491979362315957444.Spec : Prop :=
  ∀ n, P3491979362315957444.a n = A199116 n

end A199116

/-! ## A199116.P2759654738620074821

`Δ[xor(n, 2^(n+1+n))]`
-/

namespace A199116.P2759654738620074821
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 ^ (n + 1 + n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A199116.P2759654738620074821

namespace A199116

/-- `Δ[xor(n, 2^(n+1+n))]` -/
def P2759654738620074821.Spec : Prop :=
  ∀ n, P2759654738620074821.a n = A199116 n

end A199116

/-! ## A199116.P18125670649962384220

`a(n-1)/(1/2)²-3` with `a(0)=7`
-/

namespace A199116.P18125670649962384220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) / ((1 : ℚ) / 2) ^ 2 - 3

end

end A199116.P18125670649962384220

namespace A199116

/-- `a(n-1)/(1/2)²-3` -/
def P18125670649962384220.Spec : Prop :=
  ∀ n, P18125670649962384220.a n = (A199116 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P18125670649962384220.correct : P18125670649962384220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A199116, Nat.add_sub_cancel, A199116.P18125670649962384220.a, A199116.P5574724828079957201.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A199116, Nat.add_sub_cancel, A199116.P18125670649962384220.a, A199116.P5574724828079957201.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A199116

/-! ## A199116.P18346209857751449326

`A181565(Δ[n²])`
-/

namespace A199116.P18346209857751449326
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181565 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199116.P18346209857751449326

namespace A199116

/-- `A181565(Δ[n²])` -/
def P18346209857751449326.Spec : Prop :=
  ∀ n, P18346209857751449326.a n = A199116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18346209857751449326.correct : P18346209857751449326.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199116] [A199116.P18346209857751449326.f1, A199116.P18346209857751449326.a, A199116.P5574724828079957201.a] [A181565, A181565.P8755880695475505405.a]

end A199116

/-! ## A199116.P13807169765525164842

`A201630(Δ[n²])`
-/

namespace A199116.P13807169765525164842
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201630 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199116.P13807169765525164842

namespace A199116

/-- `A201630(Δ[n²])` -/
def P13807169765525164842.Spec : Prop :=
  ∀ n, P13807169765525164842.a n = A199116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13807169765525164842.correct : P13807169765525164842.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199116] [A199116.P13807169765525164842.f1, A199116.P13807169765525164842.a, A199116.P5574724828079957201.a] [A201630, A201630.P14709642753176078319.a]

end A199116

/-! ## A199116.P13210573389319774041

`A280173(Δ[n²])`
-/

namespace A199116.P13210573389319774041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280173 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199116.P13210573389319774041

namespace A199116

/-- `A280173(Δ[n²])` -/
def P13210573389319774041.Spec : Prop :=
  ∀ n, P13210573389319774041.a n = A199116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13210573389319774041.correct : P13210573389319774041.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199116] [A199116.P13210573389319774041.f1, A199116.P13210573389319774041.a, A199116.P5574724828079957201.a] [A280173, A280173.P18437683699057164213.a]

end A199116

/-! ## A199116.P7208036031473977136

`A280345(Δ[n²])`
-/

namespace A199116.P7208036031473977136
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280345 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A199116.P7208036031473977136

namespace A199116

/-- `A280345(Δ[n²])` -/
def P7208036031473977136.Spec : Prop :=
  ∀ n, P7208036031473977136.a n = A199116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7208036031473977136.correct : P7208036031473977136.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199116] [A199116.P7208036031473977136.f1, A199116.P7208036031473977136.a, A199116.P5574724828079957201.a] [A280345, A280345.P11159356857183546691.a]

end A199116

/-! ## A199116.P12257226308092676786

`Δ[A221130(n+1)]`
-/

namespace A199116.P12257226308092676786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221130 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199116.P12257226308092676786

namespace A199116

/-- `Δ[A221130(n+1)]` -/
def P12257226308092676786.Spec : Prop :=
  ∀ n, P12257226308092676786.a n = A199116 n

end A199116

/-! ## A199116.P10018717162525144968

`Δ[A002446(n)+n]`
-/

namespace A199116.P10018717162525144968
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002446 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199116.P10018717162525144968

namespace A199116

/-- `Δ[A002446(n)+n]` -/
def P10018717162525144968.Spec : Prop :=
  ∀ n, P10018717162525144968.a n = A199116 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10018717162525144968.correct : P10018717162525144968.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A199116] [A199116.P10018717162525144968.f1, A199116.P10018717162525144968.a, A199116.P5574724828079957201.a] [A002446, A002446.P10853448081415230219.a]

end A199116

/-! ## A199116.P10644174152705293788

`Δ[A083420(n)+n]`
-/

namespace A199116.P10644174152705293788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083420 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A199116.P10644174152705293788

namespace A199116

/-- `Δ[A083420(n)+n]` -/
def P10644174152705293788.Spec : Prop :=
  ∀ n, P10644174152705293788.a n = A199116 n

/-- Found by the tactic `unfold_references`. -/
theorem P10644174152705293788.correct : P10644174152705293788.Spec := by
  intro n
  simp only [A199116, Nat.add_sub_cancel, A199116.P10644174152705293788.f1, A199116.P10644174152705293788.a, A199116.P5574724828079957201.a, A083420, A083420.P7041071117902394658.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A199116

/-!
# A199117: Integer values of A048153(n)/n in the order they appear in A048153.

The programs for A199117, the canonical program `A199117.P5498081074860020057` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199117 has offset 1).

The definition of A199117 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1001 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199117.P13624193483203937309

`A048153(lt[3*n, lcm(6, n)])/or(1, 3*n+1)`
-/

namespace A199117.P13624193483203937309
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 6 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048153 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n) : ℚ) / (Nat.lor 1 (3 * n + 1) : ℚ)

end

end A199117.P13624193483203937309

namespace A199117

/-- `A048153(lt[3*n, lcm(6, n)])/or(1, 3*n+1)` -/
def P13624193483203937309.Spec : Prop :=
  ∀ n, P13624193483203937309.a n = (A199117 (n + 1) : ℚ)

end A199117

/-! ## A199117.P8346395907266987527

`A048153(∑[4/gcd(2, n)]-1)/or(1, 3*n+1)`
-/

namespace A199117.P8346395907266987527
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 / (Nat.gcd 2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048153 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j - 1)).toNat : ℚ) / (Nat.lor 1 (3 * n + 1) : ℚ)

end

end A199117.P8346395907266987527

namespace A199117

/-- `A048153(∑[4/gcd(2, n)]-1)/or(1, 3*n+1)` -/
def P8346395907266987527.Spec : Prop :=
  ∀ n, P8346395907266987527.a n = (A199117 (n + 1) : ℚ)

end A199117

/-! ## A199117.P15347524903276150836

`A048153(∑[3^and(1, n)]+n)/or(1, 3*n+1)`
-/

namespace A199117.P15347524903276150836
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 ^ Nat.land 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048153 (∑ j ∈ Finset.range (n + 1), f1 j + n) : ℚ) / (Nat.lor 1 (3 * n + 1) : ℚ)

end

end A199117.P15347524903276150836

namespace A199117

/-- `A048153(∑[3^and(1, n)]+n)/or(1, 3*n+1)` -/
def P15347524903276150836.Spec : Prop :=
  ∀ n, P15347524903276150836.a n = (A199117 (n + 1) : ℚ)

end A199117

/-! ## A199117.P14122108570482496484

`A231589(or(1, 3*n+1))%A084060(n)`
-/

namespace A199117.P14122108570482496484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231589 (Nat.lor 1 (3 * n + 1))) (A084060 n)

end

end A199117.P14122108570482496484

namespace A199117

/-- `A231589(or(1, 3*n+1))%A084060(n)` -/
def P14122108570482496484.Spec : Prop :=
  ∀ n, P14122108570482496484.a n = A199117 (n + 1)

end A199117

/-! ## A199117.P1558213182138704537

`A048153(or(1, 3*n+1))/lt[3, A020639(n+6)]`
-/

namespace A199117.P1558213182138704537
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 6)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048153 (Nat.lor 1 (3 * n + 1)) : ℚ) / (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n : ℚ)

end

end A199117.P1558213182138704537

namespace A199117

/-- `A048153(or(1, 3*n+1))/lt[3, A020639(n+6)]` -/
def P1558213182138704537.Spec : Prop :=
  ∀ n, P1558213182138704537.a n = (A199117 (n + 1) : ℚ)

end A199117

/-! ## A199117.P220154700639193143

`A231589(A007310(n+1))%A084060(n)`
-/

namespace A199117.P220154700639193143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A231589 (A007310 (n + 1)).toNat) (A084060 n)

end

end A199117.P220154700639193143

namespace A199117

/-- `A231589(A007310(n+1))%A084060(n)` -/
def P220154700639193143.Spec : Prop :=
  ∀ n, P220154700639193143.a n = A199117 (n + 1)

end A199117

/-! ## A199117.P5498081074860020057

`floor(A048153(A007310(n+1))/A016777(n))`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A199117

/-- `floor(A048153(A007310(n+1))/A016777(n))` -/
def P5498081074860020057.Spec : Prop :=
  ∀ n, P5498081074860020057.a n = A199117 (n + 1)

theorem P5498081074860020057.correct : P5498081074860020057.Spec := by
  intro n
  simp only [A199117, Nat.add_sub_cancel]

end A199117

/-! ## A199117.P14208695699928383768

`A048153(A007310(n+1))/Δ[A032528(n)]`
-/

namespace A199117.P14208695699928383768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032528 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A048153 (A007310 (n + 1)).toNat : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A199117.P14208695699928383768

namespace A199117

/-- `A048153(A007310(n+1))/Δ[A032528(n)]` -/
def P14208695699928383768.Spec : Prop :=
  ∀ n, P14208695699928383768.a n = (A199117 (n + 1) : ℚ)

end A199117

/-!
# A199118: Number of partitions of n into terms of (1,3)-Ulam sequence, cf. A002859.

The programs for A199118, there is no canonical definition to state claims against.
-/

/-! ## A199118.P16311851602139893628

`A248333(A347548(n+6)+3)`
-/

namespace A199118.P16311851602139893628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248333 (A347548 (n + 6) + 3).toNat

end

end A199118.P16311851602139893628

/-! ## A199118.P13477988273558024091

`A008616(A267757(n+1)%A111441(n+1))`
-/

namespace A199118.P13477988273558024091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008616 (Int.tmod (A267757 (n + 1)) (A111441 (n + 1))).toNat

end

end A199118.P13477988273558024091

/-! ## A199118.P15435843915989618598

`A394247(A306483(n))`
-/

namespace A199118.P15435843915989618598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394247 (A306483 n).toNat

end

end A199118.P15435843915989618598

/-! ## A199118.P7911166337230040979

`A280451(n)+A010060(A326256(3*(n+1)))`
-/

namespace A199118.P7911166337230040979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280451 n + A010060 (A326256 (3 * (n + 1))).toNat

end

end A199118.P7911166337230040979

/-!
# A199122: Number of partitions of n into terms of (2,3)-Ulam sequence, cf. A001857.

The programs for A199122, there is no canonical definition to state claims against.
-/

/-! ## A199122.P15230587760595538288

`A000700(∑[A120263(A182522(n))])`
-/

namespace A199122.P15230587760595538288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120263 (A182522 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000700 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A199122.P15230587760595538288

/-!
# A199123: Number of partitions of n into distinct terms of (2,3)-Ulam sequence, cf. A001857.

The programs for A199123, there is no canonical definition to state claims against.
-/

/-! ## A199123.P15430584998797403310

`A178487(A003114(3*(n+1))*A358011(n))`
-/

namespace A199123.P15430584998797403310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178487 (A003114 (3 * (n + 1)) * A358011 n).toNat

end

end A199123.P15430584998797403310

/-! ## A199123.P18441684900845076658

`A103921(lcm(A002622(n), A219107(n)))`
-/

namespace A199123.P18441684900845076658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103921 (Int.lcm (A002622 n) (A219107 n))

end

end A199123.P18441684900845076658

/-! ## A199123.P8135373412290652076

`A073490(A360885(n))+A000586(n)`
-/

namespace A199123.P8135373412290652076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073490 (A360885 n).toNat + A000586 n

end

end A199123.P8135373412290652076

/-! ## A199123.P2879309845745751370

`A358011(n)+A073490(A360885(n))`
-/

namespace A199123.P2879309845745751370
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358011 n + A073490 (A360885 n).toNat

end

end A199123.P2879309845745751370

/-! ## A199123.P17264018756406163101

`A224782(lcm(A077074(n), A154533(n)))`
-/

namespace A199123.P17264018756406163101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A224782 (Int.lcm (A077074 n) (A154533 n))

end

end A199123.P17264018756406163101

/-!
# A199124: Least prime having 1 more digit and higher sum of digits than the preceding term.

The programs for A199124, there is no canonical definition to state claims against.
-/

/-! ## A199124.P13945863422292174176

`10^n+A199190(n+1)`
-/

namespace A199124.P13945863422292174176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (10 ^ n : ℤ) + A199190 (n + 1)

end

end A199124.P13945863422292174176

/-! ## A199124.P12846030590451861664

`A011557(n)+record[A199190(n+1)]`
-/

namespace A199124.P12846030590451861664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199190 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011557 n + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199124.P12846030590451861664

/-! ## A199124.P7609192289317065294

`A199190(n+1)+A002283(n)+1`
-/

namespace A199124.P7609192289317065294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199190 (n + 1) + (A002283 n + 1)

end

end A199124.P7609192289317065294

/-!
# A199125: Number of n X n 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199125, there is no canonical definition to state claims against.
-/

/-! ## A199125.P15979730124256994903

`A199133(∑[4*n]+1)`
-/

namespace A199125.P15979730124256994903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199125.P15979730124256994903

/-! ## A199125.P13190017481415726746

`record[A199133(A330613(n+1))]`
-/

namespace A199125.P13190017481415726746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199125.P13190017481415726746

/-! ## A199125.P10454124759269581025

`record[A003982(n)*A199133(n+1)]`
-/

namespace A199125.P10454124759269581025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A199133 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199125.P10454124759269581025

/-! ## A199125.P4653011744748473720

`record[gcd(A112467(n), A199133(n+1))]`
-/

namespace A199125.P4653011744748473720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A112467 n) (A199133 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199125.P4653011744748473720

/-!
# A199126: Number of nX1 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199126, there is no canonical definition to state claims against.
-/

/-! ## A199126.P13830405804243378047

`A199133(∑[n]+1)`
-/

namespace A199126.P13830405804243378047
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199126.P13830405804243378047

/-! ## A199126.P1188026249360715813

`A199246(∑[n]+1)`
-/

namespace A199126.P1188026249360715813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199246 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199126.P1188026249360715813

/-!
# A199127: Number of n X 2 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199127, the canonical program `A199127.P16237514003601526518` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199127 has offset 1).

The definition of A199127 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 214 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199127.P16237514003601526518

`A022916(((n+1)^4)%3+n)`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A199127

/-- `A022916(((n+1)^4)%3+n)` -/
def P16237514003601526518.Spec : Prop :=
  ∀ n, P16237514003601526518.a n = A199127 (n + 1)

theorem P16237514003601526518.correct : P16237514003601526518.Spec := by
  intro n
  simp only [A199127, Nat.add_sub_cancel]

end A199127

/-! ## A199127.P83980972752719809

`A040000(n)*A199094(n+1)`
-/

namespace A199127.P83980972752719809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A199094 (n + 1)

end

end A199127.P83980972752719809

namespace A199127

/-- `A040000(n)*A199094(n+1)` -/
def P83980972752719809.Spec : Prop :=
  ∀ n, P83980972752719809.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P11753750690574068967

`A036453(n+1)*A199094(n+1)`
-/

namespace A199127.P11753750690574068967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A199094 (n + 1)

end

end A199127.P11753750690574068967

namespace A199127

/-- `A036453(n+1)*A199094(n+1)` -/
def P11753750690574068967.Spec : Prop :=
  ∀ n, P11753750690574068967.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P4627338195442411981

`A020639(A008458(n))*A199094(n+1)`
-/

namespace A199127.P4627338195442411981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008458 n).toNat * A199094 (n + 1)

end

end A199127.P4627338195442411981

namespace A199127

/-- `A020639(A008458(n))*A199094(n+1)` -/
def P4627338195442411981.Spec : Prop :=
  ∀ n, P4627338195442411981.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P16606660947611039658

`A020639(A008574(n))*A199094(n+1)`
-/

namespace A199127.P16606660947611039658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008574 n).toNat * A199094 (n + 1)

end

end A199127.P16606660947611039658

namespace A199127

/-- `A020639(A008574(n))*A199094(n+1)` -/
def P16606660947611039658.Spec : Prop :=
  ∀ n, P16606660947611039658.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P488779869915287674

`A020639(A103517(n))*A199094(n+1)`
-/

namespace A199127.P488779869915287674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A103517 n).toNat * A199094 (n + 1)

end

end A199127.P488779869915287674

namespace A199127

/-- `A020639(A103517(n))*A199094(n+1)` -/
def P488779869915287674.Spec : Prop :=
  ∀ n, P488779869915287674.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P11220155257761590733

`A000034(A000040(n+1))*A199094(n+1)`
-/

namespace A199127.P11220155257761590733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (A000040 (n + 1)).toNat * A199094 (n + 1)

end

end A199127.P11220155257761590733

namespace A199127

/-- `A000034(A000040(n+1))*A199094(n+1)` -/
def P11220155257761590733.Spec : Prop :=
  ∀ n, P11220155257761590733.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P14761566865637909482

`A000005(A008578(n+1))*A199094(n+1)`
-/

namespace A199127.P14761566865637909482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A008578 (n + 1)).toNat * A199094 (n + 1)

end

end A199127.P14761566865637909482

namespace A199127

/-- `A000005(A008578(n+1))*A199094(n+1)` -/
def P14761566865637909482.Spec : Prop :=
  ∀ n, P14761566865637909482.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P3584659420963479768

`A020639(A073659(n+1))*A199094(n+1)`
-/

namespace A199127.P3584659420963479768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A073659 (n + 1)).toNat * A199094 (n + 1)

end

end A199127.P3584659420963479768

namespace A199127

/-- `A020639(A073659(n+1))*A199094(n+1)` -/
def P3584659420963479768.Spec : Prop :=
  ∀ n, P3584659420963479768.a n = A199127 (n + 1)

end A199127

/-! ## A199127.P8067067631342204144

`A141056(A242332(n+1))*A199094(n+1)`
-/

namespace A199127.P8067067631342204144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141056 (A242332 (n + 1)).toNat * A199094 (n + 1)

end

end A199127.P8067067631342204144

namespace A199127

/-- `A141056(A242332(n+1))*A199094(n+1)` -/
def P8067067631342204144.Spec : Prop :=
  ∀ n, P8067067631342204144.a n = A199127 (n + 1)

end A199127

/-!
# A199128: Number of nX3 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199128, there is no canonical definition to state claims against.
-/

/-! ## A199128.P5141151200604887435

`A264955(n+1)/6`
-/

namespace A199128.P5141151200604887435
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A264955 (n + 1) : ℚ) / 6

end

end A199128.P5141151200604887435

/-! ## A199128.P4931990330706049508

`A199133(∑[n+2]+4)`
-/

namespace A199128.P4931990330706049508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A199128.P4931990330706049508

/-! ## A199128.P1765471421083158619

`A265170(A167614(n+1))`
-/

namespace A199128.P1765471421083158619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265170 (A167614 (n + 1)).toNat

end

end A199128.P1765471421083158619

/-! ## A199128.P5472431994911988016

`A255591(A264955(n+1))`
-/

namespace A199128.P5472431994911988016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255591 (A264955 (n + 1)).toNat

end

end A199128.P5472431994911988016

/-!
# A199129: Number of nX4 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199129, there is no canonical definition to state claims against.
-/

/-! ## A199129.P4459088772053421683

`A199133(A374004(n+1))`
-/

namespace A199129.P4459088772053421683
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (A374004 (n + 1)).toNat

end

end A199129.P4459088772053421683

/-! ## A199129.P535519474380334427

`A199133(A141214(n+1))`
-/

namespace A199129.P535519474380334427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (A141214 (n + 1)).toNat

end

end A199129.P535519474380334427

/-!
# A199130: Number of nX5 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199130, there is no canonical definition to state claims against.
-/

/-! ## A199130.P3605025090338024476

`A199133(A374005(n+1))`
-/

namespace A199130.P3605025090338024476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (A374005 (n + 1)).toNat

end

end A199130.P3605025090338024476

/-! ## A199130.P8337275774900139364

`A199133(Δ[A264443(n)])`
-/

namespace A199130.P8337275774900139364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (f1 (n + 1) - f1 n).toNat

end

end A199130.P8337275774900139364

/-!
# A199131: Number of nX6 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199131, there is no canonical definition to state claims against.
-/

/-! ## A199131.P1568370522874550279

`A199133(C(n+6, 2)+6)`
-/

namespace A199131.P1568370522874550279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (Nat.choose (n + 6) 2 + 6)

end

end A199131.P1568370522874550279

/-!
# A199132: Number of nX7 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199132, there is no canonical definition to state claims against.
-/

/-! ## A199132.P3768415338606340592

`A199133(C(n+8, 2)-n)`
-/

namespace A199132.P3768415338606340592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199133 (Nat.choose (n + 8) 2 - n)

end

end A199132.P3768415338606340592

/-!
# A199133: T(n,k)=Number of nXk 0..2 arrays with values 0..2 introduced in row major order, the number of instances of each value within one of each other, and no element equal to any horizontal or vertical neighbor.

The programs for A199133, there is no canonical definition to state claims against.
-/

/-! ## A199133.P3723148032945560976

`A199246(gcd((n+1)*(n+3)², (n+1)*Δ[n^3]))`
-/

namespace A199133.P3723148032945560976
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199246 (Int.gcd ((n + 1) * (n + 3) ^ 2 : ℤ) ((n + 1 : ℤ) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ))))

end

end A199133.P3723148032945560976

/-! ## A199133.P6985723921830809215

`A090106(A199246(n+1))`
-/

namespace A199133.P6985723921830809215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090106 (A199246 (n + 1)).toNat

end

end A199133.P6985723921830809215

/-! ## A199133.P18277372331597207602

`A006577(2^A199246(n+1))`
-/

namespace A199133.P18277372331597207602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006577 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A199246 (n + 1) : ℤ))).toNat

end

end A199133.P18277372331597207602

/-! ## A199133.P14359458415493105790

`A023416(2^A199246(n+1))`
-/

namespace A199133.P14359458415493105790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023416 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A199246 (n + 1) : ℤ))).toNat

end

end A199133.P14359458415493105790

/-!
# A199134: Indices of Greedy Queens (see A065188) below main diagonal.

The programs for A199134, there is no canonical definition to state claims against.
-/

/-! ## A199134.P17721237324619120883

`A275893(n)+1`
-/

namespace A199134.P17721237324619120883
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275893 n + 1

end

end A199134.P17721237324619120883

/-! ## A199134.P1267509005505631480

`comp[A275894(n)]+1`
-/

namespace A199134.P1267509005505631480
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275894 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A199134.P1267509005505631480

/-! ## A199134.P9379921823440716998

`A275889(n)+a(n-1)` with `a(0)=4`
-/

namespace A199134.P9379921823440716998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  A275889 n + a (n - 1)

end

end A199134.P9379921823440716998

/-! ## A199134.P16281105387849643776

`n-(A023443(n)-A275893(n))`
-/

namespace A199134.P16281105387849643776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A023443 n - A275893 n)

end

end A199134.P16281105387849643776

/-! ## A199134.P15104525304037681559

`A003842(n)-(A003849(n)-A275893(n))`
-/

namespace A199134.P15104525304037681559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003842 n - (A003849 n - A275893 n)

end

end A199134.P15104525304037681559

/-! ## A199134.P2098398240929319810

`A065189(A294428(n+1))`
-/

namespace A199134.P2098398240929319810
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065189 (A294428 (n + 1)).toNat

end

end A199134.P2098398240929319810

/-! ## A199134.P10469242455403485409

`A275896(A294428(n+1)-1)+1`
-/

namespace A199134.P10469242455403485409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275896 (A294428 (n + 1) - 1).toNat + 1

end

end A199134.P10469242455403485409

/-! ## A199134.P174424947055284038

`A020725(A275893(n))`
-/

namespace A199134.P174424947055284038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A275893 n).toNat

end

end A199134.P174424947055284038

/-! ## A199134.P8871436362652445555

`lt[A275895(n), n]+1`
-/

namespace A199134.P8871436362652445555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275895 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A199134.P8871436362652445555

/-! ## A199134.P13327695885957584622

`lt[A065185(n+2), 0]+2`
-/

namespace A199134.P13327695885957584622
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065185 (n + 2)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 2

end

end A199134.P13327695885957584622

/-!
# A199135: Number of realizable assembly words with n rigid vertices.

The programs for A199135, there is no canonical definition to state claims against.
-/

/-! ## A199135.P7396133070413916094

`A052382(A127128(n+1))+A001318(n)`
-/

namespace A199135.P7396133070413916094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (A127128 (n + 1)).toNat + A001318 n

end

end A199135.P7396133070413916094

/-!
# A199136: Number of irreducible assembly words with n rigid vertices.

The programs for A199136, there is no canonical definition to state claims against.
-/

/-! ## A199136.P6707271966675245248

`A364062(∑[4*n]+1)`
-/

namespace A199136.P6707271966675245248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A364062 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199136.P6707271966675245248

/-!
# A199137: G.f. satisfies: A(x) = exp( Sum_{n>=1} C(2*n,n)/2 * A(x^n) * x^n/n ).

The programs for A199137, there is no canonical definition to state claims against.
-/

/-! ## A199137.P13219863856499217611

`A339843(n)+A055641(A042482(n))`
-/

namespace A199137.P13219863856499217611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339843 n + A055641 (A042482 n).toNat

end

end A199137.P13219863856499217611

/-! ## A199137.P16045167837586083376

`A215020(A215037(n))+A081696(n)`
-/

namespace A199137.P16045167837586083376
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215020 (A215037 n).toNat + A081696 n

end

end A199137.P16045167837586083376

/-! ## A199137.P11528720186997263185

`A339843(n)+A182581(A002294(n))`
-/

namespace A199137.P11528720186997263185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339843 n + A182581 (A002294 n).toNat

end

end A199137.P11528720186997263185

/-!
# A199138: Number of prime assembly words with n rigid vertices.

The programs for A199138, there is no canonical definition to state claims against.
-/

/-! ## A199138.P15900451611444748512

`A004273(A138212(n))`
-/

namespace A199138.P15900451611444748512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A138212 n).toNat

end

end A199138.P15900451611444748512

/-! ## A199138.P16646129179784355689

`A005408(A138212(n)-1)`
-/

namespace A199138.P16646129179784355689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A138212 n - 1).toNat

end

end A199138.P16646129179784355689

/-!
# A199139: Number of assembly graphs with n rigid vertices and assembly number 2.

The programs for A199139, there is no canonical definition to state claims against.
-/

/-! ## A199139.P13212268238028148111

`round(A001921(n)/166)`
-/

namespace A199139.P13212268238028148111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A001921 n : ℚ) / 166)

end

end A199139.P13212268238028148111

/-!
# A199140: Number of assembly graphs with n rigid vertices and no crossings.

The programs for A199140, there is no canonical definition to state claims against.
-/

/-! ## A199140.P292103811927956822

`A368095(2*(n+1))+A005669(A050033(n+1))`
-/

namespace A199140.P292103811927956822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368095 (2 * (n + 1)) + A005669 (A050033 (n + 1)).toNat

end

end A199140.P292103811927956822

/-!
# A199141: Number of n X n 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199141, there is no canonical definition to state claims against.
-/

/-! ## A199141.P16142825007656931567

`A199149(∑[4*n]+1)`
-/

namespace A199141.P16142825007656931567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199141.P16142825007656931567

/-!
# A199142: Number of n X 1 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199142, the canonical program `A199142.P7959540127299029398` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A199142 has offset 1).

The definition of A199142 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 280 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A199142.P12290066433435499027

`ogf((x-2x^2-2x^3+3x^4+x^5)/(1-3x-x^2+7x^3-x^4-3x^5))`
-/

namespace A199142.P12290066433435499027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, -2, -2, 3, 1] [1, -3, -1, 7, -1, -3] n

end

end A199142.P12290066433435499027

namespace A199142

/-- `ogf((x-2x^2-2x^3+3x^4+x^5)/(1-3x-x^2+7x^3-x^4-3x^5))` -/
def P12290066433435499027.Spec : Prop :=
  ∀ n, P12290066433435499027.a n = A199142 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12290066433435499027.correct : P12290066433435499027.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A199142, Nat.add_sub_cancel, A199142.P12290066433435499027.a, A199142.P7959540127299029398.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A199142

/-! ## A199142.P7959540127299029398

`3*a(n-1)+a(n-2)-7*a(n-3)+a(n-4)+3*a(n-5)` with `a(0)=0, a(1)=1, a(2)=1, a(3)=2, a(4)=3, a(5)=6`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A199142

/-- `3*a(n-1)+a(n-2)-7*a(n-3)+a(n-4)+3*a(n-5)` -/
def P7959540127299029398.Spec : Prop :=
  ∀ n, P7959540127299029398.a n = A199142 (n + 1)

theorem P7959540127299029398.correct : P7959540127299029398.Spec := by
  intro n
  simp only [A199142, Nat.add_sub_cancel]

end A199142

/-! ## A199142.P7526711441578360614

`A199149(∑[n]+1)`
-/

namespace A199142.P7526711441578360614
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199142.P7526711441578360614

namespace A199142

/-- `A199149(∑[n]+1)` -/
def P7526711441578360614.Spec : Prop :=
  ∀ n, P7526711441578360614.a n = A199142 (n + 1)

end A199142

/-! ## A199142.P13694504435074569573

`A241349(∑[n]+1)`
-/

namespace A199142.P13694504435074569573
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241349 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199142.P13694504435074569573

namespace A199142

/-- `A241349(∑[n]+1)` -/
def P13694504435074569573.Spec : Prop :=
  ∀ n, P13694504435074569573.a n = A199142 (n + 1)

end A199142

/-!
# A199143: Number of nX2 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199143, there is no canonical definition to state claims against.
-/

/-! ## A199143.P11737177102898517181

`A199149(∑[n+1]+2)`
-/

namespace A199143.P11737177102898517181
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A199143.P11737177102898517181

/-! ## A199143.P4335682801510030507

`record[root(A199149(n+2), A059268(n))]`
-/

namespace A199143.P4335682801510030507
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A199149 (n + 2) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199143.P4335682801510030507

/-! ## A199143.P1876390459278392934

`record[gcd(A159854(n), A199149(n+1))]`
-/

namespace A199143.P1876390459278392934
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A159854 n) (A199149 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199143.P1876390459278392934

/-! ## A199143.P6242003196806825157

`record[gcd(A055137(n), A199149(n+4))]`
-/

namespace A199143.P6242003196806825157
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A055137 n) (A199149 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199143.P6242003196806825157

/-!
# A199144: Number of n X 3 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199144, there is no canonical definition to state claims against.
-/

/-! ## A199144.P11313535825128399266

`A199149(∑[n+2]+4)`
-/

namespace A199144.P11313535825128399266
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A199144.P11313535825128399266

/-! ## A199144.P6321121674085202710

`record[gcd(A199149(n+1), A303913(n))]`
-/

namespace A199144.P6321121674085202710
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A199149 (n + 1)) (A303913 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199144.P6321121674085202710

/-!
# A199145: Number of nX4 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199145, there is no canonical definition to state claims against.
-/

/-! ## A199145.P13860334172469684031

`A199149(A374004(n+1))`
-/

namespace A199145.P13860334172469684031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (A374004 (n + 1)).toNat

end

end A199145.P13860334172469684031

/-! ## A199145.P3383909727843418455

`A199149(A141214(n+1))`
-/

namespace A199145.P3383909727843418455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (A141214 (n + 1)).toNat

end

end A199145.P3383909727843418455

/-!
# A199146: Number of nX5 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199146, there is no canonical definition to state claims against.
-/

/-! ## A199146.P2860007326227967159

`A199149(A374005(n+1))`
-/

namespace A199146.P2860007326227967159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (A374005 (n + 1)).toNat

end

end A199146.P2860007326227967159

/-!
# A199147: Number of nX6 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199147, there is no canonical definition to state claims against.
-/

/-! ## A199147.P4308849925463327940

`A199149(A374007(n+1))`
-/

namespace A199147.P4308849925463327940
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (A374007 (n + 1)).toNat

end

end A199147.P4308849925463327940

/-!
# A199148: Number of nX7 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199148, there is no canonical definition to state claims against.
-/

/-! ## A199148.P12880536272555030200

`A199149(A374008(n+1))`
-/

namespace A199148.P12880536272555030200
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199149 (A374008 (n + 1)).toNat

end

end A199148.P12880536272555030200

/-!
# A199149: T(n,k)=Number of nXk 0..3 arrays with values 0..3 introduced in row major order and each element equal to one or two horizontal and vertical neighbors.

The programs for A199149, there is no canonical definition to state claims against.
-/

/-! ## A199149.P16024669658025196481

`A198669(n+1)-A185033(A185036(n))`
-/

namespace A199149.P16024669658025196481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198669 (n + 1) - A185033 (A185036 n).toNat

end

end A199149.P16024669658025196481

/-! ## A199149.P1527459212683529583

`A198669(n+1)-A185033(A185236(n))`
-/

namespace A199149.P1527459212683529583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198669 (n + 1) - A185033 (A185236 n).toNat

end

end A199149.P1527459212683529583

/-! ## A199149.P11518381259530436655

`A198669(n+1)-A008687(A090318(n+1))`
-/

namespace A199149.P11518381259530436655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198669 (n + 1) - A008687 (A090318 (n + 1)).toNat

end

end A199149.P11518381259530436655

/-! ## A199149.P15686064171854960560

`A198669(n+1)-A285007(A284997(n+1))`
-/

namespace A199149.P15686064171854960560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198669 (n + 1) - A285007 (A284997 (n + 1)).toNat

end

end A199149.P15686064171854960560

/-!
# A199163: E.g.f.: Product_{n>=1} 1/(1 - x^n/n!)^(2^n).

The programs for A199163, there is no canonical definition to state claims against.
-/

/-! ## A199163.P16872461941639247929

`A049692(A018927(n+1)+1)-A220800(n+1)`
-/

namespace A199163.P16872461941639247929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049692 (A018927 (n + 1) + 1).toNat - A220800 (n + 1)

end

end A199163.P16872461941639247929

/-!
# A199164: G.f.: exp( Sum_{n>=1} (x^n/n) / [Sum_{k=0..n} C(n,k)^2*(-x)^k] ).

The programs for A199164, there is no canonical definition to state claims against.
-/

/-! ## A199164.P9862524989785017643

`floor((A233583(n!+1)+n)/ϕ)`
-/

namespace A199164.P9862524989785017643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A233583 (Nat.factorial n + 1) + (n : ℤ) : ℝ) / Real.goldenRatio⌋

end

end A199164.P9862524989785017643

/-! ## A199164.P16726699850780304338

`n*a(n-1)-A064514(a(n-1))` with `a(0)=1`
-/

namespace A199164.P16726699850780304338
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) - A064514 (a (n - 1)).toNat

end

end A199164.P16726699850780304338

/-! ## A199164.P119024757841781022

`n*a(n-1)-A196055(a(n-1))` with `a(0)=1`
-/

namespace A199164.P119024757841781022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * a (n - 1) - A196055 (a (n - 1)).toNat

end

end A199164.P119024757841781022

/-!
# A199166: Smallest number with all identical digits having n prime factors with multiplicity.

The programs for A199166, there is no canonical definition to state claims against.
-/

/-! ## A199166.P12575243918624563157

`A055035(ceil(10^n/9)+3)`
-/

namespace A199166.P12575243918624563157
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055035 (⌈(10 ^ n : ℚ) / 9⌉ + 3).toNat

end

end A199166.P12575243918624563157

/-!
# A199168: Numbers whose digits are a permutation of (0,...,m) for some m.

The programs for A199168, there is no canonical definition to state claims against.
-/

/-! ## A199168.P17805252221535705976

`∩[A215014(n+1), A107411(n)]`
-/

namespace A199168.P17805252221535705976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215014 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107411 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P17805252221535705976

/-! ## A199168.P16812963304397729858

`∩[A215014(n+1), A394775(n+1)]`
-/

namespace A199168.P16812963304397729858
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215014 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P16812963304397729858

/-! ## A199168.P4278503839897660477

`∩[A376300(n+1), A107411(n)]`
-/

namespace A199168.P4278503839897660477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107411 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P4278503839897660477

/-! ## A199168.P15487577646161400664

`∩[A376300(n+1), A394775(n+1)]`
-/

namespace A199168.P15487577646161400664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P15487577646161400664

/-! ## A199168.P3359703116557941326

`∩[A215014(n+1), A305701(n+1)]`
-/

namespace A199168.P3359703116557941326
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215014 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305701 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P3359703116557941326

/-! ## A199168.P1748738930574428158

`∩[A305701(n+1), A376300(n+1)]`
-/

namespace A199168.P1748738930574428158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305701 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P1748738930574428158

/-! ## A199168.P1788968458426097314

`∩[A043489(n+1), A215014(n+1)]`
-/

namespace A199168.P1788968458426097314
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043489 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P1788968458426097314

/-! ## A199168.P14686723633765680295

`∩[A043489(n+1), A394775(n+1)]`
-/

namespace A199168.P14686723633765680295
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043489 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A394775 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P14686723633765680295

/-! ## A199168.P4725814068780868943

`∩[A011540(n+1), A215014(n+1)]`
-/

namespace A199168.P4725814068780868943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011540 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215014 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P4725814068780868943

/-! ## A199168.P7984827957622161829

`∩[A010784(n+1), A305701(n+1)]`
-/

namespace A199168.P7984827957622161829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010784 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305701 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199168.P7984827957622161829

/-!
# A199190: Least integer having a larger digital sum than the previous term and such that 10^(n-1) + a(n) is a prime.

The programs for A199190, there is no canonical definition to state claims against.
-/

/-! ## A199190.P13460997375600058955

`A199124(n+1)-10^n`
-/

namespace A199190.P13460997375600058955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199124 (n + 1) - (10 ^ n : ℤ)

end

end A199190.P13460997375600058955

/-!
# A199191: Numbers k such that 3^(2k-3) + 3^(k-1) + 1 is prime.

The programs for A199191, there is no canonical definition to state claims against.
-/

/-! ## A199191.P2724153018810675859

`A176008(n+1)+1`
-/

namespace A199191.P2724153018810675859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176008 (n + 1) + 1

end

end A199191.P2724153018810675859

/-! ## A199191.P1668633903014790632

`A020725(A176008(n+1))`
-/

namespace A199191.P1668633903014790632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (A176008 (n + 1)).toNat

end

end A199191.P1668633903014790632

/-!
# A199192: Primes of the form 3^(2n-3)+3^(n-1)+1.

The programs for A199192, there is no canonical definition to state claims against.
-/

/-! ## A199192.P5718192698911648904

`A198410(A199191(n+1))`
-/

namespace A199192.P5718192698911648904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198410 (A199191 (n + 1)).toNat

end

end A199192.P5718192698911648904

/-! ## A199192.P10590858535692017602

`∩[A239710(n+1), A154105(n)]`
-/

namespace A199192.P10590858535692017602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239710 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A154105 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A199192.P10590858535692017602

/-!
# A199193: Number of n X n 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199193, there is no canonical definition to state claims against.
-/

/-! ## A199193.P9668354472681684148

`A199201(∑[4*n]+1)`
-/

namespace A199193.P9668354472681684148
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199193.P9668354472681684148

/-!
# A199194: Number of nX1 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199194, there is no canonical definition to state claims against.
-/

/-! ## A199194.P7620328040085017306

`A199256(1+∑[n])`
-/

namespace A199194.P7620328040085017306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199256 (1 + ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199194.P7620328040085017306

/-! ## A199194.P15715229980927320169

`A199201(∑[n]+1)`
-/

namespace A199194.P15715229980927320169
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A199194.P15715229980927320169

/-!
# A199195: Number of nX2 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199195, there is no canonical definition to state claims against.
-/

/-! ## A199195.P15758808901252514649

`A199201(∑[dr(n)+2])`
-/

namespace A199195.P15758808901252514649
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (n : ℤ) + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199195.P15758808901252514649

/-! ## A199195.P10641658404397552479

`A199201(∑[n+2])`
-/

namespace A199195.P10641658404397552479
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A199195.P10641658404397552479

/-!
# A199196: Number of nX3 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199196, there is no canonical definition to state claims against.
-/

/-! ## A199196.P7054427563222475262

`A199201(∑[n+2]+4)`
-/

namespace A199196.P7054427563222475262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A199196.P7054427563222475262

/-! ## A199196.P6384818346635291855

`record[A010054(n)*A199201(n+3)]`
-/

namespace A199196.P6384818346635291855
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A199201 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199196.P6384818346635291855

/-! ## A199196.P17850865976335771293

`record[gcd(A199201(n+5), A199220(n+1))]`
-/

namespace A199196.P17850865976335771293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A199201 (n + 5)) (A199220 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A199196.P17850865976335771293

/-!
# A199197: Number of nX4 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199197, there is no canonical definition to state claims against.
-/

/-! ## A199197.P12274526849083205442

`A199201(C(n+5, 2)-n)`
-/

namespace A199197.P12274526849083205442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (Nat.choose (n + 5) 2 - n)

end

end A199197.P12274526849083205442

/-!
# A199198: Number of nX5 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199198, there is no canonical definition to state claims against.
-/

/-! ## A199198.P1682626195649079153

`A199201(eq[5, col(n)+1]+1)`
-/

namespace A199198.P1682626195649079153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1)

end

end A199198.P1682626195649079153

/-!
# A199199: Number of nX6 0..3 arrays with values 0..3 introduced in row major order, the number of instances of each value within one of each other, and every element equal to zero or two horizontal or vertical neighbors.

The programs for A199199, there is no canonical definition to state claims against.
-/

/-! ## A199199.P10424183800954179923

`A199201(A374007(n+1))`
-/

namespace A199199.P10424183800954179923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199201 (A374007 (n + 1)).toNat

end

end A199199.P10424183800954179923

