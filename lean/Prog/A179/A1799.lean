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
import Seq.B000.C013
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C016
import Seq.B000.C017
import Seq.B000.C018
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
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B000.C052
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
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C000
import Seq.B006.C001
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A179900: Triangle T(n,k) read by rows: coefficient of [x^k] of the polynomial p_n(x)=(5-x)*p_{n-1}(x)-p_{n-2}(x), p_0=1, p_1=5-x.

The programs for A179900, the canonical program `A179900.P2695993604867188186` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179900 has offset 0).

The definition of A179900 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179900.P2695993604867188186

`5*T(n-1,k)-T(n-1,k-1)-T(n-2,k)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179900

/-- `5*T(n-1,k)-T(n-1,k-1)-T(n-2,k)` -/
def P2695993604867188186.Spec : Prop :=
  ∀ n, P2695993604867188186.a n = A179900 n

theorem P2695993604867188186.correct : P2695993604867188186.Spec := by
  intro n
  simp only [A179900]

end A179900

/-! ## A179900.P12465429339736865226

`Δ[A010751(n)]*A123967(n)`
-/

namespace A179900.P12465429339736865226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010751 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A123967 n

end

end A179900.P12465429339736865226

namespace A179900

/-- `Δ[A010751(n)]*A123967(n)` -/
def P12465429339736865226.Spec : Prop :=
  ∀ n, P12465429339736865226.a n = A179900 n

end A179900

/-! ## A179900.P18132934384262368623

`abs(A123967(n))*A033999(A002262(n))`
-/

namespace A179900.P18132934384262368623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A123967 n| * A033999 (A002262 n).toNat

end

end A179900.P18132934384262368623

namespace A179900

/-- `abs(A123967(n))*A033999(A002262(n))` -/
def P18132934384262368623.Spec : Prop :=
  ∀ n, P18132934384262368623.a n = A179900 n

end A179900

/-! ## A179900.P5404719596146839088

`A009531(A158405(1+n))*A207824(n)`
-/

namespace A179900.P5404719596146839088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (A158405 (1 + n)).toNat * A207824 n

end

end A179900.P5404719596146839088

namespace A179900

/-- `A009531(A158405(1+n))*A207824(n)` -/
def P5404719596146839088.Spec : Prop :=
  ∀ n, P5404719596146839088.a n = A179900 n

end A179900

/-! ## A179900.P12546588955513907850

`A123967(n)/A124037(n)*A126126(n)`
-/

namespace A179900.P12546588955513907850
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123967 n : ℚ) / (A124037 n : ℚ) * (A126126 n : ℚ)

end

end A179900.P12546588955513907850

namespace A179900

/-- `A123967(n)/A124037(n)*A126126(n)` -/
def P12546588955513907850.Spec : Prop :=
  ∀ n, P12546588955513907850.a n = (A179900 n : ℚ)

end A179900

/-! ## A179900.P513322046439989090

`A123967(n)/A124029(n)*A159764(n)`
-/

namespace A179900.P513322046439989090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123967 n : ℚ) / (A124029 n : ℚ) * (A159764 n : ℚ)

end

end A179900.P513322046439989090

namespace A179900

/-- `A123967(n)/A124029(n)*A159764(n)` -/
def P513322046439989090.Spec : Prop :=
  ∀ n, P513322046439989090.a n = (A179900 n : ℚ)

end A179900

/-! ## A179900.P10201070922060321194

`A123967(n)/A033999(A048147(n))`
-/

namespace A179900.P10201070922060321194
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123967 n : ℚ) / (A033999 (A048147 n).toNat : ℚ)

end

end A179900.P10201070922060321194

namespace A179900

/-- `A123967(n)/A033999(A048147(n))` -/
def P10201070922060321194.Spec : Prop :=
  ∀ n, P10201070922060321194.a n = (A179900 n : ℚ)

end A179900

/-! ## A179900.P10573900266094622636

`A097807(2*(row(n)+1)*(row(n)+1))*A123967(n)`
-/

namespace A179900.P10573900266094622636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097807 (2 * (SequenceMachineLib.triRow n + 1) * (SequenceMachineLib.triRow n + 1)) * A123967 n

end

end A179900.P10573900266094622636

namespace A179900

/-- `A097807(2*(row(n)+1)*(row(n)+1))*A123967(n)` -/
def P10573900266094622636.Spec : Prop :=
  ∀ n, P10573900266094622636.a n = A179900 n

end A179900

/-! ## A179900.P357057845102519480

`A123967(n)*A124029(n)/A159764(n)`
-/

namespace A179900.P357057845102519480
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123967 n * A124029 n : ℚ) / (A159764 n : ℚ)

end

end A179900.P357057845102519480

namespace A179900

/-- `A123967(n)*A124029(n)/A159764(n)` -/
def P357057845102519480.Spec : Prop :=
  ∀ n, P357057845102519480.a n = (A179900 n : ℚ)

end A179900

/-! ## A179900.P8445016471427346073

`A021010(A057944(n))*A123967(n)`
-/

namespace A179900.P8445016471427346073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A021010 (A057944 n).toNat * A123967 n

end

end A179900.P8445016471427346073

namespace A179900

/-- `A021010(A057944(n))*A123967(n)` -/
def P8445016471427346073.Spec : Prop :=
  ∀ n, P8445016471427346073.a n = A179900 n

end A179900

/-!
# A179901: Triangle read by rows, antidiagonals of an array generated from (1, r, r, r, ...) convolved with (1, 0, r, r, r, ...).

The programs for A179901, there is no canonical definition to state claims against.
-/

/-! ## A179901.P5622568941361108279

`A276581(A151552(A088617(n)²))`
-/

namespace A179901.P5622568941361108279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276581 (A151552 (A088617 n ^ 2).toNat).toNat

end

end A179901.P5622568941361108279

/-! ## A179901.P2264102736531435100

`A088519(A274390(n)+A271439(n))`
-/

namespace A179901.P2264102736531435100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088519 (A274390 n + A271439 n).toNat

end

end A179901.P2264102736531435100

/-! ## A179901.P15639178981812396485

`A137921(A253572(n+1)^A077028(n))`
-/

namespace A179901.P15639178981812396485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137921 (SequenceMachineLib.roundAway ((A253572 (n + 1) : ℚ) ^ (A077028 n : ℤ))).toNat

end

end A179901.P15639178981812396485

/-! ## A179901.P4368462460581875981

`A152724(lcm(A019538(n+1), A249027(n+1)))`
-/

namespace A179901.P4368462460581875981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152724 (Int.lcm (A019538 (n + 1)) (A249027 (n + 1)))

end

end A179901.P4368462460581875981

/-! ## A179901.P12496805503109235661

`A209082(A181853(n))`
-/

namespace A179901.P12496805503109235661
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209082 (A181853 n).toNat

end

end A179901.P12496805503109235661

/-!
# A179902: Row sums of triangle A179901.

The programs for A179902, the canonical program `A179902.P2609499465398479809` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179902 has offset 1).

The definition of A179902 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179902.P4505988975626056427

`ogf((1-3x+5x^2-4x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`
-/

namespace A179902.P4505988975626056427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 5, -4, 3] [1, -5, 10, -10, 5, -1] n

end

end A179902.P4505988975626056427

namespace A179902

/-- `ogf((1-3x+5x^2-4x^3+3x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P4505988975626056427.Spec : Prop :=
  ∀ n, P4505988975626056427.a n = A179902 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P4505988975626056427.correct : P4505988975626056427.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179902, Nat.add_sub_cancel, A179902.P4505988975626056427.a, A179902.P2609499465398479809.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A179902

/-! ## A179902.P11347042144427687193

`(n+1)*((n+1)*((n-7)*(n+1)+35)-52)/12+3`
-/

namespace A179902.P11347042144427687193
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * ((n + 1 : ℤ) * (((n : ℤ) - 7) * (n + 1 : ℤ) + 35) - 52) : ℚ) / 12 + 3

end

end A179902.P11347042144427687193

namespace A179902

/-- `(n+1)*((n+1)*((n-7)*(n+1)+35)-52)/12+3` -/
def P11347042144427687193.Spec : Prop :=
  ∀ n, P11347042144427687193.a n = (A179902 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P11347042144427687193.correct : P11347042144427687193.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A179902, Nat.add_sub_cancel, A179902.P11347042144427687193.a, A179902.P2609499465398479809.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A179902, Nat.add_sub_cancel, A179902.P11347042144427687193.a, A179902.P2609499465398479809.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A179902

/-! ## A179902.P2609499465398479809

`5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` with `a(0)=1, a(1)=2, a(2)=5, a(3)=11, a(4)=23`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179902

/-- `5*a(n-1)-10*a(n-2)+10*a(n-3)-5*a(n-4)+a(n-5)` -/
def P2609499465398479809.Spec : Prop :=
  ∀ n, P2609499465398479809.a n = A179902 (n + 1)

theorem P2609499465398479809.correct : P2609499465398479809.Spec := by
  intro n
  simp only [A179902, Nat.add_sub_cancel]

end A179902

/-! ## A179902.P14055540079377661197

`∑{#}[4, (col(#)+1)*C(n, #)]`
-/

namespace A179902.P14055540079377661197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (SequenceMachineLib.triCol k + 1) * Nat.choose n k

end

end A179902.P14055540079377661197

namespace A179902

/-- `∑{#}[4, (col(#)+1)*C(n, #)]` -/
def P14055540079377661197.Spec : Prop :=
  ∀ n, (P14055540079377661197.a n : ℤ) = A179902 (n + 1)

end A179902

/-! ## A179902.P8889111934225786685

`∑[∑[n]]+1+2*C(n, 4)`
-/

namespace A179902.P8889111934225786685
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1 + 2 * Nat.choose n 4

end

end A179902.P8889111934225786685

namespace A179902

/-- `∑[∑[n]]+1+2*C(n, 4)` -/
def P8889111934225786685.Spec : Prop :=
  ∀ n, (P8889111934225786685.a n : ℤ) = A179902 (n + 1)

end A179902

/-! ## A179902.P15473278420999352652

`(n-1)/2*C(n, 3)+n*(n-1)+n+1`
-/

namespace A179902.P15473278420999352652
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 : ℚ) / 2 * (Nat.choose n 3 : ℚ) + ((n : ℤ) * ((n : ℤ) - 1) : ℚ) + (n + 1 : ℚ)

end

end A179902.P15473278420999352652

namespace A179902

/-- `(n-1)/2*C(n, 3)+n*(n-1)+n+1` -/
def P15473278420999352652.Spec : Prop :=
  ∀ n, P15473278420999352652.a n = (A179902 (n + 1) : ℚ)

end A179902

/-!
# A179903: (1, 3, 5, 7, 9, ...) convolved with (1, 0, 3, 5, 7, 9, ...).

The programs for A179903, the canonical program `A179903.P14574370704978067575` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179903 has offset 0).

The definition of A179903 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179903.P16127752503284589754

`ogf((1-x+2x^2+3x^3-x^4)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A179903.P16127752503284589754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, 2, 3, -1] [1, -4, 6, -4, 1] n

end

end A179903.P16127752503284589754

namespace A179903

/-- `ogf((1-x+2x^2+3x^3-x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P16127752503284589754.Spec : Prop :=
  ∀ n, P16127752503284589754.a n = A179903 n

/-- Found by the tactic `generating_function`. -/
theorem P16127752503284589754.correct : P16127752503284589754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179903, Nat.add_sub_cancel, A179903.P16127752503284589754.a, A179903.P14574370704978067575.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179903

/-! ## A179903.P14574370704978067575

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=8, a(3)=21, a(4)=46`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179903

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P14574370704978067575.Spec : Prop :=
  ∀ n, P14574370704978067575.a n = A179903 n

theorem P14574370704978067575.correct : P14574370704978067575.Spec := by
  intro n
  simp only [A179903]

end A179903

/-! ## A179903.P17148540482365019294

`∑[record[lcm(n, xor(n, -2))+1]]`
-/

namespace A179903.P17148540482365019294
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n : ℤ) (Int.xor (n : ℤ) (-2)) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179903.P17148540482365019294

namespace A179903

/-- `∑[record[lcm(n, xor(n, -2))+1]]` -/
def P17148540482365019294.Spec : Prop :=
  ∀ n, (P17148540482365019294.a n : ℤ) = A179903 n

end A179903

/-! ## A179903.P12261566636311712203

`∑[4*C(n, 2)+char[1]+1]`
-/

namespace A179903.P12261566636311712203
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * Nat.choose n 2 + ((if ∃ j, f2 j = n then 1 else 0) + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179903.P12261566636311712203

namespace A179903

/-- `∑[4*C(n, 2)+char[1]+1]` -/
def P12261566636311712203.Spec : Prop :=
  ∀ n, (P12261566636311712203.a n : ℤ) = A179903 n

end A179903

/-! ## A179903.P2650206712554464102

`∑[1+comp[2*n+3]*n]`
-/

namespace A179903.P2650206712554464102
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179903.P2650206712554464102

namespace A179903

/-- `∑[1+comp[2*n+3]*n]` -/
def P2650206712554464102.Spec : Prop :=
  ∀ n, (P2650206712554464102.a n : ℤ) = A179903 n

end A179903

/-! ## A179903.P1984360270258247941

`∑[∑[a(n-1)+4]]` with `a(0)=1, a(1)=1, a(2)=3, a(3)=8`
-/

namespace A179903.P1984360270258247941
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 3, 8] fun n f2 =>
  f2 (n - 1) + 4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179903.P1984360270258247941

namespace A179903

/-- `∑[∑[a(n-1)+4]]` -/
def P1984360270258247941.Spec : Prop :=
  ∀ n, (P1984360270258247941.a n : ℤ) = A179903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1984360270258247941.correct : P1984360270258247941.Spec := by
  sequence_tactic Tactics.keepers_merged [A179903] [A179903.P1984360270258247941.f2, A179903.P1984360270258247941.f1, A179903.P1984360270258247941.a, A179903.P14574370704978067575.a] []

end A179903

/-! ## A179903.P10040970627448825293

`a(n-1)+n²+(1-n)²` with `a(0)=1, a(1)=3`
-/

namespace A179903.P10040970627448825293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (n ^ 2 : ℤ) + (1 - (n : ℤ)) ^ 2

end

end A179903.P10040970627448825293

namespace A179903

/-- `a(n-1)+n²+(1-n)²` -/
def P10040970627448825293.Spec : Prop :=
  ∀ n, P10040970627448825293.a n = A179903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10040970627448825293.correct : P10040970627448825293.Spec := by
  sequence_tactic Tactics.keepers_merged [A179903] [A179903.P10040970627448825293.a, A179903.P14574370704978067575.a] []

end A179903

/-! ## A179903.P3035843585218038263

`C(2*n, 2)-(n-1-a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A179903.P3035843585218038263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  (Nat.choose (2 * n) 2 : ℤ) - ((n : ℤ) - 1 - a (n - 1))

end

end A179903.P3035843585218038263

namespace A179903

/-- `C(2*n, 2)-(n-1-a(n-1))` -/
def P3035843585218038263.Spec : Prop :=
  ∀ n, P3035843585218038263.a n = A179903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P3035843585218038263.correct : P3035843585218038263.Spec := by
  sequence_tactic Tactics.keepers_merged [A179903] [A179903.P3035843585218038263.a, A179903.P14574370704978067575.a] []

end A179903

/-! ## A179903.P15536670472471395673

`∑[n*A004275(n)]+n+1`
-/

namespace A179903.P15536670472471395673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A004275 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ) + 1

end

end A179903.P15536670472471395673

namespace A179903

/-- `∑[n*A004275(n)]+n+1` -/
def P15536670472471395673.Spec : Prop :=
  ∀ n, P15536670472471395673.a n = A179903 n

end A179903

/-! ## A179903.P10596562334572015292

`A001844(n-1)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A179903.P10596562334572015292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A001844 (n - 1) + a (n - 1)

end

end A179903.P10596562334572015292

namespace A179903

/-- `A001844(n-1)+a(n-1)` -/
def P10596562334572015292.Spec : Prop :=
  ∀ n, P10596562334572015292.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10596562334572015292.correct : P10596562334572015292.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P10596562334572015292.a, A179903.P14574370704978067575.a] [A001844, A001844.P5037395199076350534.a]

end A179903

/-! ## A179903.P4524809587847514374

`A099776(n-1)+a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A179903.P4524809587847514374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A099776 (n - 1) + a (n - 1)

end

end A179903.P4524809587847514374

namespace A179903

/-- `A099776(n-1)+a(n-1)` -/
def P4524809587847514374.Spec : Prop :=
  ∀ n, P4524809587847514374.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4524809587847514374.correct : P4524809587847514374.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P4524809587847514374.a, A179903.P14574370704978067575.a] [A099776, A099776.P2051460282799887681.a]

end A179903

/-! ## A179903.P4681866291245947005

`A040000(n)+A005900(n)`
-/

namespace A179903.P4681866291245947005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + A005900 n

end

end A179903.P4681866291245947005

namespace A179903

/-- `A040000(n)+A005900(n)` -/
def P4681866291245947005.Spec : Prop :=
  ∀ n, P4681866291245947005.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4681866291245947005.correct : P4681866291245947005.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P4681866291245947005.a, A179903.P14574370704978067575.a] [A005900, A005900.P11090799480023705185.a, A040000, A040000.P13981935369101830614.a]

end A179903

/-! ## A179903.P15017863592825516471

`A386480(n)+A037235(n)`
-/

namespace A179903.P15017863592825516471
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A386480 n + A037235 n

end

end A179903.P15017863592825516471

namespace A179903

/-- `A386480(n)+A037235(n)` -/
def P15017863592825516471.Spec : Prop :=
  ∀ n, P15017863592825516471.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15017863592825516471.correct : P15017863592825516471.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P15017863592825516471.a, A179903.P14574370704978067575.a] [A037235, A037235.P13056897289140002525.a, A386480, A386480.P13010790246014667856.a]

end A179903

/-! ## A179903.P16892909647835159015

`∑[A051890(n)]-A028310(n)`
-/

namespace A179903.P16892909647835159015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051890 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A028310 n

end

end A179903.P16892909647835159015

namespace A179903

/-- `∑[A051890(n)]-A028310(n)` -/
def P16892909647835159015.Spec : Prop :=
  ∀ n, P16892909647835159015.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16892909647835159015.correct : P16892909647835159015.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P16892909647835159015.f1, A179903.P16892909647835159015.a, A179903.P14574370704978067575.a] [A028310, A028310.P18130301328277559831.a, A051890, A051890.P17202989188408252135.a]

end A179903

/-! ## A179903.P14716141452303457783

`A146298(n)+A003682(n+1)`
-/

namespace A179903.P14716141452303457783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146298 n + A003682 (n + 1)

end

end A179903.P14716141452303457783

namespace A179903

/-- `A146298(n)+A003682(n+1)` -/
def P14716141452303457783.Spec : Prop :=
  ∀ n, P14716141452303457783.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14716141452303457783.correct : P14716141452303457783.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P14716141452303457783.a, A179903.P14574370704978067575.a] [A003682, A003682.P8992013216299356380.a, A146298, A146298.P11485159301145568755.a, A000292, A000292.P18322089543142633594.a, A000578, A000578.P12162961755414704816.a]

end A179903

/-! ## A179903.P4161351473022250213

`A005900(n)+2-A000007(n)`
-/

namespace A179903.P4161351473022250213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005900 n + (2 - A000007 n)

end

end A179903.P4161351473022250213

namespace A179903

/-- `A005900(n)+2-A000007(n)` -/
def P4161351473022250213.Spec : Prop :=
  ∀ n, P4161351473022250213.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4161351473022250213.correct : P4161351473022250213.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P4161351473022250213.a, A179903.P14574370704978067575.a] [A000007, A000007.P6599383543502402472.a, A005900, A005900.P11090799480023705185.a]

end A179903

/-! ## A179903.P8991435688412589458

`A006331(n)+2-A028310(n)²`
-/

namespace A179903.P8991435688412589458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006331 n + (2 - A028310 n ^ 2)

end

end A179903.P8991435688412589458

namespace A179903

/-- `A006331(n)+2-A028310(n)²` -/
def P8991435688412589458.Spec : Prop :=
  ∀ n, P8991435688412589458.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8991435688412589458.correct : P8991435688412589458.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P8991435688412589458.a, A179903.P14574370704978067575.a] [A006331, A006331.P17861476964948562924.a, A028310, A028310.P18130301328277559831.a]

end A179903

/-! ## A179903.P793120507965421392

`∑[2*A253909(n)]-A253909(n)`
-/

namespace A179903.P793120507965421392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A253909 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A253909 n

end

end A179903.P793120507965421392

namespace A179903

/-- `∑[2*A253909(n)]-A253909(n)` -/
def P793120507965421392.Spec : Prop :=
  ∀ n, P793120507965421392.a n = A179903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P793120507965421392.correct : P793120507965421392.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179903] [A179903.P793120507965421392.f1, A179903.P793120507965421392.a, A179903.P14574370704978067575.a] [A253909, A253909.P4396033400827970723.a]

end A179903

/-! ## A179903.P8614857256544832760

`A005894(n)-(A004273(n)+n²)`
-/

namespace A179903.P8614857256544832760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005894 n - (A004273 n + (n ^ 2 : ℤ))

end

end A179903.P8614857256544832760

namespace A179903

/-- `A005894(n)-(A004273(n)+n²)` -/
def P8614857256544832760.Spec : Prop :=
  ∀ n, P8614857256544832760.a n = A179903 n

end A179903

/-!
# A179904: a(n) = A056520(n)+1 for n>0, a(0)=1.

The programs for A179904, the canonical program `A179904.P18305226411246662652` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179904 has offset 0).

The definition of A179904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179904.P18305226411246662652

`ogf((1-x+x^2+2x^3-x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179904

/-- `ogf((1-x+x^2+2x^3-x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P18305226411246662652.Spec : Prop :=
  ∀ n, P18305226411246662652.a n = A179904 n

theorem P18305226411246662652.correct : P18305226411246662652.Spec := by
  intro n
  simp only [A179904]

end A179904

/-! ## A179904.P16903411002113651658

`floor(∑[sqrt(2+n^4)])`
-/

namespace A179904.P16903411002113651658
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (2 + n ^ 4 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A179904.P16903411002113651658

namespace A179904

/-- `floor(∑[sqrt(2+n^4)])` -/
def P16903411002113651658.Spec : Prop :=
  ∀ n, P16903411002113651658.a n = A179904 n

end A179904

/-! ## A179904.P6664857584763423766

`∑[xor(n², C(3, n²))]`
-/

namespace A179904.P6664857584763423766
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n ^ 2) (Nat.choose 3 (n ^ 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P6664857584763423766

namespace A179904

/-- `∑[xor(n², C(3, n²))]` -/
def P6664857584763423766.Spec : Prop :=
  ∀ n, (P6664857584763423766.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P17636344027779693124

`∑[C(n, n²)+n²]`
-/

namespace A179904.P17636344027779693124
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (n ^ 2) + n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P17636344027779693124

namespace A179904

/-- `∑[C(n, n²)+n²]` -/
def P17636344027779693124.Spec : Prop :=
  ∀ n, (P17636344027779693124.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P17716264640454084605

`a(n-1)+n²` with `a(0)=1, a(1)=3`
-/

namespace A179904.P17716264640454084605
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + n ^ 2

end

end A179904.P17716264640454084605

namespace A179904

/-- `a(n-1)+n²` -/
def P17716264640454084605.Spec : Prop :=
  ∀ n, (P17716264640454084605.a n : ℤ) = A179904 n

/-- Found by the tactic `generating_function`. -/
theorem P17716264640454084605.correct : P17716264640454084605.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179904, Nat.add_sub_cancel, A179904.P17716264640454084605.a, A179904.P18305226411246662652.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179904

/-! ## A179904.P5022156372303078718

`∑[round((n+1)/acot(n)-n)]`
-/

namespace A179904.P5022156372303078718
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((n + 1 : ℝ) / SequenceMachineLib.acot (n : ℝ) - (n : ℝ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P5022156372303078718

namespace A179904

/-- `∑[round((n+1)/acot(n)-n)]` -/
def P5022156372303078718.Spec : Prop :=
  ∀ n, P5022156372303078718.a n = A179904 n

end A179904

/-! ## A179904.P16986333178696529367

`∑[round((acot((n+1)²)+n)²)]`
-/

namespace A179904.P16986333178696529367
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((SequenceMachineLib.acot ((n + 1) ^ 2 : ℝ) + (n : ℝ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P16986333178696529367

namespace A179904

/-- `∑[round((acot((n+1)²)+n)²)]` -/
def P16986333178696529367.Spec : Prop :=
  ∀ n, P16986333178696529367.a n = A179904 n

end A179904

/-! ## A179904.P535350058368251045

`floor(a(n-1)+n*n)` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A179904.P535350058368251045
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + n * n

end

end A179904.P535350058368251045

namespace A179904

/-- `floor(a(n-1)+n*n)` -/
def P535350058368251045.Spec : Prop :=
  ∀ n, (P535350058368251045.a n : ℤ) = A179904 n

/-- Found by the tactic `generating_function`. -/
theorem P535350058368251045.correct : P535350058368251045.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179904, Nat.add_sub_cancel, A179904.P535350058368251045.a, A179904.P18305226411246662652.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179904

/-! ## A179904.P10116441958933827504

`∑[n^a((n+1)%n)]` with `a(0)=1, a(1)=2`
-/

namespace A179904.P10116441958933827504
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  n ^ f1 ((n + 1) % n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P10116441958933827504

namespace A179904

/-- `∑[n^a((n+1)%n)]` -/
def P10116441958933827504.Spec : Prop :=
  ∀ n, (P10116441958933827504.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P13643165976566995491

`∑[n^a(gcd(n, n+1))]` with `a(0)=1, a(1)=2`
-/

namespace A179904.P13643165976566995491
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  n ^ f1 (Nat.gcd n (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P13643165976566995491

namespace A179904

/-- `∑[n^a(gcd(n, n+1))]` -/
def P13643165976566995491.Spec : Prop :=
  ∀ n, (P13643165976566995491.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P12647070618977942834

`∑[∑[a(n-1)+2]]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=5`
-/

namespace A179904.P12647070618977942834
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 5] fun n f2 =>
  f2 (n - 1) + 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P12647070618977942834

namespace A179904

/-- `∑[∑[a(n-1)+2]]` -/
def P12647070618977942834.Spec : Prop :=
  ∀ n, (P12647070618977942834.a n : ℤ) = A179904 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12647070618977942834.correct : P12647070618977942834.Spec := by
  sequence_tactic Tactics.keepers_merged [A179904] [A179904.P12647070618977942834.f2, A179904.P12647070618977942834.f1, A179904.P12647070618977942834.a, A179904.P18305226411246662652.a] []

end A179904

/-! ## A179904.P9108407650663898193

`∑[n^(2%a(n-1))]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A179904.P9108407650663898193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f1 =>
  n ^ (2 % f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P9108407650663898193

namespace A179904

/-- `∑[n^(2%a(n-1))]` -/
def P9108407650663898193.Spec : Prop :=
  ∀ n, (P9108407650663898193.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P13683243022898334415

`∑[n*n%a(n-1)]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A179904.P13683243022898334415
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f1 =>
  n * (n % f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P13683243022898334415

namespace A179904

/-- `∑[n*n%a(n-1)]` -/
def P13683243022898334415.Spec : Prop :=
  ∀ n, (P13683243022898334415.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P6388369246397735022

`∑[n²%a(n-1)²]` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A179904.P6388369246397735022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 4] fun n f1 =>
  n ^ 2 % f1 (n - 1) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P6388369246397735022

namespace A179904

/-- `∑[n²%a(n-1)²]` -/
def P6388369246397735022.Spec : Prop :=
  ∀ n, (P6388369246397735022.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P14179423976485961033

`n*(a(n-1)/n+n)` with `a(0)=1, a(1)=3`
-/

namespace A179904.P14179423976485961033
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  (n : ℚ) * (a (n - 1) / (n : ℚ) + (n : ℚ))

end

end A179904.P14179423976485961033

namespace A179904

/-- `n*(a(n-1)/n+n)` -/
def P14179423976485961033.Spec : Prop :=
  ∀ n, P14179423976485961033.a n = (A179904 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P14179423976485961033.correct : P14179423976485961033.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179904, Nat.add_sub_cancel, A179904.P14179423976485961033.a, A179904.P18305226411246662652.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179904

/-! ## A179904.P4922723028464256366

`∑[n^a(floor((n+1)/n))]` with `a(0)=1, a(1)=2`
-/

namespace A179904.P4922723028464256366
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  n ^ f1 ⌊(n + 1 : ℚ) / (n : ℚ)⌋.toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P4922723028464256366

namespace A179904

/-- `∑[n^a(floor((n+1)/n))]` -/
def P4922723028464256366.Spec : Prop :=
  ∀ n, (P4922723028464256366.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P5193921686001409923

`∑[n^gcd(2, 2*a(n-1))]` with `a(0)=1, a(1)=2`
-/

namespace A179904.P5193921686001409923
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  n ^ Nat.gcd 2 (2 * f1 (n - 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P5193921686001409923

namespace A179904

/-- `∑[n^gcd(2, 2*a(n-1))]` -/
def P5193921686001409923.Spec : Prop :=
  ∀ n, (P5193921686001409923.a n : ℤ) = A179904 n

end A179904

/-! ## A179904.P2957111594680482949

`∑[floor(1/a(n-1)-n)²]` with `a(0)=1, a(1)=2`
-/

namespace A179904.P2957111594680482949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ⌊1 / (f1 (n - 1) : ℚ) - (n : ℚ)⌋ ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P2957111594680482949

namespace A179904

/-- `∑[floor(1/a(n-1)-n)²]` -/
def P2957111594680482949.Spec : Prop :=
  ∀ n, P2957111594680482949.a n = A179904 n

end A179904

/-! ## A179904.P11570793662120101001

`a(n-1)+n*(n+1)-n` with `a(0)=1, a(1)=3`
-/

namespace A179904.P11570793662120101001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 1) + (n * (n + 1) : ℤ) - (n : ℤ)

end

end A179904.P11570793662120101001

namespace A179904

/-- `a(n-1)+n*(n+1)-n` -/
def P11570793662120101001.Spec : Prop :=
  ∀ n, P11570793662120101001.a n = A179904 n

/-- Found by the tactic `generating_function`. -/
theorem P11570793662120101001.correct : P11570793662120101001.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179904, Nat.add_sub_cancel, A179904.P11570793662120101001.a, A179904.P18305226411246662652.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179904

/-! ## A179904.P3458741051948233646

`∑[(C(n-1, a(n-1))-n)²]` with `a(0)=1, a(1)=2`
-/

namespace A179904.P3458741051948233646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  ((Nat.choose ((n : ℤ) - 1).toNat (f1 (n - 1)).toNat : ℤ) - (n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179904.P3458741051948233646

namespace A179904

/-- `∑[(C(n-1, a(n-1))-n)²]` -/
def P3458741051948233646.Spec : Prop :=
  ∀ n, P3458741051948233646.a n = A179904 n

end A179904

/-!
# A179905: (1, 4, 7, 10, 13, ...) convolved with (1, 0, 4, 7, 10, 13, ...); given A016777 = (1, 4, 7, 10, 13, ...).

The programs for A179905, the canonical program `A179905.P8821917805112800408` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179905 has offset 0).

The definition of A179905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179905.P8821917805112800408

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=4, a(2)=11, a(3)=33, a(4)=79`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179905

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P8821917805112800408.Spec : Prop :=
  ∀ n, P8821917805112800408.a n = A179905 n

theorem P8821917805112800408.correct : P8821917805112800408.Spec := by
  intro n
  simp only [A179905]

end A179905

/-! ## A179905.P15435125299412657749

`∑[A249725(record[A165355(n)])]`
-/

namespace A179905.P15435125299412657749
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249725 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P15435125299412657749

namespace A179905

/-- `∑[A249725(record[A165355(n)])]` -/
def P15435125299412657749.Spec : Prop :=
  ∀ n, P15435125299412657749.a n = A179905 n

end A179905

/-! ## A179905.P12159759884079356187

`∑[record[A160791(A008486(n))]]+n`
-/

namespace A179905.P12159759884079356187
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160791 (A008486 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A179905.P12159759884079356187

namespace A179905

/-- `∑[record[A160791(A008486(n))]]+n` -/
def P12159759884079356187.Spec : Prop :=
  ∀ n, P12159759884079356187.a n = A179905 n

end A179905

/-! ## A179905.P595262507833736987

`∑[record[A209268(3*n+1)-A032766(n)]]`
-/

namespace A179905.P595262507833736987
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209268 (3 * n + 1) - A032766 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P595262507833736987

namespace A179905

/-- `∑[record[A209268(3*n+1)-A032766(n)]]` -/
def P595262507833736987.Spec : Prop :=
  ∀ n, P595262507833736987.a n = A179905 n

end A179905

/-! ## A179905.P3305724786011023014

`∑[record[A209268(3*n+1)-A004526(3*n)]]`
-/

namespace A179905.P3305724786011023014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209268 (3 * n + 1) - A004526 (3 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P3305724786011023014

namespace A179905

/-- `∑[record[A209268(3*n+1)-A004526(3*n)]]` -/
def P3305724786011023014.Spec : Prop :=
  ∀ n, P3305724786011023014.a n = A179905 n

end A179905

/-! ## A179905.P7358371114776824975

`∑[A278506(A008486(A004275(n)))]`
-/

namespace A179905.P7358371114776824975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A278506 (A008486 (A004275 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P7358371114776824975

namespace A179905

/-- `∑[A278506(A008486(A004275(n)))]` -/
def P7358371114776824975.Spec : Prop :=
  ∀ n, P7358371114776824975.a n = A179905 n

end A179905

/-! ## A179905.P13346506990490899016

`∑[A055802(A008585(A004280(n+1)))]`
-/

namespace A179905.P13346506990490899016
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055802 (A008585 (A004280 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P13346506990490899016

namespace A179905

/-- `∑[A055802(A008585(A004280(n+1)))]` -/
def P13346506990490899016.Spec : Prop :=
  ∀ n, P13346506990490899016.a n = A179905 n

end A179905

/-! ## A179905.P8234161452236880956

`∑[A246276(A047268(A033627(n+1)))]`
-/

namespace A179905.P8234161452236880956
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246276 (A047268 (A033627 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P8234161452236880956

namespace A179905

/-- `∑[A246276(A047268(A033627(n+1)))]` -/
def P8234161452236880956.Spec : Prop :=
  ∀ n, P8234161452236880956.a n = A179905 n

end A179905

/-! ## A179905.P11270677770145729108

`∑[A038722(record[A027626(n)])]`
-/

namespace A179905.P11270677770145729108
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027626 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P11270677770145729108

namespace A179905

/-- `∑[A038722(record[A027626(n)])]` -/
def P11270677770145729108.Spec : Prop :=
  ∀ n, P11270677770145729108.a n = A179905 n

end A179905

/-! ## A179905.P7150435705610493912

`∑[A038722(record[A234041(n)])]`
-/

namespace A179905.P7150435705610493912
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A234041 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038722 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179905.P7150435705610493912

namespace A179905

/-- `∑[A038722(record[A234041(n)])]` -/
def P7150435705610493912.Spec : Prop :=
  ∀ n, P7150435705610493912.a n = A179905 n

end A179905

/-!
# A179906: (1, 1, 2, 3, 5, 7, 11, ...) convolved with (1, 0, 1, 2, 3, 5, 7, 11, ...); given A000041 = (1, 1, 2, 3, 5, 7, ...).

The programs for A179906, there is no canonical definition to state claims against.
-/

/-! ## A179906.P4259953923411905714

`A122768(n-floor(atan(n+1)))+A000041(n)`
-/

namespace A179906.P4259953923411905714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122768 ((n : ℤ) - ⌊Real.arctan (n + 1 : ℝ)⌋).toNat + A000041 n

end

end A179906.P4259953923411905714

/-! ## A179906.P12098005495348647771

`A122768(A289207(1+n))+A000041(n)`
-/

namespace A179906.P12098005495348647771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122768 (A289207 (1 + n)).toNat + A000041 n

end

end A179906.P12098005495348647771

/-! ## A179906.P6456626679304510461

`A122768(A028310(n)-1)+A000041(n)`
-/

namespace A179906.P6456626679304510461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122768 (A028310 n - 1).toNat + A000041 n

end

end A179906.P6456626679304510461

/-! ## A179906.P1897127161356322249

`A122768(n-A057427(n))+A000041(n)`
-/

namespace A179906.P1897127161356322249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122768 ((n : ℤ) - A057427 n).toNat + A000041 n

end

end A179906.P1897127161356322249

/-! ## A179906.P17667799978549697548

`A122768(A028310(n)-1)+∑[A002865(n)]`
-/

namespace A179906.P17667799978549697548
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122768 (A028310 n - 1).toNat + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179906.P17667799978549697548

/-!
# A179907: Numerators in the approximation of sqrt(2) satisfying the recurrence: a(n)= [a(n-1)*a(n-2)+2]/[a(n-1)+a(n-2)] with a(1)=a(2)=1.

The programs for A179907, the canonical program `A179907.P18240229230524528700` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179907 has offset 1).

The definition of A179907 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179907.P18240229230524528700

`A001333(A000045(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A179907

/-- `A001333(A000045(n+1))` -/
def P18240229230524528700.Spec : Prop :=
  ∀ n, P18240229230524528700.a n = A179907 (n + 1)

theorem P18240229230524528700.correct : P18240229230524528700.Spec := by
  intro n
  simp only [A179907, Nat.add_sub_cancel]

end A179907

/-! ## A179907.P10050563152781464323

`1/2*((1+sqrt(2))^A000045(n+1)+(1-sqrt(2))^A000045(n+1))`
-/

namespace A179907.P10050563152781464323
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2 : ℝ) * ((1 + Real.sqrt (2 : ℝ)) ^ (A000045 (n + 1) : ℤ) + (1 - Real.sqrt (2 : ℝ)) ^ (A000045 (n + 1) : ℤ))

end

end A179907.P10050563152781464323

namespace A179907

/-- `1/2*((1+sqrt(2))^A000045(n+1)+(1-sqrt(2))^A000045(n+1))` -/
def P10050563152781464323.Spec : Prop :=
  ∀ n, P10050563152781464323.a n = (A179907 (n + 1) : ℝ)

end A179907

/-! ## A179907.P425751155922036497

`A152113(A001595(n))`
-/

namespace A179907.P425751155922036497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152113 (A001595 n).toNat

end

end A179907.P425751155922036497

namespace A179907

/-- `A152113(A001595(n))` -/
def P425751155922036497.Spec : Prop :=
  ∀ n, P425751155922036497.a n = A179907 (n + 1)

end A179907

/-! ## A179907.P14521530500484130548

`A092550(A377628(n))`
-/

namespace A179907.P14521530500484130548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092550 (A377628 n).toNat

end

end A179907.P14521530500484130548

namespace A179907

/-- `A092550(A377628(n))` -/
def P14521530500484130548.Spec : Prop :=
  ∀ n, P14521530500484130548.a n = A179907 (n + 1)

end A179907

/-!
# A179908: First appearance of n in A039996: Primes embedded in prime(n).

The programs for A179908, there is no canonical definition to state claims against.
-/

/-! ## A179908.P15628031014435591932

`A000720(A079397(n))`
-/

namespace A179908.P15628031014435591932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A079397 n).toNat

end

end A179908.P15628031014435591932

/-! ## A179908.P9513440269875036516

`A061395(2*A079397(n))`
-/

namespace A179908.P9513440269875036516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (2 * A079397 n).toNat

end

end A179908.P9513440269875036516

/-! ## A179908.P4456889416320805461

`A066328(A079397(and(2*n, -2)/2))`
-/

namespace A179908.P4456889416320805461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A079397 (SequenceMachineLib.roundAway ((Int.land (2 * n : ℤ) (-2) : ℚ) / 2)).toNat).toNat

end

end A179908.P4456889416320805461

/-!
# A179909: Primes with only one embedded prime.

The programs for A179909, there is no canonical definition to state claims against.
-/

/-! ## A179909.P6243644494485581673

`A045344(eq[1, A079066(n+1)])`
-/

namespace A179909.P6243644494485581673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179909.P6243644494485581673

/-! ## A179909.P12928469198544126487

`A065091(eq[1, A079066(n+1)])`
-/

namespace A179909.P12928469198544126487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179909.P12928469198544126487

/-! ## A179909.P16438268277126989147

`A045319(eq[2, A039996(n+1)])`
-/

namespace A179909.P16438268277126989147
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179909.P16438268277126989147

/-! ## A179909.P14969569335012480508

`A000040(eq[1, A079066(n+1)]+1)`
-/

namespace A179909.P14969569335012480508
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A179909.P14969569335012480508

/-! ## A179909.P4969097356510787483

`p?[A000040(n+1)*A079066(n+1)]`
-/

namespace A179909.P4969097356510787483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) * A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179909.P4969097356510787483

/-! ## A179909.P7189331440922897883

`p?[(A039996(n+1)-1)*A000040(n+1)]`
-/

namespace A179909.P7189331440922897883
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A039996 (n + 1) - 1) * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179909.P7189331440922897883

/-! ## A179909.P17192624298846588687

`p?[A163754(n+1)]`
-/

namespace A179909.P17192624298846588687
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179909.P17192624298846588687

/-! ## A179909.P13121670544606012029

`filter[A163754(n+1), A010051(#)]`
-/

namespace A179909.P13121670544606012029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A179909.P13121670544606012029

/-! ## A179909.P6045549892441054468

`filter[A163754(n+1), A323153(#)]`
-/

namespace A179909.P6045549892441054468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A179909.P6045549892441054468

/-! ## A179909.P3327782547119206259

`∩[A000040(n+1), A163754(n+1)]`
-/

namespace A179909.P3327782547119206259
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P3327782547119206259

/-! ## A179909.P13604113267654830942

`∩[A004139(n+1), A163754(n+1)]`
-/

namespace A179909.P13604113267654830942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P13604113267654830942

/-! ## A179909.P1902324872673307749

`∩[A006005(n+1), A163754(n+1)]`
-/

namespace A179909.P1902324872673307749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P1902324872673307749

/-! ## A179909.P5418489982469238979

`∩[A008578(n+1), A163754(n+1)]`
-/

namespace A179909.P5418489982469238979
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P5418489982469238979

/-! ## A179909.P14710981870028062763

`∩[A033946(n+1), A163754(n+1)]`
-/

namespace A179909.P14710981870028062763
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P14710981870028062763

/-! ## A179909.P3598178916708249538

`∩[A045319(n+1), A163754(n+1)]`
-/

namespace A179909.P3598178916708249538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P3598178916708249538

/-! ## A179909.P8887651412504540294

`∩[A045344(n+1), A163754(n+1)]`
-/

namespace A179909.P8887651412504540294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P8887651412504540294

/-! ## A179909.P17436508719014265346

`∩[A046022(n+1), A163754(n+1)]`
-/

namespace A179909.P17436508719014265346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P17436508719014265346

/-! ## A179909.P6081884879914895614

`∩[A051948(n+1), A163754(n+1)]`
-/

namespace A179909.P6081884879914895614
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P6081884879914895614

/-! ## A179909.P3467470224191860402

`∩[A053813(n+1), A163754(n+1)]`
-/

namespace A179909.P3467470224191860402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P3467470224191860402

/-! ## A179909.P4112131098445121015

`∩[A062972(n+1), A163754(n+1)]`
-/

namespace A179909.P4112131098445121015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163754 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179909.P4112131098445121015

/-!
# A179910: Primes with two embedded primes.

The programs for A179910, there is no canonical definition to state claims against.
-/

/-! ## A179910.P5767528266234252563

`A045344(eq[2, A079066(1+n)])`
-/

namespace A179910.P5767528266234252563
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179910.P5767528266234252563

/-! ## A179910.P1972676242795160713

`A065091(eq[2, A079066(1+n)])`
-/

namespace A179910.P1972676242795160713
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179910.P1972676242795160713

/-! ## A179910.P3333018770833797346

`A045319(eq[3, A039996(1+n)])`
-/

namespace A179910.P3333018770833797346
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179910.P3333018770833797346

/-! ## A179910.P14910862901895516418

`A000040(eq[2, A079066(1+n)]+1)`
-/

namespace A179910.P14910862901895516418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A179910.P14910862901895516418

/-! ## A179910.P11328250722688790576

`p?[(A079066(n+1)-1)*A000040(n+1)]`
-/

namespace A179910.P11328250722688790576
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A079066 (n + 1) - 1) * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179910.P11328250722688790576

/-! ## A179910.P9567430687717540925

`p?[(A039996(n+1)-2)*A000040(n+1)]`
-/

namespace A179910.P9567430687717540925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A039996 (n + 1) - 2) * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179910.P9567430687717540925

/-! ## A179910.P7754909013641156578

`p?[(n+1)*(A039997(n+1)-2)]`
-/

namespace A179910.P7754909013641156578
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A039997 (n + 1) - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179910.P7754909013641156578

/-!
# A179911: Primes with three embedded primes.

The programs for A179911, there is no canonical definition to state claims against.
-/

/-! ## A179911.P5454240766669906912

`p?[A163760(n+1)]`
-/

namespace A179911.P5454240766669906912
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179911.P5454240766669906912

/-! ## A179911.P1218333810640402889

`A045344(eq[3, A079066(1+n)])`
-/

namespace A179911.P1218333810640402889
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179911.P1218333810640402889

/-! ## A179911.P12485414060302244104

`A065091(eq[3, A079066(1+n)])`
-/

namespace A179911.P12485414060302244104
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179911.P12485414060302244104

/-! ## A179911.P4714836079868251978

`A045319(eq[4, A039996(1+n)])`
-/

namespace A179911.P4714836079868251978
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179911.P4714836079868251978

/-! ## A179911.P14924408113369176674

`filter[A163760(1+n), A010051(#)]`
-/

namespace A179911.P14924408113369176674
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A179911.P14924408113369176674

/-! ## A179911.P373827608717194924

`filter[A163760(1+n), A323152(#)]`
-/

namespace A179911.P373827608717194924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323152 (f1 j).toNat = 1) n)

end

end A179911.P373827608717194924

/-! ## A179911.P15622721492509206149

`filter[A163760(n+1), A323153(#)]`
-/

namespace A179911.P15622721492509206149
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A179911.P15622721492509206149

/-! ## A179911.P16072213865519417381

`A000040(eq[3, A079066(n+1)]+1)`
-/

namespace A179911.P16072213865519417381
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A179911.P16072213865519417381

/-! ## A179911.P12182002940814854271

`∩[A000040(n+1), A163760(n+1)]`
-/

namespace A179911.P12182002940814854271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P12182002940814854271

/-! ## A179911.P7149992960023278078

`∩[A004139(n+1), A163760(n+1)]`
-/

namespace A179911.P7149992960023278078
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004139 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P7149992960023278078

/-! ## A179911.P16508082185298014294

`∩[A006005(n+1), A163760(n+1)]`
-/

namespace A179911.P16508082185298014294
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P16508082185298014294

/-! ## A179911.P6768575433852136200

`∩[A008578(n+1), A163760(n+1)]`
-/

namespace A179911.P6768575433852136200
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P6768575433852136200

/-! ## A179911.P14588777753650509042

`∩[A033946(n+1), A163760(n+1)]`
-/

namespace A179911.P14588777753650509042
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P14588777753650509042

/-! ## A179911.P37064290969794118

`∩[A045319(n+1), A163760(n+1)]`
-/

namespace A179911.P37064290969794118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P37064290969794118

/-! ## A179911.P17588841315910784754

`∩[A045344(n+1), A163760(n+1)]`
-/

namespace A179911.P17588841315910784754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P17588841315910784754

/-! ## A179911.P5729782154671037224

`∩[A046022(n+1), A163760(n+1)]`
-/

namespace A179911.P5729782154671037224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P5729782154671037224

/-! ## A179911.P296264229587385736

`∩[A051948(n+1), A163760(n+1)]`
-/

namespace A179911.P296264229587385736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P296264229587385736

/-! ## A179911.P5423472657333556228

`∩[A053813(n+1), A163760(n+1)]`
-/

namespace A179911.P5423472657333556228
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179911.P5423472657333556228

/-! ## A179911.P3013344742744024558

`filter[A163760(n+1), A080339(#)]`
-/

namespace A179911.P3013344742744024558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080339 (f1 j).toNat = 1) n)

end

end A179911.P3013344742744024558

/-! ## A179911.P8030128232969115321

`filter[A163760(n+1), A080545(#)]`
-/

namespace A179911.P8030128232969115321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163760 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A080545 (f1 j).toNat = 1) n)

end

end A179911.P8030128232969115321

/-!
# A179912: Primes with four embedded primes.

The programs for A179912, there is no canonical definition to state claims against.
-/

/-! ## A179912.P16797688633241591384

`A045344(eq[4, A079066(n+1)])`
-/

namespace A179912.P16797688633241591384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179912.P16797688633241591384

/-! ## A179912.P18393448151441653149

`A065091(eq[4, A079066(n+1)])`
-/

namespace A179912.P18393448151441653149
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179912.P18393448151441653149

/-! ## A179912.P9755793951348038552

`A045319(eq[5, A039996(n+1)])`
-/

namespace A179912.P9755793951348038552
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179912.P9755793951348038552

/-!
# A179913: Primes with five embedded primes.

The programs for A179913, there is no canonical definition to state claims against.
-/

/-! ## A179913.P5431885053589223667

`A045344(eq[5, A079066(n+1)])`
-/

namespace A179913.P5431885053589223667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179913.P5431885053589223667

/-! ## A179913.P5974954446959452902

`A065091(eq[5, A079066(n+1)])`
-/

namespace A179913.P5974954446959452902
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079066 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179913.P5974954446959452902

/-! ## A179913.P10579327928625571367

`A045319(eq[6, A039996(n+1)])`
-/

namespace A179913.P10579327928625571367
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179913.P10579327928625571367

/-!
# A179914: Primes with six embedded primes.

The programs for A179914, there is no canonical definition to state claims against.
-/

/-! ## A179914.P56673049447476975

`A045344(eq[7, A039996(n+1)])`
-/

namespace A179914.P56673049447476975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179914.P56673049447476975

/-!
# A179915: Primes with seven embedded primes.

The programs for A179915, there is no canonical definition to state claims against.
-/

/-! ## A179915.P14105989946242952916

`A045319(eq[8, A039996(n+1)])`
-/

namespace A179915.P14105989946242952916
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179915.P14105989946242952916

/-! ## A179915.P9888779399221993154

`A045344(eq[8, A039996(n+1)])`
-/

namespace A179915.P9888779399221993154
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  8

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A179915.P9888779399221993154

/-!
# A179917: Primes with nine embedded primes.

The programs for A179917, there is no canonical definition to state claims against.
-/

/-! ## A179917.P18375693041033439710

`p?[A168167(n+5)%A168166(2*(n+2))]`
-/

namespace A179917.P18375693041033439710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168167 (n + 5)) (A168166 (2 * (n + 2)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179917.P18375693041033439710

/-!
# A179920: Smallest n-digit prime such that the sum of the square of digits equals n, or 0 if no such prime exists.

The programs for A179920, there is no canonical definition to state claims against.
-/

/-! ## A179920.P3670107466936266404

`A030308(A018215(n))*A069664(n+1)`
-/

namespace A179920.P3670107466936266404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030308 (A018215 n).toNat * A069664 (n + 1)

end

end A179920.P3670107466936266404

/-! ## A179920.P4100468996365723151

`A069664(n+1)*A144595(A001542(n))`
-/

namespace A179920.P4100468996365723151
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069664 (n + 1) * A144595 (A001542 n).toNat

end

end A179920.P4100468996365723151

/-!
# A179921: a(n) = prime(n) if n<=3; for n>3, a(n) is the smallest prime >a(n-1), such that the denominator of fraction (a(n-1)-a(n-2))/(a(n)-a(n-1)) did not appear earlier.

The programs for A179921, there is no canonical definition to state claims against.
-/

/-! ## A179921.P12735676181571462364

`filter[A048413(n+1), A167850(#)]`
-/

namespace A179921.P12735676181571462364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048413 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A167850 (f1 j).toNat = 1) n)

end

end A179921.P12735676181571462364

/-! ## A179921.P5330165243578782701

`∩[A048413(n+1), A322554(A062770(n+1))]`
-/

namespace A179921.P5330165243578782701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322554 (A062770 (n + 1)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179921.P5330165243578782701

/-! ## A179921.P7591860924811028981

`∩[A048413(n+1), A356944(n+1)]`
-/

namespace A179921.P7591860924811028981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048413 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356944 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179921.P7591860924811028981

/-! ## A179921.P5866186094819879691

`A000040(eq[1, ∑{e}[A049953(n+1), #]])`
-/

namespace A179921.P5866186094819879691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049953 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n).natAbs, Nat.factorization (f3 n).natAbs p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A179921.P5866186094819879691

/-!
# A179922: Primes with twelve embedded primes.

The programs for A179922, there is no canonical definition to state claims against.
-/

/-! ## A179922.P1252723689852291816

`A168169(n+4)+A112983(2*4^n)`
-/

namespace A179922.P1252723689852291816
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168169 (n + 4) + A112983 (2 * 4 ^ n)

end

end A179922.P1252723689852291816

/-! ## A179922.P7694137697503929946

`A168169(n+4)/A000120(2*4^n)`
-/

namespace A179922.P7694137697503929946
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A168169 (n + 4) : ℚ) / (A000120 (2 * 4 ^ n) : ℚ)

end

end A179922.P7694137697503929946

/-!
# A179923: Primes of the form (n^2)*(n+1)^2 + 1.

The programs for A179923, there is no canonical definition to state claims against.
-/

/-! ## A179923.P11664284890032286725

`record[A256970(∑[n+1])]`
-/

namespace A179923.P11664284890032286725
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256970 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179923.P11664284890032286725

/-! ## A179923.P3797455058906941558

`record[A125256((n+1)*(n+2))]`
-/

namespace A179923.P3797455058906941558
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125256 ((n + 1) * (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179923.P3797455058906941558

/-! ## A179923.P12503820750961728018

`record[or(1, A256970(A179865(n+1)))]`
-/

namespace A179923.P12503820750961728018
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A256970 (A179865 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179923.P12503820750961728018

/-! ## A179923.P9382498674941266888

`record[A014442(∑[2*(n+1)])]`
-/

namespace A179923.P9382498674941266888
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014442 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179923.P9382498674941266888

/-! ## A179923.P13056464483679391521

`record[A089120(∑[2*(n+1)])]`
-/

namespace A179923.P13056464483679391521
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089120 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179923.P13056464483679391521

/-!
# A179924: Primes with embedded primes.

The programs for A179924, there is no canonical definition to state claims against.
-/

/-! ## A179924.P8152294173259316079

`A045344(lt[1, A039996(1+n)])`
-/

namespace A179924.P8152294173259316079
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045344 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A179924.P8152294173259316079

/-! ## A179924.P5552443698083784740

`A000040(lt[1, A039996(n+1)]+1)`
-/

namespace A179924.P5552443698083784740
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039996 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A179924.P5552443698083784740

/-! ## A179924.P12131077903455351813

`p?[A000040(A039996(n+1))%2*A000040(n+1)]`
-/

namespace A179924.P12131077903455351813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (A039996 (n + 1)).toNat) 2 * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179924.P12131077903455351813

/-! ## A179924.P3193299270975677720

`p?[A079397(A079066(n+1))%2*A000040(n+1)]`
-/

namespace A179924.P3193299270975677720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A079397 (A079066 (n + 1)).toNat) 2 * A000040 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179924.P3193299270975677720

/-! ## A179924.P5975929991207820940

`p?[A000040(n+1)%A000040(A039996(n+1)+n)]`
-/

namespace A179924.P5975929991207820940
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (A000040 (A039996 (n + 1) + (n : ℤ)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179924.P5975929991207820940

/-! ## A179924.P2129269476822532563

`p?[lt[A211396(n), n]]`
-/

namespace A179924.P2129269476822532563
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211396 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A179924.P2129269476822532563

/-! ## A179924.P4994617926533838836

`p?[n%A008458(n-A211396(n))]`
-/

namespace A179924.P4994617926533838836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n : ℤ) (A008458 ((n : ℤ) - A211396 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179924.P4994617926533838836

/-! ## A179924.P16105906632153928076

`p?[A005843(n)-n*gcd(n, A211396(n))]`
-/

namespace A179924.P16105906632153928076
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 n - (n * Int.gcd (n : ℤ) (A211396 n) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179924.P16105906632153928076

/-! ## A179924.P3474989037387490908

`p?[(n+1)*A003415(A211396(n+1)%(n+1))]`
-/

namespace A179924.P3474989037387490908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A003415 (Int.tmod (A211396 (n + 1)) (n + 1 : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179924.P3474989037387490908

/-!
# A179925: Complement of A116959 in the primes.

The programs for A179925, there is no canonical definition to state claims against.
-/

/-! ## A179925.P5177906286275653390

`p?[A325770(A325769(n))+A325755(n+1)]`
-/

namespace A179925.P5177906286275653390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325770 (A325769 n).toNat + A325755 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A179925.P5177906286275653390

/-! ## A179925.P219982577050682641

`A110493(A272129(3*n)+A098354(n+1))`
-/

namespace A179925.P219982577050682641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110493 (A272129 (3 * n) + A098354 (n + 1)).toNat

end

end A179925.P219982577050682641

/-!
# A179926: Number of permutations of the divisors of n of the form d_1=n, d_2, d_3, ..., d_tau(n) such that d_(i+1)/d_i is a prime or 1/prime for all i.

The programs for A179926, there is no canonical definition to state claims against.
-/

/-! ## A179926.P2767162850499423599

`A295785(A101296(n+1))`
-/

namespace A179926.P2767162850499423599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295785 (A101296 (n + 1)).toNat

end

end A179926.P2767162850499423599

/-!
# A179927: Triangle of centered orthotopic numbers.

The programs for A179927, there is no canonical definition to state claims against.
-/

/-! ## A179927.P14706394157481082060

`A009998(n)+A004248(round(sqrt(n²+1)))`
-/

namespace A179927.P14706394157481082060
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009998 n + A004248 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

end

end A179927.P14706394157481082060

/-! ## A179927.P17314511988480371145

`gcd(A009998(n)+A004248(n), C(n, n²))`
-/

namespace A179927.P17314511988480371145
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A009998 n + A004248 n) (Nat.choose n (n ^ 2) : ℤ)

end

end A179927.P17314511988480371145

/-! ## A179927.P3428705442418163658

`A009998(n)+A156354(n)-A003992(n)`
-/

namespace A179927.P3428705442418163658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009998 n + (A156354 n - A003992 n)

end

end A179927.P3428705442418163658

/-! ## A179927.P7194387753146380558

`A009998(n)+A004248(n)%A051129(n+1)`
-/

namespace A179927.P7194387753146380558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009998 n + Int.tmod (A004248 n) (A051129 (n + 1))

end

end A179927.P7194387753146380558

/-! ## A179927.P10846678821505774760

`A004248(n)+A009998(n)%A199673(n+1)`
-/

namespace A179927.P10846678821505774760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004248 n + Int.tmod (A009998 n) (A199673 (n + 1))

end

end A179927.P10846678821505774760

/-!
# A179928: Row sums of A179927, the triangle of centered orthotopic numbers.

The programs for A179928, there is no canonical definition to state claims against.
-/

/-! ## A179928.P1750588001417893591

`Δ[A112740(n+1)+floor(1/(n+1))]`
-/

namespace A179928.P1750588001417893591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112740 (n + 1) + ⌊1 / (n + 1 : ℚ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179928.P1750588001417893591

/-! ## A179928.P12043650874367057633

`Δ[A112740(n+1)]-A000007(n)`
-/

namespace A179928.P12043650874367057633
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A000007 n

end

end A179928.P12043650874367057633

/-! ## A179928.P1897844290961234959

`Δ[A112740(n+1)]-A008683((n+1)²)`
-/

namespace A179928.P1897844290961234959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A008683 ((n + 1) ^ 2)

end

end A179928.P1897844290961234959

/-! ## A179928.P17850359402808372241

`Δ[A112740(n+1)]+A001221(A001316(n))-1`
-/

namespace A179928.P17850359402808372241
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112740 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (A001221 (A001316 n).toNat - 1)

end

end A179928.P17850359402808372241

/-! ## A179928.P10423527851496784765

`Δ[A112740(n+1)]^A001221(A008578(n+1))`
-/

namespace A179928.P10423527851496784765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112740 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n : ℚ) ^ (A001221 (A008578 (n + 1)).toNat : ℤ)

end

end A179928.P10423527851496784765

/-!
# A179929: a(n) = 2^n*A(n, -1/2), A(n, x) the Eulerian polynomials.

The programs for A179929, the canonical program `A179929.P6395948882993929811` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179929 has offset 0).

The definition of A179929 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179929.P6395948882993929811

`∑{#}[n, A123125(C(n+1, 2)+#)*(-1)^(n-#)*2^#]`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A179929

/-- `∑{#}[n, A123125(C(n+1, 2)+#)*(-1)^(n-#)*2^#]` -/
def P6395948882993929811.Spec : Prop :=
  ∀ n, P6395948882993929811.a n = (A179929 n : ℚ)

end A179929

/-! ## A179929.P6751577399832985935

`∑{#}[n, A173018(C(n+1, 2)+#)*2^(n-#)*(-1)^#]`
-/

namespace A179929.P6751577399832985935
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (A173018 (Nat.choose (n + 1) 2 + k) : ℚ) * (2 : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * ((-1) ^ k : ℚ)

end

end A179929.P6751577399832985935

namespace A179929

/-- `∑{#}[n, A173018(C(n+1, 2)+#)*2^(n-#)*(-1)^#]` -/
def P6751577399832985935.Spec : Prop :=
  ∀ n, P6751577399832985935.a n = (A179929 n : ℚ)

end A179929

/-! ## A179929.P453733269325412270

`A212846(n)*A212847(n²%(n+1))`
-/

namespace A179929.P453733269325412270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212846 n * A212847 (n ^ 2 % (n + 1))

end

end A179929.P453733269325412270

namespace A179929

/-- `A212846(n)*A212847(n²%(n+1))` -/
def P453733269325412270.Spec : Prop :=
  ∀ n, P453733269325412270.a n = A179929 n

end A179929

/-! ## A179929.P14280476376929209274

`A114327(A001844(n))*A212846(n)`
-/

namespace A179929.P14280476376929209274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114327 (A001844 n).toNat * A212846 n

end

end A179929.P14280476376929209274

namespace A179929

/-- `A114327(A001844(n))*A212846(n)` -/
def P14280476376929209274.Spec : Prop :=
  ∀ n, P14280476376929209274.a n = A179929 n

end A179929

/-! ## A179929.P14182185352139347600

`A212846(n)*A212847(A178334(n))`
-/

namespace A179929.P14182185352139347600
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212846 n * A212847 (A178334 n).toNat

end

end A179929.P14182185352139347600

namespace A179929

/-- `A212846(n)*A212847(A178334(n))` -/
def P14182185352139347600.Spec : Prop :=
  ∀ n, P14182185352139347600.a n = A179929 n

end A179929

/-! ## A179929.P12632475448582830040

`A087674(n)*A280560(A087156(n+1))`
-/

namespace A179929.P12632475448582830040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087674 n * A280560 (A087156 (n + 1)).toNat

end

end A179929.P12632475448582830040

namespace A179929

/-- `A087674(n)*A280560(A087156(n+1))` -/
def P12632475448582830040.Spec : Prop :=
  ∀ n, P12632475448582830040.a n = A179929 n

end A179929

/-! ## A179929.P2091216587743501479

`A023900(A098355(n))*A212846(n)`
-/

namespace A179929.P2091216587743501479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023900 (A098355 n).toNat * A212846 n

end

end A179929.P2091216587743501479

namespace A179929

/-- `A023900(A098355(n))*A212846(n)` -/
def P2091216587743501479.Spec : Prop :=
  ∀ n, P2091216587743501479.a n = A179929 n

end A179929

/-!
# A179930: a(n) = gcd(n, A001157(n)).

The programs for A179930, the canonical program `A179930.P8969113194631761570` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179930 has offset 1).

The definition of A179930 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(n+1, A001157(n+1))` (program `A179930.P8969113194631761570`, by `A179930.P8969113194631761570.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179930.P8969113194631761570

`gcd(n+1, A001157(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A179930

/-- `gcd(n+1, A001157(n+1))` -/
def P8969113194631761570.Spec : Prop :=
  ∀ n, (P8969113194631761570.a n : ℤ) = A179930 (n + 1)

theorem P8969113194631761570.correct : P8969113194631761570.Spec := by
  intro n
  simp only [A179930, Nat.add_sub_cancel]

end A179930

/-! ## A179930.P13430409676787460929

`gcd(1+n, ∑{d}[1+n, #²])`
-/

namespace A179930.P13430409676787460929
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (1 + n) (∑ d ∈ Nat.divisors (f1 n), d ^ 2)

end

end A179930.P13430409676787460929

namespace A179930

/-- `gcd(1+n, ∑{d}[1+n, #²])` -/
def P13430409676787460929.Spec : Prop :=
  ∀ n, (P13430409676787460929.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P10504338062127024771

`gcd(n+1, round(∑{d}[n+1, #^(4/2)]))`
-/

namespace A179930.P10504338062127024771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (SequenceMachineLib.roundAway (∑ d ∈ Nat.divisors (f1 n), (d : ℝ) ^ ((4 : ℚ) / 2 : ℝ)))

end

end A179930.P10504338062127024771

namespace A179930

/-- `gcd(n+1, round(∑{d}[n+1, #^(4/2)]))` -/
def P10504338062127024771.Spec : Prop :=
  ∀ n, (P10504338062127024771.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P9272627843090858887

`gcd(1+n, A067558(1+n))`
-/

namespace A179930.P9272627843090858887
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (1 + n : ℤ) (A067558 (1 + n))

end

end A179930.P9272627843090858887

namespace A179930

/-- `gcd(1+n, A067558(1+n))` -/
def P9272627843090858887.Spec : Prop :=
  ∀ n, (P9272627843090858887.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P10047257957556371333

`gcd(∑{d}[n+1, #^(4/2)], A000027(n+1))`
-/

namespace A179930.P10047257957556371333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (SequenceMachineLib.roundAway (∑ d ∈ Nat.divisors (f1 n), (d : ℝ) ^ ((4 : ℚ) / 2 : ℝ))) (A000027 (n + 1))

end

end A179930.P10047257957556371333

namespace A179930

/-- `gcd(∑{d}[n+1, #^(4/2)], A000027(n+1))` -/
def P10047257957556371333.Spec : Prop :=
  ∀ n, (P10047257957556371333.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P1322677150907117096

`gcd(A000027(n+1), A189835(n+1))`
-/

namespace A179930.P1322677150907117096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000027 (n + 1)) (A189835 (n + 1))

end

end A179930.P1322677150907117096

namespace A179930

/-- `gcd(A000027(n+1), A189835(n+1))` -/
def P1322677150907117096.Spec : Prop :=
  ∀ n, (P1322677150907117096.a n : ℤ) = A179930 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1322677150907117096.correct : P1322677150907117096.Spec := by
  sequence_tactic Tactics.window7_closers_references [A179930] [A179930.P1322677150907117096.a, A179930.P8969113194631761570.a] [A000027, A000027.P10331202704469894836.a, A001157, A001157.P17878717581134609993.f1, A001157.P17878717581134609993.a, A189835, A189835.P10100538785749668856.a, A038040, A038040.P16512896840577774730.a, A000005, A000005.P16091521709108585461.a, A032741, A032741.P7902726259890016945.f1, A032741.P7902726259890016945.a]

end A179930

/-! ## A179930.P10395787101106707700

`gcd(A005451(n+1), A303384(n+1))`
-/

namespace A179930.P10395787101106707700
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A005451 (n + 1)) (A303384 (n + 1))

end

end A179930.P10395787101106707700

namespace A179930

/-- `gcd(A005451(n+1), A303384(n+1))` -/
def P10395787101106707700.Spec : Prop :=
  ∀ n, (P10395787101106707700.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P2336876575370620433

`gcd(A338935(n+1)+A245695(n+1), A245695(n+1))`
-/

namespace A179930.P2336876575370620433
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A338935 (n + 1) + A245695 (n + 1)) (A245695 (n + 1))

end

end A179930.P2336876575370620433

namespace A179930

/-- `gcd(A338935(n+1)+A245695(n+1), A245695(n+1))` -/
def P2336876575370620433.Spec : Prop :=
  ∀ n, (P2336876575370620433.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P16639794433854598877

`gcd(n*A189835(n+1), A096458(n+1))`
-/

namespace A179930.P16639794433854598877
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((n : ℤ) * A189835 (n + 1)) (A096458 (n + 1))

end

end A179930.P16639794433854598877

namespace A179930

/-- `gcd(n*A189835(n+1), A096458(n+1))` -/
def P16639794433854598877.Spec : Prop :=
  ∀ n, (P16639794433854598877.a n : ℤ) = A179930 (n + 1)

end A179930

/-! ## A179930.P4820224857748504044

`gcd(A096458(n+1), A189835(A096458(n+1)))`
-/

namespace A179930.P4820224857748504044
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A096458 (n + 1)) (A189835 (A096458 (n + 1)).toNat)

end

end A179930.P4820224857748504044

namespace A179930

/-- `gcd(A096458(n+1), A189835(A096458(n+1)))` -/
def P4820224857748504044.Spec : Prop :=
  ∀ n, (P4820224857748504044.a n : ℤ) = A179930 (n + 1)

end A179930

/-!
# A179931: a(n) = gcd(sigma(n), sigma_2(n)).

The programs for A179931, the canonical program `A179931.P16697246869239466930` is in `Seq.B001.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179931 has offset 1).

The definition of A179931 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `gcd(A000203(n+1), A001157(n+1))` (program `A179931.P16697246869239466930`, by `A179931.P16697246869239466930.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179931.P16697246869239466930

`gcd(A000203(n+1), A001157(n+1))`

The canonical program, it is in `Seq.B001.C008`.
-/

namespace A179931

/-- `gcd(A000203(n+1), A001157(n+1))` -/
def P16697246869239466930.Spec : Prop :=
  ∀ n, (P16697246869239466930.a n : ℤ) = A179931 (n + 1)

theorem P16697246869239466930.correct : P16697246869239466930.Spec := by
  intro n
  simp only [A179931, Nat.add_sub_cancel]

end A179931

/-! ## A179931.P13689532915889413077

`gcd(∑{d}[1+n, #²], ∑{d}[n+1, #])`
-/

namespace A179931.P13689532915889413077
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd (∑ d ∈ Nat.divisors (f1 n), d ^ 2) (∑ d ∈ Nat.divisors (f2 n), d)

end

end A179931.P13689532915889413077

namespace A179931

/-- `gcd(∑{d}[1+n, #²], ∑{d}[n+1, #])` -/
def P13689532915889413077.Spec : Prop :=
  ∀ n, (P13689532915889413077.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P12347885677081236792

`gcd((-1)^n*∑{d}[n+1, #], ∑{d}[n+1, #*(#-1)])`
-/

namespace A179931.P12347885677081236792
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((-1) ^ n * ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ)) (∑ d ∈ Nat.divisors (f2 n), (d : ℤ) * ((d : ℤ) - 1))

end

end A179931.P12347885677081236792

namespace A179931

/-- `gcd((-1)^n*∑{d}[n+1, #], ∑{d}[n+1, #*(#-1)])` -/
def P12347885677081236792.Spec : Prop :=
  ∀ n, (P12347885677081236792.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P6024821436912260522

`gcd(∑{d}[1+n, #], A001157(n+1))`
-/

namespace A179931.P6024821436912260522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d : ℕ) : ℤ) (A001157 (n + 1))

end

end A179931.P6024821436912260522

namespace A179931

/-- `gcd(∑{d}[1+n, #], A001157(n+1))` -/
def P6024821436912260522.Spec : Prop :=
  ∀ n, (P6024821436912260522.a n : ℤ) = A179931 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P6024821436912260522.correct : P6024821436912260522.Spec := by
  intro n
  simp only [A179931, Nat.add_sub_cancel, A179931.P6024821436912260522.f1, A179931.P6024821436912260522.a, A179931.P16697246869239466930.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A001157, A001157.P17878717581134609993.f1, A001157.P17878717581134609993.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A179931

/-! ## A179931.P16886258858585833343

`gcd(Δ[A160664(n)], ∑{d}[1+n, #²])`
-/

namespace A179931.P16886258858585833343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160664 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) ((∑ d ∈ Nat.divisors (f2 n), d ^ 2 : ℕ) : ℤ)

end

end A179931.P16886258858585833343

namespace A179931

/-- `gcd(Δ[A160664(n)], ∑{d}[1+n, #²])` -/
def P16886258858585833343.Spec : Prop :=
  ∀ n, (P16886258858585833343.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P5327862647992750933

`gcd(∑{d}[n+1, #²], A000203(n+1))`
-/

namespace A179931.P5327862647992750933
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ d ∈ Nat.divisors (f1 n), d ^ 2 : ℕ) : ℤ) (A000203 (n + 1))

end

end A179931.P5327862647992750933

namespace A179931

/-- `gcd(∑{d}[n+1, #²], A000203(n+1))` -/
def P5327862647992750933.Spec : Prop :=
  ∀ n, (P5327862647992750933.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P10513095213002010311

`gcd(A039653(n+1)+1, ∑{d}[n+1, #^2])`
-/

namespace A179931.P10513095213002010311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A039653 (n + 1) + 1) ((∑ d ∈ Nat.divisors (f1 n), d ^ 2 : ℕ) : ℤ)

end

end A179931.P10513095213002010311

namespace A179931

/-- `gcd(A039653(n+1)+1, ∑{d}[n+1, #^2])` -/
def P10513095213002010311.Spec : Prop :=
  ∀ n, (P10513095213002010311.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P2686695968647599234

`gcd(ceil(∑{d}[n+1, #^(4/2)]), A245092(2*n+1))`
-/

namespace A179931.P2686695968647599234
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ⌈∑ d ∈ Nat.divisors (f1 n), (d : ℝ) ^ ((4 : ℚ) / 2 : ℝ)⌉ (A245092 (2 * n + 1))

end

end A179931.P2686695968647599234

namespace A179931

/-- `gcd(ceil(∑{d}[n+1, #^(4/2)]), A245092(2*n+1))` -/
def P2686695968647599234.Spec : Prop :=
  ∀ n, (P2686695968647599234.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P9889325389595288964

`A000203(n+1)/A158275(n+1)`
-/

namespace A179931.P9889325389595288964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000203 (n + 1) : ℚ) / (A158275 (n + 1) : ℚ)

end

end A179931.P9889325389595288964

namespace A179931

/-- `A000203(n+1)/A158275(n+1)` -/
def P9889325389595288964.Spec : Prop :=
  ∀ n, P9889325389595288964.a n = (A179931 (n + 1) : ℚ)

end A179931

/-! ## A179931.P3108727610191186691

`A001157(n+1)/A158274(n+1)`
-/

namespace A179931.P3108727610191186691
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001157 (n + 1) : ℚ) / (A158274 (n + 1) : ℚ)

end

end A179931.P3108727610191186691

namespace A179931

/-- `A001157(n+1)/A158274(n+1)` -/
def P3108727610191186691.Spec : Prop :=
  ∀ n, P3108727610191186691.a n = (A179931 (n + 1) : ℚ)

end A179931

/-! ## A179931.P617738198763948520

`gcd(A072779(n+1), A143348(n+1))`
-/

namespace A179931.P617738198763948520
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A072779 (n + 1)) (A143348 (n + 1))

end

end A179931.P617738198763948520

namespace A179931

/-- `gcd(A072779(n+1), A143348(n+1))` -/
def P617738198763948520.Spec : Prop :=
  ∀ n, (P617738198763948520.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P12289349214116466602

`gcd(A074400(n+1), A308047(n+1))`
-/

namespace A179931.P12289349214116466602
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A074400 (n + 1)) (A308047 (n + 1))

end

end A179931.P12289349214116466602

namespace A179931

/-- `gcd(A074400(n+1), A308047(n+1))` -/
def P12289349214116466602.Spec : Prop :=
  ∀ n, (P12289349214116466602.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P17818393952684592989

`A379812(n+1)/(A000203(n+1)*A158274(n+1))`
-/

namespace A179931.P17818393952684592989
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A379812 (n + 1) : ℚ) / (A000203 (n + 1) * A158274 (n + 1) : ℚ)

end

end A179931.P17818393952684592989

namespace A179931

/-- `A379812(n+1)/(A000203(n+1)*A158274(n+1))` -/
def P17818393952684592989.Spec : Prop :=
  ∀ n, P17818393952684592989.a n = (A179931 (n + 1) : ℚ)

end A179931

/-! ## A179931.P6424379980666377220

`A379812(n+1)/(A001157(n+1)*A158275(n+1))`
-/

namespace A179931.P6424379980666377220
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A379812 (n + 1) : ℚ) / (A001157 (n + 1) * A158275 (n + 1) : ℚ)

end

end A179931.P6424379980666377220

namespace A179931

/-- `A379812(n+1)/(A001157(n+1)*A158275(n+1))` -/
def P6424379980666377220.Spec : Prop :=
  ∀ n, P6424379980666377220.a n = (A179931 (n + 1) : ℚ)

end A179931

/-! ## A179931.P9308961784169268275

`gcd(A143348(n+1)+A086666(n+1), A086666(n+1))`
-/

namespace A179931.P9308961784169268275
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A143348 (n + 1) + A086666 (n + 1)) (A086666 (n + 1))

end

end A179931.P9308961784169268275

namespace A179931

/-- `gcd(A143348(n+1)+A086666(n+1), A086666(n+1))` -/
def P9308961784169268275.Spec : Prop :=
  ∀ n, (P9308961784169268275.a n : ℤ) = A179931 (n + 1)

end A179931

/-! ## A179931.P11221426980637398976

`gcd(A088580(n+1)-1, A103636(3*(n+1))/9)`
-/

namespace A179931.P11221426980637398976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A088580 (n + 1) - 1) (SequenceMachineLib.roundAway ((A103636 (3 * (n + 1)) : ℚ) / 9))

end

end A179931.P11221426980637398976

namespace A179931

/-- `gcd(A088580(n+1)-1, A103636(3*(n+1))/9)` -/
def P11221426980637398976.Spec : Prop :=
  ∀ n, (P11221426980637398976.a n : ℤ) = A179931 (n + 1)

end A179931

/-!
# A179932: Number of distinct positive integers that can be formed with the decimal digits of n.

The programs for A179932, there is no canonical definition to state claims against.
-/

/-! ## A179932.P10910250370072558545

`floor(A061487(n+1)/A061500(n+1))`
-/

namespace A179932.P10910250370072558545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A061487 (n + 1) : ℚ) / (A061500 (n + 1) : ℚ)⌋

end

end A179932.P10910250370072558545

/-! ## A179932.P2351882329422099219

`A061901(1+n)-A000007(A007954(n+1))`
-/

namespace A179932.P2351882329422099219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061901 (1 + n) - A000007 (A007954 (n + 1)).toNat

end

end A179932.P2351882329422099219

/-! ## A179932.P16468125835512658505

`dr(A156833(A123895(1+n)))`
-/

namespace A179932.P16468125835512658505
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A156833 (A123895 (1 + n)).toNat)

end

end A179932.P16468125835512658505

/-! ## A179932.P17442045663507905583

`A355735(A123895(n+1)+1)`
-/

namespace A179932.P17442045663507905583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355735 (A123895 (n + 1) + 1).toNat

end

end A179932.P17442045663507905583

/-! ## A179932.P9597769050470992473

`2^A333382(A123895(n+1)+1)`
-/

namespace A179932.P9597769050470992473
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (A333382 (A123895 (n + 1) + 1).toNat : ℤ)

end

end A179932.P9597769050470992473

/-! ## A179932.P13816398976494564030

`A173304(A123895(n+1)+A047726(n+1))`
-/

namespace A179932.P13816398976494564030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173304 (A123895 (n + 1) + A047726 (n + 1)).toNat

end

end A179932.P13816398976494564030

/-! ## A179932.P9386525827318749690

`A333381(or(A123895(n+1)-1, A123895(n+1)))`
-/

namespace A179932.P9386525827318749690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 (Int.lor (A123895 (n + 1) - 1) (A123895 (n + 1))).toNat

end

end A179932.P9386525827318749690

/-! ## A179932.P6764489987704425857

`A061901(n+1)-A102683(n)^A334725(n+1)`
-/

namespace A179932.P6764489987704425857
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061901 (n + 1) : ℚ) - (A102683 n : ℚ) ^ (A334725 (n + 1) : ℤ)

end

end A179932.P6764489987704425857

/-! ## A179932.P10612760829134941208

`A061901(A260529(n+1)+A213217(n))`
-/

namespace A179932.P10612760829134941208
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061901 (A260529 (n + 1) + A213217 n).toNat

end

end A179932.P10612760829134941208

/-!
# A179934: Expansion of x*(4+5*x-13*x^2-x^3+x^4) / ( (1-x)*(1-10*x^2+x^4) ).

The programs for A179934, the canonical program `A179934.P8884875064244638553` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179934 has offset 1).

The definition of A179934 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((4+5x-13x^2-x^3+x^4)/(1-x-10x^2+10x^3+x^4-x^5))` (program `A179934.P8884875064244638553`, by `A179934.P8884875064244638553.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179934.P8884875064244638553

`ogf((4+5x-13x^2-x^3+x^4)/(1-x-10x^2+10x^3+x^4-x^5))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179934

/-- `ogf((4+5x-13x^2-x^3+x^4)/(1-x-10x^2+10x^3+x^4-x^5))` -/
def P8884875064244638553.Spec : Prop :=
  ∀ n, P8884875064244638553.a n = A179934 (n + 1)

theorem P8884875064244638553.correct : P8884875064244638553.Spec := by
  intro n
  simp only [A179934, Nat.add_sub_cancel]

end A179934

/-! ## A179934.P2958557979925362029

`a(n-1)+10*a(n-2)-10*a(n-3)-a(n-4)+a(n-5)` with `a(0)=4, a(1)=9, a(2)=36, a(3)=85, a(4)=352`
-/

namespace A179934.P2958557979925362029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 9, 36, 85, 352] fun n a =>
  a (n - 1) + 10 * a (n - 2) - 10 * a (n - 3) - a (n - 4) + a (n - 5)

end

end A179934.P2958557979925362029

namespace A179934

/-- `a(n-1)+10*a(n-2)-10*a(n-3)-a(n-4)+a(n-5)` -/
def P2958557979925362029.Spec : Prop :=
  ∀ n, P2958557979925362029.a n = A179934 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2958557979925362029.correct : P2958557979925362029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179934, Nat.add_sub_cancel, A179934.P2958557979925362029.a, A179934.P8884875064244638553.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179934

/-! ## A179934.P6399098253558730943

`A077291(1+n)+1`
-/

namespace A179934.P6399098253558730943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077291 (1 + n) + 1

end

end A179934.P6399098253558730943

namespace A179934

/-- `A077291(1+n)+1` -/
def P6399098253558730943.Spec : Prop :=
  ∀ n, P6399098253558730943.a n = A179934 (n + 1)

end A179934

/-! ## A179934.P2077304739462142492

`A180483(n+1)-2`
-/

namespace A179934.P2077304739462142492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180483 (n + 1) - 2

end

end A179934.P2077304739462142492

namespace A179934

/-- `A180483(n+1)-2` -/
def P2077304739462142492.Spec : Prop :=
  ∀ n, P2077304739462142492.a n = A179934 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P2077304739462142492.correct : P2077304739462142492.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179934, Nat.add_sub_cancel, A179934.P2077304739462142492.a, A179934.P8884875064244638553.a, A180483, A180483.P10321671933802534572.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [4, 5, -13, -1, 1] [1, -1, -10, 10, 1, -1] [1] [1, -1, -10, 10, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [3, 3, -25, -3, 2] [1, -1, -10, 10, 1, -1] [1] [1, -1, -10, 10, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A179934

/-! ## A179934.P12992380686926052721

`round(A216073(n+2)/2)`
-/

namespace A179934.P12992380686926052721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A216073 (n + 2) : ℚ) / 2)

end

end A179934.P12992380686926052721

namespace A179934

/-- `round(A216073(n+2)/2)` -/
def P12992380686926052721.Spec : Prop :=
  ∀ n, P12992380686926052721.a n = A179934 (n + 1)

end A179934

/-! ## A179934.P4426020161902418009

`Δ[∑[A180483(n)]-2*n]`
-/

namespace A179934.P4426020161902418009
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180483 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - (2 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A179934.P4426020161902418009

namespace A179934

/-- `Δ[∑[A180483(n)]-2*n]` -/
def P4426020161902418009.Spec : Prop :=
  ∀ n, P4426020161902418009.a n = A179934 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4426020161902418009.correct : P4426020161902418009.Spec := by
  sequence_tactic Tactics.window7_closers_references [A179934] [A179934.P4426020161902418009.f2, A179934.P4426020161902418009.f1, A179934.P4426020161902418009.a, A179934.P8884875064244638553.a] [A180483, A180483.P10321671933802534572.a]

end A179934

/-! ## A179934.P7028706894470215298

`xor(2, A180483(A000027(n+1)))`
-/

namespace A179934.P7028706894470215298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A180483 (A000027 (n + 1)).toNat)

end

end A179934.P7028706894470215298

namespace A179934

/-- `xor(2, A180483(A000027(n+1)))` -/
def P7028706894470215298.Spec : Prop :=
  ∀ n, P7028706894470215298.a n = A179934 (n + 1)

end A179934

/-! ## A179934.P14230361290646420382

`A080806(n+2)+∑[A080872(n)]`
-/

namespace A179934.P14230361290646420382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080872 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080806 (n + 2) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179934.P14230361290646420382

namespace A179934

/-- `A080806(n+2)+∑[A080872(n)]` -/
def P14230361290646420382.Spec : Prop :=
  ∀ n, P14230361290646420382.a n = A179934 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14230361290646420382.correct : P14230361290646420382.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179934] [A179934.P14230361290646420382.f1, A179934.P14230361290646420382.a, A179934.P8884875064244638553.a] [A080806, A080806.P3674201817425840537.a, A080872, A080872.P4709834132088589509.a]

end A179934

/-! ## A179934.P10381956158775359847

`A129444(n+2)+A080806(n+2)`
-/

namespace A179934.P10381956158775359847
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129444 (n + 2) + A080806 (n + 2)

end

end A179934.P10381956158775359847

namespace A179934

/-- `A129444(n+2)+A080806(n+2)` -/
def P10381956158775359847.Spec : Prop :=
  ∀ n, P10381956158775359847.a n = A179934 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10381956158775359847.correct : P10381956158775359847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179934] [A179934.P10381956158775359847.a, A179934.P8884875064244638553.a] [A080806, A080806.P3674201817425840537.a, A129444, A129444.P9566826332152955817.a]

end A179934

/-! ## A179934.P877170992123821006

`A165517(n+2)+2-A080806(n+2)`
-/

namespace A179934.P877170992123821006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165517 (n + 2) + (2 - A080806 (n + 2))

end

end A179934.P877170992123821006

namespace A179934

/-- `A165517(n+2)+2-A080806(n+2)` -/
def P877170992123821006.Spec : Prop :=
  ∀ n, P877170992123821006.a n = A179934 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P877170992123821006.correct : P877170992123821006.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179934] [A179934.P877170992123821006.a, A179934.P8884875064244638553.a] [A080806, A080806.P3674201817425840537.a, A165517, A165517.P10357588564748643786.a]

end A179934

/-!
# A179935: Squares where the number of decimal digits is also a square.

The programs for A179935, there is no canonical definition to state claims against.
-/

/-! ## A179935.P3045064045538866882

`A217761(1+n)²`
-/

namespace A179935.P3045064045538866882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217761 (1 + n) ^ 2

end

end A179935.P3045064045538866882

/-! ## A179935.P7432051727767281925

`((n+28)%A030906(n+1))²`
-/

namespace A179935.P7432051727767281925
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (n + 28 : ℤ) (A030906 (n + 1)) ^ 2

end

end A179935.P7432051727767281925

/-! ## A179935.P2816822093528320086

`(28%(A026928((n+1)²)-2)+n)²`
-/

namespace A179935.P2816822093528320086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.tmod 28 (A026928 ((n + 1) ^ 2) - 2) + (n : ℤ)) ^ 2

end

end A179935.P2816822093528320086

/-! ## A179935.P6187506064139898992

`A000290(A217761(n+1))`
-/

namespace A179935.P6187506064139898992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000290 (A217761 (n + 1)).toNat

end

end A179935.P6187506064139898992

/-! ## A179935.P13292179477178097919

`A002620(2*A217761(n+1))`
-/

namespace A179935.P13292179477178097919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002620 (2 * A217761 (n + 1)).toNat

end

end A179935.P13292179477178097919

/-!
# A179936: E.g.f. satisfies: A(A(x))^3 = A(x)^3 * A'(x).

The programs for A179936, there is no canonical definition to state claims against.
-/

/-! ## A179936.P1438861820094838840

`A004137(2^n)*a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A179936.P1438861820094838840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  A004137 (2 ^ n) * a (n - 2)

end

end A179936.P1438861820094838840

/-!
# A179937: a(n) is the product of the non-palindromic divisors of n.

The programs for A179937, there is no canonical definition to state claims against.
-/

/-! ## A179937.P17319905377572144908

`A007955(n+1)/A184392(n+1)`
-/

namespace A179937.P17319905377572144908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A007955 (n + 1) : ℚ) / (A184392 (n + 1) : ℚ)

end

end A179937.P17319905377572144908

/-! ## A179937.P7916246498495411921

`(n+1)*A007956(n+1)/A184392(n+1)`
-/

namespace A179937.P7916246498495411921
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) * A007956 (n + 1) : ℚ) / (A184392 (n + 1) : ℚ)

end

end A179937.P7916246498495411921

/-! ## A179937.P5325449138461255519

`sqrt(n+1)^Δ[A006218(n)]/A184392(n+1)`
-/

namespace A179937.P5325449138461255519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006218 n

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (f1 (n + 1) - f1 n : ℤ) / (A184392 (n + 1) : ℝ)

end

end A179937.P5325449138461255519

/-! ## A179937.P9135348794715412135

`sqrt(n+1)^A000005(n+1)/A184392(n+1)`
-/

namespace A179937.P9135348794715412135
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n + 1 : ℝ) ^ (A000005 (n + 1) : ℤ) / (A184392 (n + 1) : ℝ)

end

end A179937.P9135348794715412135

/-! ## A179937.P3777026168876223317

`ceil(A338576(n+1)/(n+1))/A184392(n+1)`
-/

namespace A179937.P3777026168876223317
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌈(A338576 (n + 1) : ℚ) / (n + 1 : ℚ)⌉ : ℚ) / (A184392 (n + 1) : ℚ)

end

end A179937.P3777026168876223317

/-! ## A179937.P1333881345353669244

`(n+1)^(A000005(C(n+1, n))/2)/A184392(n+1)`
-/

namespace A179937.P1333881345353669244
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℝ) ^ ((A000005 (Nat.choose (n + 1) n) : ℚ) / 2 : ℝ) / (A184392 (n + 1) : ℝ)

end

end A179937.P1333881345353669244

/-! ## A179937.P18202642356479213146

`A306705(n+1)/(A184392(n+1)*A211776(n+1))`
-/

namespace A179937.P18202642356479213146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A306705 (n + 1) : ℚ) / (A184392 (n + 1) * A211776 (n + 1) : ℚ)

end

end A179937.P18202642356479213146

/-! ## A179937.P181274330781082016

`sqrt(A062758(n+1))/A184392(n+1)`
-/

namespace A179937.P181274330781082016
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A062758 (n + 1) : ℝ) / (A184392 (n + 1) : ℝ)

end

end A179937.P181274330781082016

/-!
# A179938: Third largest prime factor of numbers that are divisible by at least three different primes (A000977).

The programs for A179938, the canonical program `A179938.P14437235628728930020` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179938 has offset 1).

The definition of A179938 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 120 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A179938.P14437235628728930020

`A006530(A000977(n+1)/A179312(A000977(n+1)))`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A179938

/-- `A006530(A000977(n+1)/A179312(A000977(n+1)))` -/
def P14437235628728930020.Spec : Prop :=
  ∀ n, P14437235628728930020.a n = A179938 (n + 1)

theorem P14437235628728930020.correct : P14437235628728930020.Spec := by
  intro n
  simp only [A179938, Nat.add_sub_cancel]

end A179938

/-! ## A179938.P9377128929856945053

`A182618(A390458(A008458(A008458(n+2))))`
-/

namespace A179938.P9377128929856945053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182618 (A390458 (A008458 (A008458 (n + 2)).toNat).toNat).toNat

end

end A179938.P9377128929856945053

namespace A179938

/-- `A182618(A390458(A008458(A008458(n+2))))` -/
def P9377128929856945053.Spec : Prop :=
  ∀ n, P9377128929856945053.a n = A179938 (n + 1)

end A179938

/-! ## A179938.P5270288893315427078

`A104230(A342839(n+2))`
-/

namespace A179938.P5270288893315427078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104230 (A342839 (n + 2)).toNat

end

end A179938.P5270288893315427078

namespace A179938

/-- `A104230(A342839(n+2))` -/
def P5270288893315427078.Spec : Prop :=
  ∀ n, P5270288893315427078.a n = A179938 (n + 1)

end A179938

/-!
# A179940: Number of times n appears in a 10 X 10 multiplication table.

The programs for A179940, the canonical program `A179940.P5430644446944184163` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179940 has offset 1).

The definition of A179940 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 100 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A179940.P5430644446944184163

`∑{d}[2*(n+1), (21-#)%2]`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179940

/-- `∑{d}[2*(n+1), (21-#)%2]` -/
def P5430644446944184163.Spec : Prop :=
  ∀ n, P5430644446944184163.a n = A179940 (n + 1)

theorem P5430644446944184163.correct : P5430644446944184163.Spec := by
  intro n
  simp only [A179940, Nat.add_sub_cancel]

end A179940

/-! ## A179940.P8292018385544079564

`∑{d}[n+1, 1-2%A029134(#)]`
-/

namespace A179940.P8292018385544079564
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - Int.tmod 2 (A029134 d))

end

end A179940.P8292018385544079564

namespace A179940

/-- `∑{d}[n+1, 1-2%A029134(#)]` -/
def P8292018385544079564.Spec : Prop :=
  ∀ n, P8292018385544079564.a n = A179940 (n + 1)

end A179940

/-! ## A179940.P2499958033445138798

`∑{d}[n+1, A112348(#)^2]%5`
-/

namespace A179940.P2499958033445138798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (∑ d ∈ Nat.divisors (f1 n), A112348 d ^ 2) 5

end

end A179940.P2499958033445138798

namespace A179940

/-- `∑{d}[n+1, A112348(#)^2]%5` -/
def P2499958033445138798.Spec : Prop :=
  ∀ n, P2499958033445138798.a n = A179940 (n + 1)

end A179940

/-! ## A179940.P12423212514609512001

`∑{d}[n+1, A299912(floor(20/#)+1)]`
-/

namespace A179940.P12423212514609512001
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A299912 (⌊20 / (d : ℚ)⌋ + 1).toNat

end

end A179940.P12423212514609512001

namespace A179940

/-- `∑{d}[n+1, A299912(floor(20/#)+1)]` -/
def P12423212514609512001.Spec : Prop :=
  ∀ n, P12423212514609512001.a n = A179940 (n + 1)

end A179940

/-! ## A179940.P4576788929080442499

`∑{d}[n+1, A011605(A163400(#))]`
-/

namespace A179940.P4576788929080442499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A011605 (A163400 d).toNat

end

end A179940.P4576788929080442499

namespace A179940

/-- `∑{d}[n+1, A011605(A163400(#))]` -/
def P4576788929080442499.Spec : Prop :=
  ∀ n, P4576788929080442499.a n = A179940 (n + 1)

end A179940

/-! ## A179940.P14241815978995206726

`∑{d}[n+1, A320485(A139337(#-1))]`
-/

namespace A179940.P14241815978995206726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A320485 (A139337 (d - 1)).toNat

end

end A179940.P14241815978995206726

namespace A179940

/-- `∑{d}[n+1, A320485(A139337(#-1))]` -/
def P14241815978995206726.Spec : Prop :=
  ∀ n, P14241815978995206726.a n = A179940 (n + 1)

end A179940

/-!
# A179941: Number of times n appears in a 100 X 100 multiplication table.

The programs for A179941, the canonical program `A179941.P10165421184791566737` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179941 has offset 1).

The definition of A179941 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A179941.P1089870857159899435

`A000005(n+1)-A302643(A196222(n))`
-/

namespace A179941.P1089870857159899435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A302643 (A196222 n).toNat

end

end A179941.P1089870857159899435

namespace A179941

/-- `A000005(n+1)-A302643(A196222(n))` -/
def P1089870857159899435.Spec : Prop :=
  ∀ n, P1089870857159899435.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P1754542810308568773

`A000005(1+n)-A333382(A196222(n))`
-/

namespace A179941.P1754542810308568773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (1 + n) - A333382 (A196222 n).toNat

end

end A179941.P1754542810308568773

namespace A179941

/-- `A000005(1+n)-A333382(A196222(n))` -/
def P1754542810308568773.Spec : Prop :=
  ∀ n, P1754542810308568773.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P529035572864221423

`A179942(n+1)-A302643(A196222(n))`
-/

namespace A179941.P529035572864221423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179942 (n + 1) - A302643 (A196222 n).toNat

end

end A179941.P529035572864221423

namespace A179941

/-- `A179942(n+1)-A302643(A196222(n))` -/
def P529035572864221423.Spec : Prop :=
  ∀ n, P529035572864221423.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P17414126421534334831

`A000005(1+n)-A083896(A196222(n)²)`
-/

namespace A179941.P17414126421534334831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (1 + n) - A083896 (A196222 n ^ 2).toNat

end

end A179941.P17414126421534334831

namespace A179941

/-- `A000005(1+n)-A083896(A196222(n)²)` -/
def P17414126421534334831.Spec : Prop :=
  ∀ n, P17414126421534334831.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P3796290218010551318

`A000005(n+1)-A221469(A196222(n)²)`
-/

namespace A179941.P3796290218010551318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n + 1) - A221469 (A196222 n ^ 2).toNat

end

end A179941.P3796290218010551318

namespace A179941

/-- `A000005(n+1)-A221469(A196222(n)²)` -/
def P3796290218010551318.Spec : Prop :=
  ∀ n, P3796290218010551318.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P9192515754905745312

`A179942(n+1)-A083896(A196222(n)²)`
-/

namespace A179941.P9192515754905745312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179942 (n + 1) - A083896 (A196222 n ^ 2).toNat

end

end A179941.P9192515754905745312

namespace A179941

/-- `A179942(n+1)-A083896(A196222(n)²)` -/
def P9192515754905745312.Spec : Prop :=
  ∀ n, P9192515754905745312.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P2677660459695309311

`A320111(2*(n+1))-A083896(A196222(n)²)`
-/

namespace A179941.P2677660459695309311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320111 (2 * (n + 1)) - A083896 (A196222 n ^ 2).toNat

end

end A179941.P2677660459695309311

namespace A179941

/-- `A320111(2*(n+1))-A083896(A196222(n)²)` -/
def P2677660459695309311.Spec : Prop :=
  ∀ n, P2677660459695309311.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P15244465095823176584

`∑{d}[n+1, gcd(n, #)]%A002414(A239525(n))`
-/

namespace A179941.P15244465095823176584
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((∑ d ∈ Nat.divisors (f1 n), Nat.gcd n d : ℕ) : ℤ) (A002414 (A239525 n).toNat)

end

end A179941.P15244465095823176584

namespace A179941

/-- `∑{d}[n+1, gcd(n, #)]%A002414(A239525(n))` -/
def P15244465095823176584.Spec : Prop :=
  ∀ n, P15244465095823176584.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P9985381758568455647

`A000005(n+1)%A011532(A239525(n))`
-/

namespace A179941.P9985381758568455647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000005 (n + 1)) (A011532 (A239525 n).toNat)

end

end A179941.P9985381758568455647

namespace A179941

/-- `A000005(n+1)%A011532(A239525(n))` -/
def P9985381758568455647.Spec : Prop :=
  ∀ n, P9985381758568455647.a n = A179941 (n + 1)

end A179941

/-! ## A179941.P10165421184791566737

`A000005(n+1)-A000038(A096582(n+1))`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A179941

/-- `A000005(n+1)-A000038(A096582(n+1))` -/
def P10165421184791566737.Spec : Prop :=
  ∀ n, P10165421184791566737.a n = A179941 (n + 1)

theorem P10165421184791566737.correct : P10165421184791566737.Spec := by
  intro n
  simp only [A179941, Nat.add_sub_cancel]

end A179941

/-! ## A179941.P2734120602662417748

`and(A000005(n+1), A000005(A118759(n)+1))`
-/

namespace A179941.P2734120602662417748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000005 (n + 1)) (A000005 (A118759 n + 1).toNat)

end

end A179941.P2734120602662417748

namespace A179941

/-- `and(A000005(n+1), A000005(A118759(n)+1))` -/
def P2734120602662417748.Spec : Prop :=
  ∀ n, P2734120602662417748.a n = A179941 (n + 1)

end A179941

/-!
# A179943: Triangle read by rows, antidiagonals of an array (r,k), r=(0,1,2,...), generated from 2 X 2 matrices of the form [1,r; 1,(r+1)].

The programs for A179943, there is no canonical definition to state claims against.
-/

/-! ## A179943.P12780618072714853822

`A316269(comp[∑[n]]+2)`
-/

namespace A179943.P12780618072714853822
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316269 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 2)

end

end A179943.P12780618072714853822

/-! ## A179943.P17212145091263424018

`A191971(A014132(n+1))*A192062(A014132(n+1))`
-/

namespace A179943.P17212145091263424018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191971 (A014132 (n + 1)).toNat * A192062 (A014132 (n + 1)).toNat

end

end A179943.P17212145091263424018

/-! ## A179943.P15953802768155633356

`A316269(n+2)+A094954(n+1)`
-/

namespace A179943.P15953802768155633356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316269 (n + 2) + A094954 (n + 1)

end

end A179943.P15953802768155633356

/-! ## A179943.P10204772680677628802

`A002487(A360965(n+1))`
-/

namespace A179943.P10204772680677628802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (A360965 (n + 1)).toNat

end

end A179943.P10204772680677628802

/-! ## A179943.P6886999892809117630

`A028825(A082985(n))`
-/

namespace A179943.P6886999892809117630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028825 (A082985 n).toNat

end

end A179943.P6886999892809117630

/-!
# A179944: Row sums of triangle A179943.

The programs for A179944, there is no canonical definition to state claims against.
-/

/-! ## A179944.P3155632274053996983

`A101162(n)+a(n-2)` with `a(0)=1, a(1)=3`
-/

namespace A179944.P3155632274053996983
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  A101162 n + a (n - 2)

end

end A179944.P3155632274053996983

/-! ## A179944.P3587212451184644793

`∑[A094957(1+n)]`
-/

namespace A179944.P3587212451184644793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094957 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179944.P3587212451184644793

/-! ## A179944.P1491144208038424253

`∑[record[A094957(ceil(C(or(1, n), n)/2))]]`
-/

namespace A179944.P1491144208038424253
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094957 ⌈(Nat.choose (Nat.lor 1 n) n : ℚ) / 2⌉.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179944.P1491144208038424253

/-! ## A179944.P3107948777535942495

`∑[record[A094957(A020986(n))]]`
-/

namespace A179944.P3107948777535942495
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094957 (A020986 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179944.P3107948777535942495

/-! ## A179944.P15768105693240461424

`∑[record[A094957(A028920(n))]]`
-/

namespace A179944.P15768105693240461424
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094957 (A028920 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179944.P15768105693240461424

/-!
# A179945: Numbers n such that both A000203(n)-n-1 and A000203(n)-2*n-1 are prime numbers, and sigma(n)-2*n-1 > 5.

The programs for A179945, there is no canonical definition to state claims against.
-/

/-! ## A179945.P6005792743578743884

`A175727(A293754(n+1))`
-/

namespace A179945.P6005792743578743884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (A293754 (n + 1)).toNat

end

end A179945.P6005792743578743884

/-! ## A179945.P9191476910908807231

`filter[A175727(1+n), A079978(#)]`
-/

namespace A179945.P9191476910908807231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079978 (f1 j).toNat = 1) n)

end

end A179945.P9191476910908807231

/-! ## A179945.P16020753649730448426

`filter[A175727(n+1), A079979(#)]`
-/

namespace A179945.P16020753649730448426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A079979 (f1 j).toNat = 1) n)

end

end A179945.P16020753649730448426

/-! ## A179945.P455168332694002821

`filter[A175727(n+1), A088911(#)]`
-/

namespace A179945.P455168332694002821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A088911 (f1 j).toNat = 1) n)

end

end A179945.P455168332694002821

/-! ## A179945.P17972764397057491230

`filter[A175727(n+1), A093719(#)]`
-/

namespace A179945.P17972764397057491230
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A179945.P17972764397057491230

/-! ## A179945.P9749169263105617150

`filter[A175727(n+1), A117567(#)]`
-/

namespace A179945.P9749169263105617150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A117567 (f1 j).toNat = 1) n)

end

end A179945.P9749169263105617150

/-! ## A179945.P2788935008402694452

`filter[A175727(n+1), A136442(#)]`
-/

namespace A179945.P2788935008402694452
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136442 (f1 j).toNat = 1) n)

end

end A179945.P2788935008402694452

/-! ## A179945.P10080465734859813879

`filter[A175727(n+1), A173857(#)]`
-/

namespace A179945.P10080465734859813879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A173857 (f1 j).toNat = 1) n)

end

end A179945.P10080465734859813879

/-! ## A179945.P560818984223185838

`filter[A175727(n+1), A189706(#)]`
-/

namespace A179945.P560818984223185838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A189706 (f1 j).toNat = 1) n)

end

end A179945.P560818984223185838

/-! ## A179945.P2488262750007477963

`filter[A175727(n+1), A204418(#)]`
-/

namespace A179945.P2488262750007477963
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175727 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A204418 (f1 j).toNat = 1) n)

end

end A179945.P2488262750007477963

/-!
# A179952: Add 1 to all the divisors of n. a(n) = number of perfect squares in the set.

The programs for A179952, the canonical program `A179952.P16029482898414679396` is in `Seq.B002.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179952 has offset 1).

The definition of A179952 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A179952.P11596321863501670262

`∑{d}[n+1, 1-A049240(#+1)]`
-/

namespace A179952.P11596321863501670262
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - A049240 (d + 1))

end

end A179952.P11596321863501670262

namespace A179952

/-- `∑{d}[n+1, 1-A049240(#+1)]` -/
def P11596321863501670262.Spec : Prop :=
  ∀ n, P11596321863501670262.a n = A179952 (n + 1)

end A179952

/-! ## A179952.P3684956664079024527

`∑{d}[n+1, 1-A267919(#-1)]`
-/

namespace A179952.P3684956664079024527
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), (1 - A267919 (d - 1))

end

end A179952.P3684956664079024527

namespace A179952

/-- `∑{d}[n+1, 1-A267919(#-1)]` -/
def P3684956664079024527.Spec : Prop :=
  ∀ n, P3684956664079024527.a n = A179952 (n + 1)

end A179952

/-! ## A179952.P1572584774169765824

`∑{d}[n+1, A000005(#+1)%2]`
-/

namespace A179952.P1572584774169765824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), Int.tmod (A000005 (d + 1)) 2

end

end A179952.P1572584774169765824

namespace A179952

/-- `∑{d}[n+1, A000005(#+1)%2]` -/
def P1572584774169765824.Spec : Prop :=
  ∀ n, P1572584774169765824.a n = A179952 (n + 1)

end A179952

/-! ## A179952.P16029482898414679396

`A099475((∑[n]+n)%(n+1)+1)`

The canonical program, it is in `Seq.B002.C004`.
-/

namespace A179952

/-- `A099475((∑[n]+n)%(n+1)+1)` -/
def P16029482898414679396.Spec : Prop :=
  ∀ n, P16029482898414679396.a n = A179952 (n + 1)

theorem P16029482898414679396.correct : P16029482898414679396.Spec := by
  intro n
  simp only [A179952, Nat.add_sub_cancel]

end A179952

/-! ## A179952.P10320485345586497618

`∑{d}[1+n, A010052(#+1)]`
-/

namespace A179952.P10320485345586497618
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A010052 (d + 1)

end

end A179952.P10320485345586497618

namespace A179952

/-- `∑{d}[1+n, A010052(#+1)]` -/
def P10320485345586497618.Spec : Prop :=
  ∀ n, P10320485345586497618.a n = A179952 (n + 1)

end A179952

/-!
# A179953: a(n) is the least exponent k such that q^k >= n, where q is the greatest prime factor of n (= A006530(n)); a(1) = 1 by convention.

The programs for A179953, there is no canonical definition to state claims against.
-/

/-! ## A179953.P9016904099240362822

`A000005(gcd(A003418(n), A046021(n+1)))`
-/

namespace A179953.P9016904099240362822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (Int.gcd (A003418 n) (A046021 (n + 1)))

end

end A179953.P9016904099240362822

/-! ## A179953.P17219675848934456476

`A361235(A083717(1+n))+1`
-/

namespace A179953.P17219675848934456476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361235 (A083717 (1 + n)).toNat + 1

end

end A179953.P17219675848934456476

/-! ## A179953.P5557439322384932584

`∑{e}[A193143(n+1)*A353271(n+1), #]`
-/

namespace A179953.P5557439322384932584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193143 (n + 1) * A353271 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A179953.P5557439322384932584

/-! ## A179953.P1277264433302179793

`A001222(A193143(n+1)*A353271(n+1))`
-/

namespace A179953.P1277264433302179793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (A193143 (n + 1) * A353271 (n + 1)).toNat

end

end A179953.P1277264433302179793

/-! ## A179953.P7395438257164166551

`A225637(A115118(n+1))`
-/

namespace A179953.P7395438257164166551
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225637 (A115118 (n + 1)).toNat

end

end A179953.P7395438257164166551

/-!
# A179955: Numbers whose sum of digits is 10 and which contain no 0 digits.

The programs for A179955, the canonical program `A179955.P8978298651827444981` is in `Seq.B003.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179955 has offset 1).

The definition of A179955 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 129 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A179955.P2162123891081105019

`record[A017377(A180410(n+1))-n]`
-/

namespace A179955.P2162123891081105019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017377 (A180410 (n + 1)).toNat - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179955.P2162123891081105019

namespace A179955

/-- `record[A017377(A180410(n+1))-n]` -/
def P2162123891081105019.Spec : Prop :=
  ∀ n, P2162123891081105019.a n = A179955 (n + 1)

end A179955

/-! ## A179955.P7889053726002661162

`∩[A052224(n+1), A052382(n+1)]`
-/

namespace A179955.P7889053726002661162
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052224 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179955.P7889053726002661162

namespace A179955

/-- `∩[A052224(n+1), A052382(n+1)]` -/
def P7889053726002661162.Spec : Prop :=
  ∀ n, (P7889053726002661162.a n : ℤ) = A179955 (n + 1)

end A179955

/-! ## A179955.P8423260823876248049

`record[A004719(A052224(1+n))]`
-/

namespace A179955.P8423260823876248049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (A052224 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179955.P8423260823876248049

namespace A179955

/-- `record[A004719(A052224(1+n))]` -/
def P8423260823876248049.Spec : Prop :=
  ∀ n, P8423260823876248049.a n = A179955 (n + 1)

end A179955

/-! ## A179955.P8967615655616830830

`record[A004719(eq[10, A007953(n)])]`
-/

namespace A179955.P8967615655616830830
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179955.P8967615655616830830

namespace A179955

/-- `record[A004719(eq[10, A007953(n)])]` -/
def P8967615655616830830.Spec : Prop :=
  ∀ n, P8967615655616830830.a n = A179955 (n + 1)

end A179955

/-! ## A179955.P12787247350186807424

`A098488(10*A009993(n+2))`
-/

namespace A179955.P12787247350186807424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098488 (10 * A009993 (n + 2)).toNat

end

end A179955.P12787247350186807424

namespace A179955

/-- `A098488(10*A009993(n+2))` -/
def P12787247350186807424.Spec : Prop :=
  ∀ n, P12787247350186807424.a n = A179955 (n + 1)

end A179955

/-! ## A179955.P1006340023638359414

`filter[A052224(n+1), A168046(#)]`
-/

namespace A179955.P1006340023638359414
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052224 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A179955.P1006340023638359414

namespace A179955

/-- `filter[A052224(n+1), A168046(#)]` -/
def P1006340023638359414.Spec : Prop :=
  ∀ n, P1006340023638359414.a n = A179955 (n + 1)

end A179955

/-! ## A179955.P3531379168803457726

`filter[A326833(n+2), A168046(#)]`
-/

namespace A179955.P3531379168803457726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326833 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A168046 (f1 j).toNat = 1) n)

end

end A179955.P3531379168803457726

namespace A179955

/-- `filter[A326833(n+2), A168046(#)]` -/
def P3531379168803457726.Spec : Prop :=
  ∀ n, P3531379168803457726.a n = A179955 (n + 1)

end A179955

/-! ## A179955.P8978298651827444981

`eq[A168046(n)+19, A169805(n)]`

The canonical program, it is in `Seq.B003.C003`.
-/

namespace A179955

/-- `eq[A168046(n)+19, A169805(n)]` -/
def P8978298651827444981.Spec : Prop :=
  ∀ n, (P8978298651827444981.a n : ℤ) = A179955 (n + 1)

theorem P8978298651827444981.correct : P8978298651827444981.Spec := by
  intro n
  simp only [A179955, Nat.add_sub_cancel]

end A179955

/-! ## A179955.P8550144135031009471

`eq[A004719(n+1), A316650(n+1)]+1`
-/

namespace A179955.P8550144135031009471
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004719 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316650 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A179955.P8550144135031009471

namespace A179955

/-- `eq[A004719(n+1), A316650(n+1)]+1` -/
def P8550144135031009471.Spec : Prop :=
  ∀ n, (P8550144135031009471.a n : ℤ) = A179955 (n + 1)

end A179955

/-!
# A179956: a(n) is the smallest integer that contains a(n-1) but does not begin with a(n-1).

The programs for A179956, the canonical program `A179956.P7213477808552631948` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179956 has offset 1).

The definition of A179956 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179956.P7213477808552631948

`10^n+a(n-1)` with `a(0)=1, a(1)=21`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179956

/-- `10^n+a(n-1)` -/
def P7213477808552631948.Spec : Prop :=
  ∀ n, (P7213477808552631948.a n : ℤ) = A179956 (n + 1)

theorem P7213477808552631948.correct : P7213477808552631948.Spec := by
  intro n
  simp only [A179956, Nat.add_sub_cancel]

end A179956

/-! ## A179956.P11742386030784964839

`∑[lcm(4, 10^n)]-3`
-/

namespace A179956.P11742386030784964839
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm 4 (10 ^ n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 3

end

end A179956.P11742386030784964839

namespace A179956

/-- `∑[lcm(4, 10^n)]-3` -/
def P11742386030784964839.Spec : Prop :=
  ∀ n, P11742386030784964839.a n = A179956 (n + 1)

end A179956

/-! ## A179956.P10654105135097191719

`∑[(char[1]+1)*10^n]`
-/

namespace A179956.P10654105135097191719
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = n then 1 else 0) + 1) * 10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179956.P10654105135097191719

namespace A179956

/-- `∑[(char[1]+1)*10^n]` -/
def P10654105135097191719.Spec : Prop :=
  ∀ n, (P10654105135097191719.a n : ℤ) = A179956 (n + 1)

end A179956

/-! ## A179956.P9189034640826709244

`∑[10^n]+10%(8*n+5)`
-/

namespace A179956.P9189034640826709244
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  10 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 10 % (8 * n + 5)

end

end A179956.P9189034640826709244

namespace A179956

/-- `∑[10^n]+10%(8*n+5)` -/
def P9189034640826709244.Spec : Prop :=
  ∀ n, (P9189034640826709244.a n : ℤ) = A179956 (n + 1)

end A179956

/-! ## A179956.P18072483968578548073

`lcm(10, A098406(n))-9`
-/

namespace A179956.P18072483968578548073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 10 (A098406 n) : ℤ) - 9

end

end A179956.P18072483968578548073

namespace A179956

/-- `lcm(10, A098406(n))-9` -/
def P18072483968578548073.Spec : Prop :=
  ∀ n, P18072483968578548073.a n = A179956 (n + 1)

end A179956

/-!
# A179957: Number of permutations of [n] such that |p(i)-p(i-1)|>= 4 for i>1.

The programs for A179957, there is no canonical definition to state claims against.
-/

/-! ## A179957.P5739246094896584854

`A304002(Δ[A045632(n)])`
-/

namespace A179957.P5739246094896584854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045632 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304002 (f1 (n + 1) - f1 n).toNat

end

end A179957.P5739246094896584854

/-! ## A179957.P18408515676135298763

`A334875(floor(A039943(n)/(n+1)))`
-/

namespace A179957.P18408515676135298763
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334875 ⌊(A039943 n : ℚ) / (n + 1 : ℚ)⌋.toNat

end

end A179957.P18408515676135298763

/-! ## A179957.P2405136000084914556

`A106316(A291700(n))+char[n^3]`
-/

namespace A179957.P2405136000084914556
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106316 (A291700 n).toNat + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A179957.P2405136000084914556

/-! ## A179957.P16416077356279605377

`A284499(A324840(a(n-1)+n))` with `a(0)=1, a(1)=1`
-/

namespace A179957.P16416077356279605377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A284499 (A324840 (a (n - 1) + (n : ℤ)).toNat).toNat

end

end A179957.P16416077356279605377

/-! ## A179957.P544095169115181753

`A169894(C(A143571(n), ∑{d}[n+1, (n+#)%2]))`
-/

namespace A179957.P544095169115181753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169894 (Nat.choose (A143571 n).toNat (∑ d ∈ Nat.divisors (f1 n), (n + d) % 2))

end

end A179957.P544095169115181753

/-!
# A179958: Number of permutations of [n] such that |p(i)-p(i-1)| >= 5 for i>1.

The programs for A179958, there is no canonical definition to state claims against.
-/

/-! ## A179958.P14347121641915321567

`A167700(abs(∑[A370528(n)]-n))`
-/

namespace A179958.P14347121641915321567
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370528 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167700 |∑ j ∈ Finset.range (n + 1), f1 j - (n : ℤ)|.toNat

end

end A179958.P14347121641915321567

/-! ## A179958.P17291264391352134164

`A244463(A008277(2*(n/2+a(n-1)+1)))` with `a(0)=1, a(1)=1`
-/

namespace A179958.P17291264391352134164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A244463 ((A008277 (SequenceMachineLib.roundAway (2 * ((n : ℚ) / 2 + (a (n - 1) + 1 : ℚ)))).toNat).toNat + 10)

end

end A179958.P17291264391352134164

/-! ## A179958.P8952148584749913187

`A354311(A354322(a(n-1)+10^floor((n-1)/9)))` with `a(0)=1, a(1)=1`
-/

namespace A179958.P8952148584749913187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A354311 (A354322 (SequenceMachineLib.roundAway ((a (n - 1) : ℚ) + (10 : ℚ) ^ (⌊((n : ℤ) - 1 : ℚ) / 9⌋ : ℤ))).toNat).toNat

end

end A179958.P8952148584749913187

/-! ## A179958.P1684359707334521381

`A020639(A001256(n))*A249392(n)`
-/

namespace A179958.P1684359707334521381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A001256 n).toNat * A249392 n

end

end A179958.P1684359707334521381

/-! ## A179958.P16219012762149531954

`A241180(A000085(n))*A249392(n)`
-/

namespace A179958.P16219012762149531954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241180 (A000085 n).toNat * A249392 n

end

end A179958.P16219012762149531954

/-!
# A179959: Number of permutations of [n] such that |p(i)-p(i-1)|>= 6 for i>1.

The programs for A179959, there is no canonical definition to state claims against.
-/

/-! ## A179959.P7985369818578125996

`A110654(lcm(A006306(n), A249393(n)))`
-/

namespace A179959.P7985369818578125996
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (Int.lcm (A006306 n) (A249393 n))

end

end A179959.P7985369818578125996

/-!
# A179961: Number of permutations of [n] such that |p(i)-p(i-1)|>= 8 for i>1.

The programs for A179961, there is no canonical definition to state claims against.
-/

/-! ## A179961.P15577016489400794237

`Δ[A065369(n)]*A322308(A023717(n))`
-/

namespace A179961.P15577016489400794237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065369 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A322308 (A023717 n).toNat

end

end A179961.P15577016489400794237

/-! ## A179961.P17593612903914995679

`A091258(n+1)*A322308(A023717(n))`
-/

namespace A179961.P17593612903914995679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091258 (n + 1) * A322308 (A023717 n).toNat

end

end A179961.P17593612903914995679

/-! ## A179961.P11879604637537767727

`A322308(A023717(n))*A348973(n+1)`
-/

namespace A179961.P11879604637537767727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322308 (A023717 n).toNat * A348973 (n + 1)

end

end A179961.P11879604637537767727

/-! ## A179961.P11526352894820736861

`A204127(A000040(n+1))*A322308(A023717(n))`
-/

namespace A179961.P11526352894820736861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204127 (A000040 (n + 1)).toNat * A322308 (A023717 n).toNat

end

end A179961.P11526352894820736861

/-! ## A179961.P11221916778981735368

`A014963(A276952(n+1))*A322308(A023717(n))`
-/

namespace A179961.P11221916778981735368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A276952 (n + 1)).toNat * A322308 (A023717 n).toNat

end

end A179961.P11221916778981735368

/-!
# A179962: Number of permutations p of [2*n+4] such that |p(i)-p(i-1)| > n for i>1.

The programs for A179962, the canonical program `A179962.P6950034659087760882` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179962 has offset 0).

The definition of A179962 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179962.P6950034659087760882

`ogf((24-78x+26x^2)/(1-7x+12x^2))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179962

/-- `ogf((24-78x+26x^2)/(1-7x+12x^2))` -/
def P6950034659087760882.Spec : Prop :=
  ∀ n, P6950034659087760882.a n = A179962 n

theorem P6950034659087760882.correct : P6950034659087760882.Spec := by
  intro n
  simp only [A179962]

end A179962

/-! ## A179962.P9851296141146961467

`A129534((n+2)²)+2`
-/

namespace A179962.P9851296141146961467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129534 ((n + 2) ^ 2) + 2

end

end A179962.P9851296141146961467

namespace A179962

/-- `A129534((n+2)²)+2` -/
def P9851296141146961467.Spec : Prop :=
  ∀ n, P9851296141146961467.a n = A179962 n

end A179962

/-!
# A179963: Number of permutations p of [2*n+5] such that |p(i)-p(i-1)| > n for i>1.

The programs for A179963, there is no canonical definition to state claims against.
-/

/-! ## A179963.P13088879129802823752

`A322255((n+2)*(n+3))`
-/

namespace A179963.P13088879129802823752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322255 ((n + 2) * (n + 3))

end

end A179963.P13088879129802823752

/-!
# A179968: 'AT(n,k)' triangle read by rows. AT(n,k) is the number of aperiodic k-compositions of n.

The programs for A179968, there is no canonical definition to state claims against.
-/

/-! ## A179968.P533330903656197373

`(col(n)+1)*A051168(C(row(n)+2, 2)+col(n)+1)`
-/

namespace A179968.P533330903656197373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A051168 (Nat.choose (SequenceMachineLib.triRow n + 2) 2 + (SequenceMachineLib.triCol n + 1))

end

end A179968.P533330903656197373

/-! ## A179968.P4695348642899188969

`(col(n)+1)*A051168(comp[∑[n]])`
-/

namespace A179968.P4695348642899188969
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A051168 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A179968.P4695348642899188969

/-! ## A179968.P14932101378061243949

`A051168(∑[A035214(n)])*A128227(n)`
-/

namespace A179968.P14932101378061243949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051168 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A128227 n

end

end A179968.P14932101378061243949

/-! ## A179968.P14531341316085491288

`A051168(∑[A035214(n)])*A193738(n)`
-/

namespace A179968.P14531341316085491288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051168 (∑ j ∈ Finset.range (n + 1), f1 j).toNat * A193738 n

end

end A179968.P14531341316085491288

/-! ## A179968.P18296218958320268915

`A051168(A014132(n+1))*A193738(n)`
-/

namespace A179968.P18296218958320268915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051168 (A014132 (n + 1)).toNat * A193738 n

end

end A179968.P18296218958320268915

/-! ## A179968.P12694660286468511084

`A002260(n+1)*A051168(∑[A035214(n)])`
-/

namespace A179968.P12694660286468511084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035214 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A051168 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A179968.P12694660286468511084

/-! ## A179968.P14968598100746836022

`A002260(n+1)*A051168(A014132(n+1))`
-/

namespace A179968.P14968598100746836022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A051168 (A014132 (n + 1)).toNat

end

end A179968.P14968598100746836022

/-! ## A179968.P16616913856733198952

`A051168(A014132(n+1))*A080511(n+1)`
-/

namespace A179968.P16616913856733198952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051168 (A014132 (n + 1)).toNat * A080511 (n + 1)

end

end A179968.P16616913856733198952

/-! ## A179968.P2350724794922593792

`A002260(n+1)*A051168(A099375(n)+n)`
-/

namespace A179968.P2350724794922593792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A051168 (A099375 n + (n : ℤ)).toNat

end

end A179968.P2350724794922593792

/-! ## A179968.P6997417498549786379

`A000194(A133819(n+1))*A051168(A014132(n+1))`
-/

namespace A179968.P6997417498549786379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000194 (A133819 (n + 1)).toNat * A051168 (A014132 (n + 1)).toNat

end

end A179968.P6997417498549786379

/-! ## A179968.P10634415243406189120

`A128227(n)*A185158(A171463(n+1))`
-/

namespace A179968.P10634415243406189120
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 n * A185158 (A171463 (n + 1)).toNat

end

end A179968.P10634415243406189120

/-! ## A179968.P5854740441327775485

`A051168(A014132(n+1))*A080508(n+1)`
-/

namespace A179968.P5854740441327775485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051168 (A014132 (n + 1)).toNat * A080508 (n + 1)

end

end A179968.P5854740441327775485

/-! ## A179968.P854322331259265506

`A128227(n)*A185700(n+1)`
-/

namespace A179968.P854322331259265506
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128227 n * A185700 (n + 1)

end

end A179968.P854322331259265506

/-! ## A179968.P4272683151903953160

`A185700(n+1)*A193738(n)`
-/

namespace A179968.P4272683151903953160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185700 (n + 1) * A193738 n

end

end A179968.P4272683151903953160

/-! ## A179968.P2236481824206384843

`A002260(n+1)*A185700(n+1)`
-/

namespace A179968.P2236481824206384843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A185700 (n + 1)

end

end A179968.P2236481824206384843

/-! ## A179968.P8925007233549046405

`(A002262(n)+1)*A185700(n+1)`
-/

namespace A179968.P8925007233549046405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A185700 (n + 1)

end

end A179968.P8925007233549046405

/-! ## A179968.P10044963491777584884

`A080508(n+1)*A185700(n+1)`
-/

namespace A179968.P10044963491777584884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080508 (n + 1) * A185700 (n + 1)

end

end A179968.P10044963491777584884

/-! ## A179968.P9910846663240386641

`A080511(n+1)*A185700(n+1)`
-/

namespace A179968.P9910846663240386641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080511 (n + 1) * A185700 (n + 1)

end

end A179968.P9910846663240386641

/-! ## A179968.P3596607687632649769

`A080818(n+1)*A185700(n+1)`
-/

namespace A179968.P3596607687632649769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080818 (n + 1) * A185700 (n + 1)

end

end A179968.P3596607687632649769

/-! ## A179968.P16611303832717126509

`A081517(n+1)*A185700(n+1)`
-/

namespace A179968.P16611303832717126509
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081517 (n + 1) * A185700 (n + 1)

end

end A179968.P16611303832717126509

/-!
# A179969: Ordered list in decimal notation of the subwords appearing in the infinite Fibonacci word A005614.

The programs for A179969, there is no canonical definition to state claims against.
-/

/-! ## A179969.P6575746558992905836

`A285734(A058213(n)%A058113(2*(n+2)))`
-/

namespace A179969.P6575746558992905836
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285734 (Int.tmod (A058213 n) (A058113 (2 * (n + 2)))).toNat

end

end A179969.P6575746558992905836

/-! ## A179969.P91055678730154104

`n+1-A329326(A087897(3*(n+1)))`
-/

namespace A179969.P91055678730154104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A329326 (A087897 (3 * (n + 1))).toNat

end

end A179969.P91055678730154104

/-! ## A179969.P7790603949386490844

`A321856(A121283(n)+A018004(n))`
-/

namespace A179969.P7790603949386490844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321856 (A121283 n + A018004 n).toNat

end

end A179969.P7790603949386490844

/-! ## A179969.P17249757311329130968

`A002264(A078135(n+1)+A008288(n))`
-/

namespace A179969.P17249757311329130968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A078135 (n + 1) + A008288 n).toNat

end

end A179969.P17249757311329130968

/-! ## A179969.P14454588676682748587

`A117707(A241338(n)*A320748(n+1))`
-/

namespace A179969.P14454588676682748587
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117707 (A241338 n * A320748 (n + 1)).toNat

end

end A179969.P14454588676682748587

/-!
# A179970: Numbers such that in base-4 representation all sums of two adjacent digits are odd.

The programs for A179970, there is no canonical definition to state claims against.
-/

/-! ## A179970.P7272743289968868360

`lt[0, A228710(A007090(n))]`
-/

namespace A179970.P7272743289968868360
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228710 (A007090 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A179970.P7272743289968868360

/-! ## A179970.P14873818000158610396

`eq[1, A228710(A046030(n+1))]`
-/

namespace A179970.P14873818000158610396
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228710 (A046030 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179970.P14873818000158610396

/-!
# A179971: Positions of records in the sequence of harmonic means, i.e., in the sequence of rationals A099377(.)/A099378(.).

The programs for A179971, there is no canonical definition to state claims against.
-/

/-! ## A179971.P12048719577870733266

`A002093(lt[A140815(3*n+2), A265724(n)])`
-/

namespace A179971.P12048719577870733266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140815 (3 * n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265724 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A179971.P12048719577870733266

/-! ## A179971.P7068258103046228478

`A002093(lt[A209622(n), A156173(n+1)])`
-/

namespace A179971.P7068258103046228478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209622 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156173 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A179971.P7068258103046228478

/-! ## A179971.P9793454595710498358

`record[A070172(A342517(n))^(n%2)]`
-/

namespace A179971.P9793454595710498358
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070172 (A342517 n).toNat ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179971.P9793454595710498358

/-! ## A179971.P369085455205636610

`record[A070172(A342517(A004442(n)))]`
-/

namespace A179971.P369085455205636610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070172 (A342517 (A004442 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179971.P369085455205636610

/-! ## A179971.P12443458797612874775

`∩[A002093(n+1), A167662(n+1)]`
-/

namespace A179971.P12443458797612874775
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167662 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179971.P12443458797612874775

/-!
# A179972: Irregular triangle T(n,k) = A178886(n,k)/A048996(n,k), read by rows, 1 <= k <= A000041(n).

The programs for A179972, there is no canonical definition to state claims against.
-/

/-! ## A179972.P4930523029889782593

`A130561(n)/A035206(n)`
-/

namespace A179972.P4930523029889782593
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130561 n : ℚ) / (A035206 n : ℚ)

end

end A179972.P4930523029889782593

/-! ## A179972.P13668839393731954180

`A178886(n)/A048996(n)`
-/

namespace A179972.P13668839393731954180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178886 n : ℚ) / (A048996 n : ℚ)

end

end A179972.P13668839393731954180

/-! ## A179972.P6730747663493843157

`A178882(n)/A049009(n)`
-/

namespace A179972.P6730747663493843157
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178882 n : ℚ) / (A049009 n : ℚ)

end

end A179972.P6730747663493843157

/-! ## A179972.P13061936486913641054

`(A036042(n)-A036043(n))!`
-/

namespace A179972.P13061936486913641054
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A036042 n - A036043 n).toNat

end

end A179972.P13061936486913641054

/-! ## A179972.P9553034017785237399

`A036042(n)!/A178888(n)`
-/

namespace A179972.P9553034017785237399
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A036042 n).toNat : ℚ) / (A178888 n : ℚ)

end

end A179972.P9553034017785237399

/-! ## A179972.P14909506968800024777

`floor(A178802(n)/A178803(n))/A035206(n)`
-/

namespace A179972.P14909506968800024777
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (⌊(A178802 n : ℚ) / (A178803 n : ℚ)⌋ : ℚ) / (A035206 n : ℚ)

end

end A179972.P14909506968800024777

/-! ## A179972.P614213633002190293

`A178801(n)/A178888(n)`
-/

namespace A179972.P614213633002190293
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178801 n : ℚ) / (A178888 n : ℚ)

end

end A179972.P614213633002190293

/-! ## A179972.P12772387743881874233

`A178801(n)/A178802(n)*A178886(n)`
-/

namespace A179972.P12772387743881874233
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A178801 n : ℚ) / (A178802 n : ℚ) * (A178886 n : ℚ)

end

end A179972.P12772387743881874233

/-!
# A179973: Number of permutations of [n] whose cycle lengths are nondecreasing when cycles are ordered by their minima and these minima are {1..k} (for some k <= n).

The programs for A179973, there is no canonical definition to state claims against.
-/

/-! ## A179973.P17312627300893212664

`A316886(A363731(n)+A001523(n))`
-/

namespace A179973.P17312627300893212664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316886 (A363731 n + A001523 n).toNat

end

end A179973.P17312627300893212664

/-! ## A179973.P1559062296147347124

`A097755(A084636(n))`
-/

namespace A179973.P1559062296147347124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097755 (A084636 n).toNat

end

end A179973.P1559062296147347124

/-! ## A179973.P4039415759801777316

`A207827(A029895(n))`
-/

namespace A179973.P4039415759801777316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207827 (A029895 n).toNat

end

end A179973.P4039415759801777316

/-!
# A179975: Smallest k such that k*10^n is a sum of two successive primes.

The programs for A179975, there is no canonical definition to state claims against.
-/

/-! ## A179975.P16844290492492401985

`A180138(A155212(n+5))`
-/

namespace A179975.P16844290492492401985
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180138 (A155212 (n + 5)).toNat

end

end A179975.P16844290492492401985

/-!
# A179976: a(n) = 2^(2n+1) mod (2n+1).

The programs for A179976, the canonical program `A179976.P7680853616629622206` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179976 has offset 0).

The definition of A179976 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(2^(2*n+1))%(2*n+1)` (program `A179976.P7680853616629622206`, by `A179976.P7680853616629622206.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179976.P9048867275257743086

`A015910(2*n+1)`
-/

namespace A179976.P9048867275257743086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015910 (2 * n + 1)

end

end A179976.P9048867275257743086

namespace A179976

/-- `A015910(2*n+1)` -/
def P9048867275257743086.Spec : Prop :=
  ∀ n, P9048867275257743086.a n = A179976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9048867275257743086.correct : P9048867275257743086.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179976] [A179976.P9048867275257743086.a, A179976.P7680853616629622206.a] [A015910, A015910.P10708089779728586376.a]

end A179976

/-! ## A179976.P7680853616629622206

`(2^(2*n+1))%(2*n+1)`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179976

/-- `(2^(2*n+1))%(2*n+1)` -/
def P7680853616629622206.Spec : Prop :=
  ∀ n, (P7680853616629622206.a n : ℤ) = A179976 n

theorem P7680853616629622206.correct : P7680853616629622206.Spec := by
  intro n
  simp only [A179976]

end A179976

/-! ## A179976.P1811675791643570102

`Δ[n²]-A082494(2*n+1)`
-/

namespace A179976.P1811675791643570102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) - A082494 (2 * n + 1)

end

end A179976.P1811675791643570102

namespace A179976

/-- `Δ[n²]-A082494(2*n+1)` -/
def P1811675791643570102.Spec : Prop :=
  ∀ n, P1811675791643570102.a n = A179976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1811675791643570102.correct : P1811675791643570102.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179976] [A179976.P1811675791643570102.f1, A179976.P1811675791643570102.a, A179976.P7680853616629622206.a] [A082494, A082494.P17067108981540617668.a, A015910, A015910.P10708089779728586376.a]

end A179976

/-! ## A179976.P11535556202269345091

`1-A082494(n+1+n)+n+n`
-/

namespace A179976.P11535556202269345091
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A082494 (n + 1 + n) + (n : ℤ) + (n : ℤ)

end

end A179976.P11535556202269345091

namespace A179976

/-- `1-A082494(n+1+n)+n+n` -/
def P11535556202269345091.Spec : Prop :=
  ∀ n, P11535556202269345091.a n = A179976 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11535556202269345091.correct : P11535556202269345091.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179976] [A179976.P11535556202269345091.a, A179976.P7680853616629622206.a] [A082494, A082494.P17067108981540617668.a, A015910, A015910.P10708089779728586376.a]

end A179976

/-! ## A179976.P4253825342187030058

`A357531(2*n+1)-A099894(2*n)`
-/

namespace A179976.P4253825342187030058
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357531 (2 * n + 1) - A099894 (2 * n)

end

end A179976.P4253825342187030058

namespace A179976

/-- `A357531(2*n+1)-A099894(2*n)` -/
def P4253825342187030058.Spec : Prop :=
  ∀ n, P4253825342187030058.a n = A179976 n

end A179976

/-! ## A179976.P17966473143326099570

`A043545(2*n)*A357531(2*n+1)`
-/

namespace A179976.P17966473143326099570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043545 (2 * n) * A357531 (2 * n + 1)

end

end A179976.P17966473143326099570

namespace A179976

/-- `A043545(2*n)*A357531(2*n+1)` -/
def P17966473143326099570.Spec : Prop :=
  ∀ n, P17966473143326099570.a n = A179976 n

end A179976

/-! ## A179976.P10859075283356455920

`and(A003817(2*n), A357531(2*n+1))`
-/

namespace A179976.P10859075283356455920
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A003817 (2 * n)) (A357531 (2 * n + 1))

end

end A179976.P10859075283356455920

namespace A179976

/-- `and(A003817(2*n), A357531(2*n+1))` -/
def P10859075283356455920.Spec : Prop :=
  ∀ n, P10859075283356455920.a n = A179976 n

end A179976

/-! ## A179976.P9054786689994609791

`A112983(2*n+1)+A082900(2*n+1)`
-/

namespace A179976.P9054786689994609791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112983 (2 * n + 1) + A082900 (2 * n + 1)

end

end A179976.P9054786689994609791

namespace A179976

/-- `A112983(2*n+1)+A082900(2*n+1)` -/
def P9054786689994609791.Spec : Prop :=
  ∀ n, P9054786689994609791.a n = A179976 n

end A179976

/-! ## A179976.P14016693189737435947

`A082495(2*n+1)+1-A036987(2*n)`
-/

namespace A179976.P14016693189737435947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082495 (2 * n + 1) + (1 - A036987 (2 * n))

end

end A179976.P14016693189737435947

namespace A179976

/-- `A082495(2*n+1)+1-A036987(2*n)` -/
def P14016693189737435947.Spec : Prop :=
  ∀ n, P14016693189737435947.a n = A179976 n

end A179976

/-! ## A179976.P7714394814906678483

`A357531(2*n+1)-A048298(2*n+1)`
-/

namespace A179976.P7714394814906678483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357531 (2 * n + 1) - A048298 (2 * n + 1)

end

end A179976.P7714394814906678483

namespace A179976

/-- `A357531(2*n+1)-A048298(2*n+1)` -/
def P7714394814906678483.Spec : Prop :=
  ∀ n, P7714394814906678483.a n = A179976 n

end A179976

/-! ## A179976.P18104554465589412967

`A080940(2*n+1)*A357531(2*n+1)`
-/

namespace A179976.P18104554465589412967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080940 (2 * n + 1) * A357531 (2 * n + 1)

end

end A179976.P18104554465589412967

namespace A179976

/-- `A080940(2*n+1)*A357531(2*n+1)` -/
def P18104554465589412967.Spec : Prop :=
  ∀ n, P18104554465589412967.a n = A179976 n

end A179976

/-! ## A179976.P10815059138241347923

`A082495(2*n+1)+1-A048298(2*n+1)`
-/

namespace A179976.P10815059138241347923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082495 (2 * n + 1) + (1 - A048298 (2 * n + 1))

end

end A179976.P10815059138241347923

namespace A179976

/-- `A082495(2*n+1)+1-A048298(2*n+1)` -/
def P10815059138241347923.Spec : Prop :=
  ∀ n, P10815059138241347923.a n = A179976 n

end A179976

/-! ## A179976.P1779137798231070563

`A082495(A020639(2*n+1))+A082495(2*n+1)`
-/

namespace A179976.P1779137798231070563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082495 (A020639 (2 * n + 1)).toNat + A082495 (2 * n + 1)

end

end A179976.P1779137798231070563

namespace A179976

/-- `A082495(A020639(2*n+1))+A082495(2*n+1)` -/
def P1779137798231070563.Spec : Prop :=
  ∀ n, P1779137798231070563.a n = A179976 n

end A179976

/-! ## A179976.P15514867307760350321

`A082495(2*n+1)+char[A126759(n)]`
-/

namespace A179976.P15514867307760350321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126759 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082495 (2 * n + 1) + ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A179976.P15514867307760350321

namespace A179976

/-- `A082495(2*n+1)+char[A126759(n)]` -/
def P15514867307760350321.Spec : Prop :=
  ∀ n, P15514867307760350321.a n = A179976 n

end A179976

/-! ## A179976.P12308538542849806264

`log2(A112987(2*n+1))`
-/

namespace A179976.P12308538542849806264
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A112987 (2 * n + 1) : ℝ)

end

end A179976.P12308538542849806264

namespace A179976

/-- `log2(A112987(2*n+1))` -/
def P12308538542849806264.Spec : Prop :=
  ∀ n, P12308538542849806264.a n = (A179976 n : ℝ)

end A179976

/-! ## A179976.P11916276126030124464

`A000079(2*n+1)-A128092(2*n+1)`
-/

namespace A179976.P11916276126030124464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (2 * n + 1) - A128092 (2 * n + 1)

end

end A179976.P11916276126030124464

namespace A179976

/-- `A000079(2*n+1)-A128092(2*n+1)` -/
def P11916276126030124464.Spec : Prop :=
  ∀ n, P11916276126030124464.a n = A179976 n

end A179976

/-!
# A179977: Inverse permutation to A108971.

The programs for A179977, there is no canonical definition to state claims against.
-/

/-! ## A179977.P4873432878741061777

`fo[A108971(n+1)-1]+1`
-/

namespace A179977.P4873432878741061777
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A179977.P4873432878741061777

/-!
# A179978: A108971(A108971(n)).

The programs for A179978, there is no canonical definition to state claims against.
-/

/-! ## A179978.P9517406132486982592

`A108971(A108971(n+1))`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A179978.P9517406132486982592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (A108971 (n + 1)).toNat

end

end A179978.P9517406132486982592

/-!
# A179979: Fixed points of permutations A108971, A179977, and A179978.

The programs for A179979, there is no canonical definition to state claims against.
-/

/-! ## A179979.P16189896688295763667

`record[gcd(n+1, A108971(n+1))]`
-/

namespace A179979.P16189896688295763667
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n + 1 : ℤ) (A108971 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179979.P16189896688295763667

/-! ## A179979.P1048589046618724401

`eq[n, A108971(round(sqrt(n²+1)))]`
-/

namespace A179979.P1048589046618724401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A179979.P1048589046618724401

/-! ## A179979.P3121107211670600044

`record[gcd(A108971(n+1), A131738(n))]`
-/

namespace A179979.P3121107211670600044
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A108971 (n + 1)) (A131738 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179979.P3121107211670600044

/-! ## A179979.P1506539454841993304

`eq[A000027(n+1), A108971(n+1)]+1`
-/

namespace A179979.P1506539454841993304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000027 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A179979.P1506539454841993304

/-! ## A179979.P15978698161782587598

`A108971(eq[n+1, A108971(n+1)]+1)`
-/

namespace A179979.P15978698161782587598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A179979.P15978698161782587598

/-!
# A179980: a(n) = 10*a(n-1) - (-1)^n * n, a(1) = 1.

The programs for A179980, the canonical program `A179980.P17652498520391836310` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179980 has offset 1).

The definition of A179980 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `10*a(n-1)-(-1)^(n+1)*(n+1)` (program `A179980.P17652498520391836310`, by `A179980.P17652498520391836310.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179980.P6313759283004360749

`ogf(1/(1-8x-19x^2-10x^3))`
-/

namespace A179980.P6313759283004360749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -8, -19, -10] n

end

end A179980.P6313759283004360749

namespace A179980

/-- `ogf(1/(1-8x-19x^2-10x^3))` -/
def P6313759283004360749.Spec : Prop :=
  ∀ n, P6313759283004360749.a n = A179980 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6313759283004360749.correct : P6313759283004360749.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179980, Nat.add_sub_cancel, A179980.P6313759283004360749.a, A179980.P17652498520391836310.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (ring_nf; omega) | linarith

end A179980

/-! ## A179980.P17652498520391836310

`10*a(n-1)-(-1)^(n+1)*(n+1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179980

/-- `10*a(n-1)-(-1)^(n+1)*(n+1)` -/
def P17652498520391836310.Spec : Prop :=
  ∀ n, P17652498520391836310.a n = A179980 (n + 1)

theorem P17652498520391836310.correct : P17652498520391836310.Spec := by
  intro n
  simp only [A179980, Nat.add_sub_cancel]

end A179980

/-! ## A179980.P15964130709594416341

`8*a(n-1)+19*a(n-2)+10*a(n-3)` with `a(0)=1, a(1)=8, a(2)=83`
-/

namespace A179980.P15964130709594416341
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 8, 83] fun n a =>
  8 * a (n - 1) + 19 * a (n - 2) + 10 * a (n - 3)

end

end A179980.P15964130709594416341

namespace A179980

/-- `8*a(n-1)+19*a(n-2)+10*a(n-3)` -/
def P15964130709594416341.Spec : Prop :=
  ∀ n, (P15964130709594416341.a n : ℤ) = A179980 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P15964130709594416341.correct : P15964130709594416341.Spec := by
  sequence_tactic Tactics.keepers_merged [A179980] [A179980.P15964130709594416341.a, A179980.P17652498520391836310.a] []

end A179980

/-! ## A179980.P5785964219847415906

`(10^(n+2)-11*(n+1)*(-1)^(n+1)-10*(-1)^(n+1))/121`
-/

namespace A179980.P5785964219847415906
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((10 ^ (n + 2) : ℤ) - (11 * (n + 1) : ℤ) * (-1) ^ (n + 1) - 10 * (-1) ^ (n + 1) : ℚ) / 121

end

end A179980.P5785964219847415906

namespace A179980

/-- `(10^(n+2)-11*(n+1)*(-1)^(n+1)-10*(-1)^(n+1))/121` -/
def P5785964219847415906.Spec : Prop :=
  ∀ n, P5785964219847415906.a n = (A179980 (n + 1) : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P5785964219847415906.correct : P5785964219847415906.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A179980, Nat.add_sub_cancel, A179980.P5785964219847415906.a, A179980.P17652498520391836310.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A179980, Nat.add_sub_cancel, A179980.P5785964219847415906.a, A179980.P17652498520391836310.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A179980

/-! ## A179980.P6307424440185418899

`(n+1)/(-1)^n+10*a(n-1)` with `a(0)=1`
-/

namespace A179980.P6307424440185418899
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1 : ℚ) / ((-1) ^ n : ℚ) + 10 * a (n - 1)

end

end A179980.P6307424440185418899

namespace A179980

/-- `(n+1)/(-1)^n+10*a(n-1)` -/
def P6307424440185418899.Spec : Prop :=
  ∀ n, P6307424440185418899.a n = (A179980 (n + 1) : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P6307424440185418899.correct : P6307424440185418899.Spec := by
  sequence_tactic Tactics.offset_window_closers [A179980] [A179980.P6307424440185418899.a, A179980.P17652498520391836310.a] []

end A179980

/-! ## A179980.P7380360133056732400

`abs(∑[A014992(n+1)])`
-/

namespace A179980.P7380360133056732400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f1 j|

end

end A179980.P7380360133056732400

namespace A179980

/-- `abs(∑[A014992(n+1)])` -/
def P7380360133056732400.Spec : Prop :=
  ∀ n, P7380360133056732400.a n = A179980 (n + 1)

end A179980

/-! ## A179980.P10734278669505881729

`A015585(n+1)-a(n-1)` with `a(0)=1`
-/

namespace A179980.P10734278669505881729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A015585 (n + 1) - a (n - 1)

end

end A179980.P10734278669505881729

namespace A179980

/-- `A015585(n+1)-a(n-1)` -/
def P10734278669505881729.Spec : Prop :=
  ∀ n, P10734278669505881729.a n = A179980 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10734278669505881729.correct : P10734278669505881729.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179980] [A179980.P10734278669505881729.a, A179980.P17652498520391836310.a] [A015585, A015585.P5435486550445830437.a]

end A179980

/-! ## A179980.P785303220906147313

`∑[A014992(n+1)]*A033999(n)`
-/

namespace A179980.P785303220906147313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A033999 n

end

end A179980.P785303220906147313

namespace A179980

/-- `∑[A014992(n+1)]*A033999(n)` -/
def P785303220906147313.Spec : Prop :=
  ∀ n, P785303220906147313.a n = A179980 (n + 1)

end A179980

/-! ## A179980.P9997081311322600198

`lcm(∑[A014992(n+1)], A000034(n))`
-/

namespace A179980.P9997081311322600198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014992 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (∑ j ∈ Finset.range (n + 1), f1 j) (A000034 n)

end

end A179980.P9997081311322600198

namespace A179980

/-- `lcm(∑[A014992(n+1)], A000034(n))` -/
def P9997081311322600198.Spec : Prop :=
  ∀ n, (P9997081311322600198.a n : ℤ) = A179980 (n + 1)

end A179980

/-! ## A179980.P16915659257589399392

`∑[A014992(n+1)]*A209615(A017113(n))`
-/

namespace A179980.P16915659257589399392
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014992 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A209615 (A017113 n).toNat

end

end A179980.P16915659257589399392

namespace A179980

/-- `∑[A014992(n+1)]*A209615(A017113(n))` -/
def P16915659257589399392.Spec : Prop :=
  ∀ n, P16915659257589399392.a n = A179980 (n + 1)

end A179980

/-!
# A179981: Number of permutations of 1..n with the difference of the k-th adjacent pair no greater than k, k=1..n-1.

The programs for A179981, there is no canonical definition to state claims against.
-/

/-! ## A179981.P11078966440898194902

`A342724(A387512(n+1))`
-/

namespace A179981.P11078966440898194902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342724 (A387512 (n + 1)).toNat

end

end A179981.P11078966440898194902

/-! ## A179981.P7344804838364695024

`2*A216256(A124212(n))`
-/

namespace A179981.P7344804838364695024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A216256 (A124212 n).toNat

end

end A179981.P7344804838364695024

/-!
# A179982: Values of the genus g for which there exists a compact Riemann surface of genus g admitting an automorphism group of order 84(g-1), the maximum possible, also known as the Hurwitz bound.

The programs for A179982, there is no canonical definition to state claims against.
-/

/-! ## A179982.P5612591554413974718

`xor(n, lcm(3, A123229(Δ[n²]^n)))`
-/

namespace A179982.P5612591554413974718
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (Int.lcm 3 (A123229 (((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ n).toNat))

end

end A179982.P5612591554413974718

/-!
# A179983: Positive integers m such that, if k appears in m's prime signature, k-1 appears at least as often as k (for any integer k > 1).

The programs for A179983, the canonical program `A179983.P10659366164759730597` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179983 has offset 1).

The definition of A179983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 8237 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A179983.P14258652651118573848

`eq[1, A064839(A181819(1+n))]+1`
-/

namespace A179983.P14258652651118573848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064839 (A181819 (1 + n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A179983.P14258652651118573848

namespace A179983

/-- `eq[1, A064839(A181819(1+n))]+1` -/
def P14258652651118573848.Spec : Prop :=
  ∀ n, (P14258652651118573848.a n : ℤ) = A179983 (n + 1)

end A179983

/-! ## A179983.P10659366164759730597

`record[(1+n)*A322585(A181819(n+1))]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A179983

/-- `record[(1+n)*A322585(A181819(n+1))]` -/
def P10659366164759730597.Spec : Prop :=
  ∀ n, P10659366164759730597.a n = A179983 (n + 1)

theorem P10659366164759730597.correct : P10659366164759730597.Spec := by
  intro n
  simp only [A179983, Nat.add_sub_cancel]

end A179983

/-! ## A179983.P18236721782061660137

`record[A028242(2*n)/A064839(A181819(n+1))]`
-/

namespace A179983.P18236721782061660137
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A028242 (2 * n) : ℚ) / (A064839 (A181819 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P18236721782061660137

namespace A179983

/-- `record[A028242(2*n)/A064839(A181819(n+1))]` -/
def P18236721782061660137.Spec : Prop :=
  ∀ n, P18236721782061660137.a n = (A179983 (n + 1) : ℚ)

end A179983

/-! ## A179983.P10548957719279063971

`record[A008620(3*n+1)/A064839(A181819(n+1))]`
-/

namespace A179983.P10548957719279063971
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A008620 (3 * n + 1) : ℚ) / (A064839 (A181819 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P10548957719279063971

namespace A179983

/-- `record[A008620(3*n+1)/A064839(A181819(n+1))]` -/
def P10548957719279063971.Spec : Prop :=
  ∀ n, P10548957719279063971.a n = (A179983 (n + 1) : ℚ)

end A179983

/-! ## A179983.P8650856678311143377

`record[A052410(n+1)/A033273(A256690(n+1))]`
-/

namespace A179983.P8650856678311143377
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052410 (n + 1) : ℚ) / (A033273 (A256690 (n + 1)).toNat : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P8650856678311143377

namespace A179983

/-- `record[A052410(n+1)/A033273(A256690(n+1))]` -/
def P8650856678311143377.Spec : Prop :=
  ∀ n, P8650856678311143377.a n = (A179983 (n + 1) : ℚ)

end A179983

/-! ## A179983.P8223194063154543101

`record[A007948(A008835(n+1)*A052410(n+1))]`
-/

namespace A179983.P8223194063154543101
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007948 (A008835 (n + 1) * A052410 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P8223194063154543101

namespace A179983

/-- `record[A007948(A008835(n+1)*A052410(n+1))]` -/
def P8223194063154543101.Spec : Prop :=
  ∀ n, P8223194063154543101.a n = A179983 (n + 1)

end A179983

/-! ## A179983.P13189829054654523046

`record[A019555(A052410(n+1)*A056623(n+1))]`
-/

namespace A179983.P13189829054654523046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A052410 (n + 1) * A056623 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P13189829054654523046

namespace A179983

/-- `record[A019555(A052410(n+1)*A056623(n+1))]` -/
def P13189829054654523046.Spec : Prop :=
  ∀ n, P13189829054654523046.a n = A179983 (n + 1)

end A179983

/-! ## A179983.P3179581840218835813

`record[A052410(A343033(A027379(n)))]`
-/

namespace A179983.P3179581840218835813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052410 (A343033 (A027379 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P3179581840218835813

namespace A179983

/-- `record[A052410(A343033(A027379(n)))]` -/
def P3179581840218835813.Spec : Prop :=
  ∀ n, P3179581840218835813.a n = A179983 (n + 1)

end A179983

/-! ## A179983.P9403860862987677384

`record[A019555(A025478(n+1)²)]`
-/

namespace A179983.P9403860862987677384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A019555 (A025478 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179983.P9403860862987677384

namespace A179983

/-- `record[A019555(A025478(n+1)²)]` -/
def P9403860862987677384.Spec : Prop :=
  ∀ n, P9403860862987677384.a n = A179983 (n + 1)

end A179983

/-! ## A179983.P1785135212845979984

`eq[A056926(n), A294335(n)]`
-/

namespace A179983.P1785135212845979984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056926 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294335 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A179983.P1785135212845979984

namespace A179983

/-- `eq[A056926(n), A294335(n)]` -/
def P1785135212845979984.Spec : Prop :=
  ∀ n, (P1785135212845979984.a n : ℤ) = A179983 (n + 1)

end A179983

/-!
# A179984: Numerators of Integral_{x=0..1} cos(log(x))^n dx.

The programs for A179984, there is no canonical definition to state claims against.
-/

/-! ## A179984.P1141986724222599976

`A207375(A154720(n+1)+A000670(n))`
-/

namespace A179984.P1141986724222599976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207375 (A154720 (n + 1) + A000670 n).toNat

end

end A179984.P1141986724222599976

/-!
# A179986: Second 9-gonal (or nonagonal) numbers: a(n) = n*(7*n+5)/2.

The programs for A179986, the canonical program `A179986.P16110847338785890238` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179986 has offset 0).

The definition of A179986 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*(7*n+5)/2` (program `A179986.P2932989398035016769`, by `A179986.P2932989398035016769.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179986.P2932989398035016769

`n*(7*n+5)/2`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A179986.P2932989398035016769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n * (7 * n + 5) : ℚ) / 2

end

end A179986.P2932989398035016769

namespace A179986

/-- `n*(7*n+5)/2` -/
def P2932989398035016769.Spec : Prop :=
  ∀ n, P2932989398035016769.a n = (A179986 n : ℚ)

/-- Found by the tactic `induction_first_order`. -/
theorem P2932989398035016769.correct : P2932989398035016769.Spec := by
  intro n
  induction n with
  | zero => simp [A179986, A179986.P2932989398035016769.a, A179986.P16110847338785890238.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A179986, Nat.add_sub_cancel, A179986.P2932989398035016769.a, A179986.P16110847338785890238.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A179986

/-! ## A179986.P2723025505097468205

`ogf((6x+x^2)/(1-3x+3x^2-x^3))`
-/

namespace A179986.P2723025505097468205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 1] [1, -3, 3, -1] n

end

end A179986.P2723025505097468205

namespace A179986

/-- `ogf((6x+x^2)/(1-3x+3x^2-x^3))` -/
def P2723025505097468205.Spec : Prop :=
  ∀ n, P2723025505097468205.a n = A179986 n

/-- Found by the tactic `generating_function`. -/
theorem P2723025505097468205.correct : P2723025505097468205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179986, Nat.add_sub_cancel, A179986.P2723025505097468205.a, A179986.P16110847338785890238.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 1 - 1 = m by omega, show m < m + 1 by omega, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179986

/-! ## A179986.P16110847338785890238

`a(n-1)+7*n-1` with `a(0)=0`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179986

/-- `a(n-1)+7*n-1` -/
def P16110847338785890238.Spec : Prop :=
  ∀ n, P16110847338785890238.a n = A179986 n

theorem P16110847338785890238.correct : P16110847338785890238.Spec := by
  intro n
  simp only [A179986]

end A179986

/-! ## A179986.P14638185091935477954

`n+2*A000290(n)+3*A000217(n)`
-/

namespace A179986.P14638185091935477954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) + 2 * A000290 n + 3 * A000217 n

end

end A179986.P14638185091935477954

namespace A179986

/-- `n+2*A000290(n)+3*A000217(n)` -/
def P14638185091935477954.Spec : Prop :=
  ∀ n, P14638185091935477954.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14638185091935477954.correct : P14638185091935477954.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P14638185091935477954.a, A179986.P16110847338785890238.a] [A000217, A000217.P10269402890581615239.a, A000290, A000290.P12206242496348924484.a]

end A179986

/-! ## A179986.P18317314307047413466

`A055998(4*n)-A055998(3*n)`
-/

namespace A179986.P18317314307047413466
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055998 (4 * n) - A055998 (3 * n)

end

end A179986.P18317314307047413466

namespace A179986

/-- `A055998(4*n)-A055998(3*n)` -/
def P18317314307047413466.Spec : Prop :=
  ∀ n, P18317314307047413466.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18317314307047413466.correct : P18317314307047413466.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P18317314307047413466.a, A179986.P16110847338785890238.a] [A055998, A055998.P11381458021141887221.a]

end A179986

/-! ## A179986.P810821422577187309

`A174738(7*n+5)`
-/

namespace A179986.P810821422577187309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174738 (7 * n + 5)

end

end A179986.P810821422577187309

namespace A179986

/-- `A174738(7*n+5)` -/
def P810821422577187309.Spec : Prop :=
  ∀ n, P810821422577187309.a n = A179986 n

end A179986

/-! ## A179986.P17004307223322294793

`∑[a(n-1)+7]` with `a(0)=0, a(1)=6`
-/

namespace A179986.P17004307223322294793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 6] fun n f1 =>
  f1 (n - 1) + 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179986.P17004307223322294793

namespace A179986

/-- `∑[a(n-1)+7]` -/
def P17004307223322294793.Spec : Prop :=
  ∀ n, (P17004307223322294793.a n : ℤ) = A179986 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17004307223322294793.correct : P17004307223322294793.Spec := by
  sequence_tactic Tactics.keepers_merged [A179986] [A179986.P17004307223322294793.f1, A179986.P17004307223322294793.a, A179986.P16110847338785890238.a] []

end A179986

/-! ## A179986.P962611730725200357

`6*n+7*C(n, 2)`
-/

namespace A179986.P962611730725200357
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * n + 7 * Nat.choose n 2

end

end A179986.P962611730725200357

namespace A179986

/-- `6*n+7*C(n, 2)` -/
def P962611730725200357.Spec : Prop :=
  ∀ n, (P962611730725200357.a n : ℤ) = A179986 n

/-- Found by the tactic `keepers_merged`. -/
theorem P962611730725200357.correct : P962611730725200357.Spec := by
  sequence_tactic Tactics.keepers_merged [A179986] [A179986.P962611730725200357.a, A179986.P16110847338785890238.a] []

end A179986

/-! ## A179986.P8901534398326648834

`∑[ogf((6x+x^2)/(1-2x+x^2))]`
-/

namespace A179986.P8901534398326648834
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 6, 1] [1, -2, 1] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179986.P8901534398326648834

namespace A179986

/-- `∑[ogf((6x+x^2)/(1-2x+x^2))]` -/
def P8901534398326648834.Spec : Prop :=
  ∀ n, P8901534398326648834.a n = A179986 n

/-- Found by the tactic `keepers_merged`. -/
theorem P8901534398326648834.correct : P8901534398326648834.Spec := by
  sequence_tactic Tactics.keepers_merged [A179986] [A179986.P8901534398326648834.f1, A179986.P8901534398326648834.a, A179986.P16110847338785890238.a] []

end A179986

/-! ## A179986.P11427916567398819284

`1-∑[a(n-1)-7]` with `a(0)=1`
-/

namespace A179986.P11427916567398819284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (n - 1) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179986.P11427916567398819284

namespace A179986

/-- `1-∑[a(n-1)-7]` -/
def P11427916567398819284.Spec : Prop :=
  ∀ n, P11427916567398819284.a n = A179986 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11427916567398819284.correct : P11427916567398819284.Spec := by
  sequence_tactic Tactics.keepers_merged [A179986] [A179986.P11427916567398819284.f1, A179986.P11427916567398819284.a, A179986.P16110847338785890238.a] []

end A179986

/-! ## A179986.P17193630501107781392

`7*n-(1-a(n-1))` with `a(0)=0`
-/

namespace A179986.P17193630501107781392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  (7 * n : ℤ) - (1 - a (n - 1))

end

end A179986.P17193630501107781392

namespace A179986

/-- `7*n-(1-a(n-1))` -/
def P17193630501107781392.Spec : Prop :=
  ∀ n, P17193630501107781392.a n = A179986 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17193630501107781392.correct : P17193630501107781392.Spec := by
  sequence_tactic Tactics.keepers_merged [A179986] [A179986.P17193630501107781392.a, A179986.P16110847338785890238.a] []

end A179986

/-! ## A179986.P3575637286374650529

`((2*n+1)²-∑[n+1])%(2*n+1)²`
-/

namespace A179986.P3575637286374650529
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (((2 * n + 1) ^ 2 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)) ((2 * n + 1) ^ 2 : ℤ)

end

end A179986.P3575637286374650529

namespace A179986

/-- `((2*n+1)²-∑[n+1])%(2*n+1)²` -/
def P3575637286374650529.Spec : Prop :=
  ∀ n, P3575637286374650529.a n = A179986 n

end A179986

/-! ## A179986.P2728409318286151022

`A186029(n)+n`
-/

namespace A179986.P2728409318286151022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186029 n + (n : ℤ)

end

end A179986.P2728409318286151022

namespace A179986

/-- `A186029(n)+n` -/
def P2728409318286151022.Spec : Prop :=
  ∀ n, P2728409318286151022.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2728409318286151022.correct : P2728409318286151022.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P2728409318286151022.a, A179986.P16110847338785890238.a] [A186029, A186029.P5831791685190948445.a]

end A179986

/-! ## A179986.P14788585370142512919

`A024966(n)-n`
-/

namespace A179986.P14788585370142512919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024966 n - (n : ℤ)

end

end A179986.P14788585370142512919

namespace A179986

/-- `A024966(n)-n` -/
def P14788585370142512919.Spec : Prop :=
  ∀ n, P14788585370142512919.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14788585370142512919.correct : P14788585370142512919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P14788585370142512919.a, A179986.P16110847338785890238.a] [A024966, A024966.P13655130601022367739.a]

end A179986

/-! ## A179986.P10084346512463505845

`A389615(n)-1+n`
-/

namespace A179986.P10084346512463505845
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389615 n - 1 + (n : ℤ)

end

end A179986.P10084346512463505845

namespace A179986

/-- `A389615(n)-1+n` -/
def P10084346512463505845.Spec : Prop :=
  ∀ n, P10084346512463505845.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10084346512463505845.correct : P10084346512463505845.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P10084346512463505845.a, A179986.P16110847338785890238.a] [A389615, A389615.P17259956088823391134.a]

end A179986

/-! ## A179986.P12181118081983207105

`A022265(n)+2*n`
-/

namespace A179986.P12181118081983207105
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022265 n + (2 * n : ℤ)

end

end A179986.P12181118081983207105

namespace A179986

/-- `A022265(n)+2*n` -/
def P12181118081983207105.Spec : Prop :=
  ∀ n, P12181118081983207105.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12181118081983207105.correct : P12181118081983207105.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P12181118081983207105.a, A179986.P16110847338785890238.a] [A022265, A022265.P16574911985288338222.a]

end A179986

/-! ## A179986.P18281971684165801611

`A022264(n)+3*n`
-/

namespace A179986.P18281971684165801611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022264 n + (3 * n : ℤ)

end

end A179986.P18281971684165801611

namespace A179986

/-- `A022264(n)+3*n` -/
def P18281971684165801611.Spec : Prop :=
  ∀ n, P18281971684165801611.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18281971684165801611.correct : P18281971684165801611.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P18281971684165801611.a, A179986.P16110847338785890238.a] [A022264, A022264.P2699644023608496467.a]

end A179986

/-! ## A179986.P12256213842082195478

`A163756(n)/2-n`
-/

namespace A179986.P12256213842082195478
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A163756 n : ℚ) / 2 - (n : ℚ)

end

end A179986.P12256213842082195478

namespace A179986

/-- `A163756(n)/2-n` -/
def P12256213842082195478.Spec : Prop :=
  ∀ n, P12256213842082195478.a n = (A179986 n : ℚ)

/-- Found by the tactic `recursion_induction_references`. -/
theorem P12256213842082195478.correct : P12256213842082195478.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A179986, Nat.add_sub_cancel, A179986.P12256213842082195478.a, A179986.P16110847338785890238.a, A163756, A163756.P13614041795755210983.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A179986, Nat.add_sub_cancel, A179986.P12256213842082195478.a, A179986.P16110847338785890238.a, A163756, A163756.P13614041795755210983.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [← h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A179986

/-! ## A179986.P12084839305362603942

`A218471(n)+4*n`
-/

namespace A179986.P12084839305362603942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218471 n + (4 * n : ℤ)

end

end A179986.P12084839305362603942

namespace A179986

/-- `A218471(n)+4*n` -/
def P12084839305362603942.Spec : Prop :=
  ∀ n, P12084839305362603942.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12084839305362603942.correct : P12084839305362603942.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P12084839305362603942.a, A179986.P16110847338785890238.a] [A218471, A218471.P15875399518389417074.a]

end A179986

/-! ## A179986.P8842767390286725385

`A001106(n)+5*n`
-/

namespace A179986.P8842767390286725385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001106 n + (5 * n : ℤ)

end

end A179986.P8842767390286725385

namespace A179986

/-- `A001106(n)+5*n` -/
def P8842767390286725385.Spec : Prop :=
  ∀ n, P8842767390286725385.a n = A179986 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8842767390286725385.correct : P8842767390286725385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179986] [A179986.P8842767390286725385.a, A179986.P16110847338785890238.a] [A001106, A001106.P14394773760670510598.a]

end A179986

/-!
# A179987: Digital sums of A108971.

The programs for A179987, there is no canonical definition to state claims against.
-/

/-! ## A179987.P5727775509851081372

`∑{digits}[A108971(1+n), #]`
-/

namespace A179987.P5727775509851081372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108971 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A179987.P5727775509851081372

/-! ## A179987.P9977401464727742431

`A007953(A108971(n+1))`
-/

namespace A179987.P9977401464727742431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007953 (A108971 (n + 1)).toNat

end

end A179987.P9977401464727742431

/-! ## A179987.P2377834650882146169

`A004092(5*A108971(1+n))`
-/

namespace A179987.P2377834650882146169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004092 (5 * A108971 (1 + n)).toNat

end

end A179987.P2377834650882146169

/-! ## A179987.P12052061840867392012

`A326746(10*A108971(n+1))`
-/

namespace A179987.P12052061840867392012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326746 (10 * A108971 (n + 1)).toNat

end

end A179987.P12052061840867392012

/-! ## A179987.P14276404313460556863

`A061762(10*A108971(n+1))`
-/

namespace A179987.P14276404313460556863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061762 (10 * A108971 (n + 1)).toNat

end

end A179987.P14276404313460556863

/-! ## A179987.P4148750212644339716

`∑{digits}[A179977(A179978(n+1)), #]`
-/

namespace A179987.P4148750212644339716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179977 (A179978 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A179987.P4148750212644339716

/-! ## A179987.P16354922788934660602

`∑{digits}[A179978(A179977(n+1)), #]`
-/

namespace A179987.P16354922788934660602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179978 (A179977 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A179987.P16354922788934660602

/-!
# A179988: Smallest m such that n = sum of digits of A108971(m).

The programs for A179988, there is no canonical definition to state claims against.
-/

/-! ## A179988.P5026130018107591693

`fp[A179987(n+1)]+1`
-/

namespace A179988.P5026130018107591693
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179987 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A179988.P5026130018107591693

/-! ## A179988.P11249035607916854641

`A179977(record[A199344(n)])`
-/

namespace A179988.P11249035607916854641
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A199344 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179977 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A179988.P11249035607916854641

/-!
# A179991: Nonhomogeneous three-term sequence a(n) = a(n-1) + a(n-2) + n.

The programs for A179991, the canonical program `A179991.P7533001981995731436` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179991 has offset 1).

The definition of A179991 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+n+1` (program `A179991.P7533001981995731436`, by `A179991.P7533001981995731436.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179991.P11694707914456180981

`ogf((2-3x+3x^2-x^3)/(1-3x+2x^2+x^3-x^4))`
-/

namespace A179991.P11694707914456180981
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, 3, -1] [1, -3, 2, 1, -1] n

end

end A179991.P11694707914456180981

namespace A179991

/-- `ogf((2-3x+3x^2-x^3)/(1-3x+2x^2+x^3-x^4))` -/
def P11694707914456180981.Spec : Prop :=
  ∀ n, P11694707914456180981.a n = A179991 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P11694707914456180981.correct : P11694707914456180981.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179991, Nat.add_sub_cancel, A179991.P11694707914456180981.a, A179991.P7533001981995731436.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179991

/-! ## A179991.P7533001981995731436

`a(n-1)+a(n-2)+n+1` with `a(0)=2, a(1)=3`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179991

/-- `a(n-1)+a(n-2)+n+1` -/
def P7533001981995731436.Spec : Prop :=
  ∀ n, (P7533001981995731436.a n : ℤ) = A179991 (n + 1)

theorem P7533001981995731436.correct : P7533001981995731436.Spec := by
  intro n
  simp only [A179991, Nat.add_sub_cancel]

end A179991

/-! ## A179991.P6352677045492653639

`2*A000032(n+2)-(n+1)-3`
-/

namespace A179991.P6352677045492653639
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 (n + 2) - (n + 1 : ℤ) - 3

end

end A179991.P6352677045492653639

namespace A179991

/-- `2*A000032(n+2)-(n+1)-3` -/
def P6352677045492653639.Spec : Prop :=
  ∀ n, P6352677045492653639.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6352677045492653639.correct : P6352677045492653639.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P6352677045492653639.a, A179991.P7533001981995731436.a] [A000032, A000032.P8352177345629330861.a]

end A179991

/-! ## A179991.P10226241026719594674

`∑[a(n-1)+1+a(n-2)]` with `a(0)=2, a(1)=1, a(2)=5`
-/

namespace A179991.P10226241026719594674
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 1, 5] fun n f1 =>
  f1 (n - 1) + 1 + f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179991.P10226241026719594674

namespace A179991

/-- `∑[a(n-1)+1+a(n-2)]` -/
def P10226241026719594674.Spec : Prop :=
  ∀ n, (P10226241026719594674.a n : ℤ) = A179991 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P10226241026719594674.correct : P10226241026719594674.Spec := by
  sequence_tactic Tactics.keepers_merged [A179991] [A179991.P10226241026719594674.f1, A179991.P10226241026719594674.a, A179991.P7533001981995731436.a] []

end A179991

/-! ## A179991.P13692773710007085096

`1+a(n-1)+a(n-2)+n` with `a(0)=2, a(1)=3`
-/

namespace A179991.P13692773710007085096
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n a =>
  1 + (a (n - 1) + a (n - 2)) + n

end

end A179991.P13692773710007085096

namespace A179991

/-- `1+a(n-1)+a(n-2)+n` -/
def P13692773710007085096.Spec : Prop :=
  ∀ n, (P13692773710007085096.a n : ℤ) = A179991 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P13692773710007085096.correct : P13692773710007085096.Spec := by
  intro n
  simp only [A179991, Nat.add_sub_cancel, A179991.P13692773710007085096.a, A179991.P7533001981995731436.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A179991

/-! ## A179991.P5118501229919276822

`n-∑[a(n-1)-(2-a(n-2))]` with `a(0)=-2, a(1)=0`
-/

namespace A179991.P5118501229919276822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [-2, 0] fun n f1 =>
  f1 (n - 1) - (2 - f1 (n - 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179991.P5118501229919276822

namespace A179991

/-- `n-∑[a(n-1)-(2-a(n-2))]` -/
def P5118501229919276822.Spec : Prop :=
  ∀ n, P5118501229919276822.a n = A179991 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P5118501229919276822.correct : P5118501229919276822.Spec := by
  sequence_tactic Tactics.offset_window_closers [A179991] [A179991.P5118501229919276822.f1, A179991.P5118501229919276822.a, A179991.P7533001981995731436.a] []

end A179991

/-! ## A179991.P8329887028825807736

`A210728(n)+1`
-/

namespace A179991.P8329887028825807736
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n + 1

end

end A179991.P8329887028825807736

namespace A179991

/-- `A210728(n)+1` -/
def P8329887028825807736.Spec : Prop :=
  ∀ n, P8329887028825807736.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8329887028825807736.correct : P8329887028825807736.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P8329887028825807736.a, A179991.P7533001981995731436.a] [A210728, A210728.P6040219847845149419.a]

end A179991

/-! ## A179991.P4424711924831243373

`A192762(n)+2`
-/

namespace A179991.P4424711924831243373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192762 n + 2

end

end A179991.P4424711924831243373

namespace A179991

/-- `A192762(n)+2` -/
def P4424711924831243373.Spec : Prop :=
  ∀ n, P4424711924831243373.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4424711924831243373.correct : P4424711924831243373.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P4424711924831243373.a, A179991.P7533001981995731436.a] [A192762, A192762.P11696652505136177306.a]

end A179991

/-! ## A179991.P7667221921026147698

`A192954(n)+1+n`
-/

namespace A179991.P7667221921026147698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n + 1 + (n : ℤ)

end

end A179991.P7667221921026147698

namespace A179991

/-- `A192954(n)+1+n` -/
def P7667221921026147698.Spec : Prop :=
  ∀ n, P7667221921026147698.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7667221921026147698.correct : P7667221921026147698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P7667221921026147698.a, A179991.P7533001981995731436.a] [A192954, A192954.P6151483265708356681.a]

end A179991

/-! ## A179991.P18180694594358789978

`2*A014739(n)-n`
-/

namespace A179991.P18180694594358789978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A014739 n - (n : ℤ)

end

end A179991.P18180694594358789978

namespace A179991

/-- `2*A014739(n)-n` -/
def P18180694594358789978.Spec : Prop :=
  ∀ n, P18180694594358789978.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18180694594358789978.correct : P18180694594358789978.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P18180694594358789978.a, A179991.P7533001981995731436.a] [A014739, A014739.P6366722670631811608.a]

end A179991

/-! ## A179991.P8373588463657493384

`A193044(n)+∑[n+1]`
-/

namespace A179991.P8373588463657493384
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193044 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A179991.P8373588463657493384

namespace A179991

/-- `A193044(n)+∑[n+1]` -/
def P8373588463657493384.Spec : Prop :=
  ∀ n, P8373588463657493384.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8373588463657493384.correct : P8373588463657493384.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P8373588463657493384.f1, A179991.P8373588463657493384.a, A179991.P7533001981995731436.a] [A193044, A193044.P17935013301325074945.a]

end A179991

/-! ## A179991.P3705042289581976905

`record[2*A329723(n)-n]`
-/

namespace A179991.P3705042289581976905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A329723 n - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179991.P3705042289581976905

namespace A179991

/-- `record[2*A329723(n)-n]` -/
def P3705042289581976905.Spec : Prop :=
  ∀ n, P3705042289581976905.a n = A179991 (n + 1)

end A179991

/-! ## A179991.P286650736632461242

`A168674(n+1)-(n+2)`
-/

namespace A179991.P286650736632461242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168674 (n + 1) - (n + 2 : ℤ)

end

end A179991.P286650736632461242

namespace A179991

/-- `A168674(n+1)-(n+2)` -/
def P286650736632461242.Spec : Prop :=
  ∀ n, P286650736632461242.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P286650736632461242.correct : P286650736632461242.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P286650736632461242.a, A179991.P7533001981995731436.a] [A168674, A168674.P4972307837167662134.a, A001610, A001610.P768124038299274592.a]

end A179991

/-! ## A179991.P18401693882398918449

`A022319(n+1)-(n+3)`
-/

namespace A179991.P18401693882398918449
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022319 (n + 1) - (n + 3 : ℤ)

end

end A179991.P18401693882398918449

namespace A179991

/-- `A022319(n+1)-(n+3)` -/
def P18401693882398918449.Spec : Prop :=
  ∀ n, P18401693882398918449.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18401693882398918449.correct : P18401693882398918449.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P18401693882398918449.a, A179991.P7533001981995731436.a] [A022319, A022319.P18148402883930728064.a]

end A179991

/-! ## A179991.P360082527812265344

`2*A066982(n+1)+n`
-/

namespace A179991.P360082527812265344
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A066982 (n + 1) + (n : ℤ)

end

end A179991.P360082527812265344

namespace A179991

/-- `2*A066982(n+1)+n` -/
def P360082527812265344.Spec : Prop :=
  ∀ n, P360082527812265344.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P360082527812265344.correct : P360082527812265344.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P360082527812265344.a, A179991.P7533001981995731436.a] [A066982, A066982.P5304761987955669287.a, A000032, A000032.P8352177345629330861.a]

end A179991

/-! ## A179991.P14583379492892336847

`∑[2*A000032(n)-1]-1`
-/

namespace A179991.P14583379492892336847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A000032 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A179991.P14583379492892336847

namespace A179991

/-- `∑[2*A000032(n)-1]-1` -/
def P14583379492892336847.Spec : Prop :=
  ∀ n, P14583379492892336847.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14583379492892336847.correct : P14583379492892336847.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P14583379492892336847.f1, A179991.P14583379492892336847.a, A179991.P7533001981995731436.a] [A000032, A000032.P8352177345629330861.a]

end A179991

/-! ## A179991.P1683650864095312181

`2*(A000032(n+2)-2)-n`
-/

namespace A179991.P1683650864095312181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000032 (n + 2) - 2) - (n : ℤ)

end

end A179991.P1683650864095312181

namespace A179991

/-- `2*(A000032(n+2)-2)-n` -/
def P1683650864095312181.Spec : Prop :=
  ∀ n, P1683650864095312181.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1683650864095312181.correct : P1683650864095312181.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P1683650864095312181.a, A179991.P7533001981995731436.a] [A000032, A000032.P8352177345629330861.a]

end A179991

/-! ## A179991.P2397815014720809456

`A210678(n)+A001611(n)`
-/

namespace A179991.P2397815014720809456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210678 n + A001611 n

end

end A179991.P2397815014720809456

namespace A179991

/-- `A210678(n)+A001611(n)` -/
def P2397815014720809456.Spec : Prop :=
  ∀ n, P2397815014720809456.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2397815014720809456.correct : P2397815014720809456.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P2397815014720809456.a, A179991.P7533001981995731436.a] [A001611, A001611.P16593652898942925329.a, A210678, A210678.P13397637260736914319.a, A000045, A000045.P11838749114346432762.a]

end A179991

/-! ## A179991.P9361036617710075265

`A192979(n)+A081659(n)`
-/

namespace A179991.P9361036617710075265
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192979 n + A081659 n

end

end A179991.P9361036617710075265

namespace A179991

/-- `A192979(n)+A081659(n)` -/
def P9361036617710075265.Spec : Prop :=
  ∀ n, P9361036617710075265.a n = A179991 (n + 1)

end A179991

/-! ## A179991.P17553415826372583280

`A210731(n)+A157725(n)`
-/

namespace A179991.P17553415826372583280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210731 n + A157725 n

end

end A179991.P17553415826372583280

namespace A179991

/-- `A210731(n)+A157725(n)` -/
def P17553415826372583280.Spec : Prop :=
  ∀ n, P17553415826372583280.a n = A179991 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17553415826372583280.correct : P17553415826372583280.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179991] [A179991.P17553415826372583280.a, A179991.P7533001981995731436.a] [A157725, A157725.P13486500630838488650.a, A210731, A210731.P15806880978871814020.a, A000045, A000045.P11838749114346432762.a]

end A179991

/-!
# A179992: a(n) = a(n-1) + a(n-2) + n^2 for n >= 3, a(1)=2, and a(2)=5.

The programs for A179992, the canonical program `A179992.P2787708971613567389` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179992 has offset 1).

The definition of A179992 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-2)+(n+1)²` (program `A179992.P2787708971613567389`, by `A179992.P2787708971613567389.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179992.P2787708971613567389

`a(n-1)+a(n-2)+(n+1)²` with `a(0)=2, a(1)=5`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179992

/-- `a(n-1)+a(n-2)+(n+1)²` -/
def P2787708971613567389.Spec : Prop :=
  ∀ n, (P2787708971613567389.a n : ℤ) = A179992 (n + 1)

theorem P2787708971613567389.correct : P2787708971613567389.Spec := by
  intro n
  simp only [A179992, Nat.add_sub_cancel]

end A179992

/-! ## A179992.P5966164917601901481

`2*A022095(n+3)-6*(n+1)-13-(n+1)²`
-/

namespace A179992.P5966164917601901481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A022095 (n + 3) - (6 * (n + 1) : ℤ) - 13 - ((n + 1) ^ 2 : ℤ)

end

end A179992.P5966164917601901481

namespace A179992

/-- `2*A022095(n+3)-6*(n+1)-13-(n+1)²` -/
def P5966164917601901481.Spec : Prop :=
  ∀ n, P5966164917601901481.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5966164917601901481.correct : P5966164917601901481.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P5966164917601901481.a, A179992.P2787708971613567389.a] [A022095, A022095.P17672997871501638119.a]

end A179992

/-! ## A179992.P6471361875940280961

`ogf((2-3x+6x^2-4x^3+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))`
-/

namespace A179992.P6471361875940280961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -3, 6, -4, 1] [1, -4, 5, -1, -2, 1] n

end

end A179992.P6471361875940280961

namespace A179992

/-- `ogf((2-3x+6x^2-4x^3+x^4)/(1-4x+5x^2-x^3-2x^4+x^5))` -/
def P6471361875940280961.Spec : Prop :=
  ∀ n, P6471361875940280961.a n = A179992 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P6471361875940280961.correct : P6471361875940280961.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179992, Nat.add_sub_cancel, A179992.P6471361875940280961.a, A179992.P2787708971613567389.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A179992

/-! ## A179992.P16886143755382886700

`∑[2*n+1]+a(n-2)+a(n-1)` with `a(0)=2, a(1)=5`
-/

namespace A179992.P16886143755382886700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [2, 5] fun n a =>
  ∑ j ∈ Finset.range (n + 1), f1 j + a (n - 2) + a (n - 1)

end

end A179992.P16886143755382886700

namespace A179992

/-- `∑[2*n+1]+a(n-2)+a(n-1)` -/
def P16886143755382886700.Spec : Prop :=
  ∀ n, (P16886143755382886700.a n : ℤ) = A179992 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P16886143755382886700.correct : P16886143755382886700.Spec := by
  sequence_tactic Tactics.offset_window_closers [A179992] [A179992.P16886143755382886700.f1, A179992.P16886143755382886700.a, A179992.P2787708971613567389.a] []

end A179992

/-! ## A179992.P10986525633218593207

`∑[2*A210677(n)]+n`
-/

namespace A179992.P10986525633218593207
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A210677 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A179992.P10986525633218593207

namespace A179992

/-- `∑[2*A210677(n)]+n` -/
def P10986525633218593207.Spec : Prop :=
  ∀ n, P10986525633218593207.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10986525633218593207.correct : P10986525633218593207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P10986525633218593207.f1, A179992.P10986525633218593207.a, A179992.P2787708971613567389.a] [A210677, A210677.P3032730701818167226.a]

end A179992

/-! ## A179992.P3299507282407447254

`2*A192973(n+1)-n²`
-/

namespace A179992.P3299507282407447254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A192973 (n + 1) - (n ^ 2 : ℤ)

end

end A179992.P3299507282407447254

namespace A179992

/-- `2*A192973(n+1)-n²` -/
def P3299507282407447254.Spec : Prop :=
  ∀ n, P3299507282407447254.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3299507282407447254.correct : P3299507282407447254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P3299507282407447254.a, A179992.P2787708971613567389.a] [A192973, A192973.P13368377829101834098.a]

end A179992

/-! ## A179992.P9498381254167179034

`A212804(n)+A053808(n)`
-/

namespace A179992.P9498381254167179034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212804 n + A053808 n

end

end A179992.P9498381254167179034

namespace A179992

/-- `A212804(n)+A053808(n)` -/
def P9498381254167179034.Spec : Prop :=
  ∀ n, P9498381254167179034.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9498381254167179034.correct : P9498381254167179034.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P9498381254167179034.a, A179992.P2787708971613567389.a] [A053808, A053808.P4399199294801208470.a, A212804, A212804.P11720252403142705008.a]

end A179992

/-! ## A179992.P9468627409044142851

`A192954(n)+∑[A192960(n)]`
-/

namespace A179992.P9468627409044142851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192960 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192954 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179992.P9468627409044142851

namespace A179992

/-- `A192954(n)+∑[A192960(n)]` -/
def P9468627409044142851.Spec : Prop :=
  ∀ n, P9468627409044142851.a n = A179992 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9468627409044142851.correct : P9468627409044142851.Spec := by
  sequence_tactic Tactics.window7_closers_references [A179992] [A179992.P9468627409044142851.f1, A179992.P9468627409044142851.a, A179992.P2787708971613567389.a] [A192954, A192954.P6151483265708356681.a, A192960, A192960.P12818881350754432385.a]

end A179992

/-! ## A179992.P7745785543233393549

`A053808(n)+Δ[A000045(n)]`
-/

namespace A179992.P7745785543233393549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053808 n + (f1 (n + 1) - f1 n)

end

end A179992.P7745785543233393549

namespace A179992

/-- `A053808(n)+Δ[A000045(n)]` -/
def P7745785543233393549.Spec : Prop :=
  ∀ n, P7745785543233393549.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7745785543233393549.correct : P7745785543233393549.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P7745785543233393549.f1, A179992.P7745785543233393549.a, A179992.P2787708971613567389.a] [A000045, A000045.P11838749114346432762.a, A053808, A053808.P4399199294801208470.a]

end A179992

/-! ## A179992.P2167056716832084694

`A192961(n+1)+A192954(n)`
-/

namespace A179992.P2167056716832084694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192961 (n + 1) + A192954 n

end

end A179992.P2167056716832084694

namespace A179992

/-- `A192961(n+1)+A192954(n)` -/
def P2167056716832084694.Spec : Prop :=
  ∀ n, P2167056716832084694.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P1723020336358658448

`A210728(n)+A064551(n+3)`
-/

namespace A179992.P1723020336358658448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A210728 n + A064551 (n + 3)

end

end A179992.P1723020336358658448

namespace A179992

/-- `A210728(n)+A064551(n+3)` -/
def P1723020336358658448.Spec : Prop :=
  ∀ n, P1723020336358658448.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1723020336358658448.correct : P1723020336358658448.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P1723020336358658448.a, A179992.P2787708971613567389.a] [A064551, A064551.P14090621973476221920.a, A210728, A210728.P6040219847845149419.a, A000045, A000045.P11838749114346432762.a]

end A179992

/-! ## A179992.P9549769060647872310

`A192969(n)+∑[A192962(n+1)]`
-/

namespace A179992.P9549769060647872310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192962 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192969 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179992.P9549769060647872310

namespace A179992

/-- `A192969(n)+∑[A192962(n+1)]` -/
def P9549769060647872310.Spec : Prop :=
  ∀ n, P9549769060647872310.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P7293877123309770218

`A192962(n+1)+A192389(n+1)`
-/

namespace A179992.P7293877123309770218
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192962 (n + 1) + A192389 (n + 1)

end

end A179992.P7293877123309770218

namespace A179992

/-- `A192962(n+1)+A192389(n+1)` -/
def P7293877123309770218.Spec : Prop :=
  ∀ n, P7293877123309770218.a n = A179992 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7293877123309770218.correct : P7293877123309770218.Spec := by
  sequence_tactic Tactics.window7_closers_references [A179992] [A179992.P7293877123309770218.a, A179992.P2787708971613567389.a] [A192389, A192389.P359561817811140446.a, A192962, A192962.P1498123101962715990.a]

end A179992

/-! ## A179992.P1917361739999623383

`A192955(n+2)-A006355(n+1)`
-/

namespace A179992.P1917361739999623383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192955 (n + 2) - A006355 (n + 1)

end

end A179992.P1917361739999623383

namespace A179992

/-- `A192955(n+2)-A006355(n+1)` -/
def P1917361739999623383.Spec : Prop :=
  ∀ n, P1917361739999623383.a n = A179992 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1917361739999623383.correct : P1917361739999623383.Spec := by
  sequence_tactic Tactics.window7_closers_references [A179992] [A179992.P1917361739999623383.a, A179992.P2787708971613567389.a] [A006355, A006355.P1385237304681338080.a, A192955, A192955.P1552245814087774324.a]

end A179992

/-! ## A179992.P18331614595318754377

`Δ[A000045(n)]+∑[A001891(n+1)]`
-/

namespace A179992.P18331614595318754377
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001891 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + ∑ j ∈ Finset.range (n + 1), f2 j

end

end A179992.P18331614595318754377

namespace A179992

/-- `Δ[A000045(n)]+∑[A001891(n+1)]` -/
def P18331614595318754377.Spec : Prop :=
  ∀ n, P18331614595318754377.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P3578167683968507708

`A192952(n+1)+A192955(n+1)+n`
-/

namespace A179992.P3578167683968507708
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 (n + 1) + (A192955 (n + 1) + (n : ℤ))

end

end A179992.P3578167683968507708

namespace A179992

/-- `A192952(n+1)+A192955(n+1)+n` -/
def P3578167683968507708.Spec : Prop :=
  ∀ n, P3578167683968507708.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P7006258583673651022

`A192951(n+1)+A192957(n+1)+n`
-/

namespace A179992.P7006258583673651022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 (n + 1) + (A192957 (n + 1) + (n : ℤ))

end

end A179992.P7006258583673651022

namespace A179992

/-- `A192951(n+1)+A192957(n+1)+n` -/
def P7006258583673651022.Spec : Prop :=
  ∀ n, P7006258583673651022.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P14598559331213086615

`A192952(n+1)+A192969(n)+A192389(n)`
-/

namespace A179992.P14598559331213086615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192952 (n + 1) + (A192969 n + A192389 n)

end

end A179992.P14598559331213086615

namespace A179992

/-- `A192952(n+1)+A192969(n)+A192389(n)` -/
def P14598559331213086615.Spec : Prop :=
  ∀ n, P14598559331213086615.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P5147164120447326994

`A192951(n+1)+A192980(n)+A192954(n)`
-/

namespace A179992.P5147164120447326994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192951 (n + 1) + (A192980 n + A192954 n)

end

end A179992.P5147164120447326994

namespace A179992

/-- `A192951(n+1)+A192980(n)+A192954(n)` -/
def P5147164120447326994.Spec : Prop :=
  ∀ n, P5147164120447326994.a n = A179992 (n + 1)

end A179992

/-! ## A179992.P6578347336258967707

`A000045(n+1)+A053808(n)-A000045(n)`
-/

namespace A179992.P6578347336258967707
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (A053808 n - A000045 n)

end

end A179992.P6578347336258967707

namespace A179992

/-- `A000045(n+1)+A053808(n)-A000045(n)` -/
def P6578347336258967707.Spec : Prop :=
  ∀ n, P6578347336258967707.a n = A179992 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6578347336258967707.correct : P6578347336258967707.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179992] [A179992.P6578347336258967707.a, A179992.P2787708971613567389.a] [A000045, A000045.P11838749114346432762.a, A053808, A053808.P4399199294801208470.a]

end A179992

/-!
# A179994: a(n) = 11*a(n-2) - 8*a(n-4), starting a(0)=0, a(1)=1, a(2)=5, a(3)=12.

The programs for A179994, the canonical program `A179994.P4389664538228024520` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179994 has offset 0).

The definition of A179994 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `11*a(n-2)-8*a(n-4)` (program `A179994.P4389664538228024520`, by `A179994.P4389664538228024520.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A179994.P12655984991219293205

`ogf((x+5x^2+x^3)/(1-11x^2+8x^4))`
-/

namespace A179994.P12655984991219293205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 5, 1] [1, 0, -11, 0, 8] n

end

end A179994.P12655984991219293205

namespace A179994

/-- `ogf((x+5x^2+x^3)/(1-11x^2+8x^4))` -/
def P12655984991219293205.Spec : Prop :=
  ∀ n, P12655984991219293205.a n = A179994 n

/-- Found by the tactic `generating_function`. -/
theorem P12655984991219293205.correct : P12655984991219293205.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179994, Nat.add_sub_cancel, A179994.P12655984991219293205.a, A179994.P4389664538228024520.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A179994

/-! ## A179994.P4389664538228024520

`11*a(n-2)-8*a(n-4)` with `a(0)=0, a(1)=1, a(2)=5, a(3)=12`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179994

/-- `11*a(n-2)-8*a(n-4)` -/
def P4389664538228024520.Spec : Prop :=
  ∀ n, P4389664538228024520.a n = A179994 n

theorem P4389664538228024520.correct : P4389664538228024520.Spec := by
  intro n
  simp only [A179994]

end A179994

/-!
# A179995: Generating function A(5,t)(1+t+t^2)/(1-t)^6, where A(5,t) is an Eulerian polynomial.

The programs for A179995, the canonical program `A179995.P5783554069507565622` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179995 has offset 0).

The definition of A179995 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179995.P5783554069507565622

`ogf((1+27x+93x^2+118x^3+93x^4+27x^5+x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179995

/-- `ogf((1+27x+93x^2+118x^3+93x^4+27x^5+x^6)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P5783554069507565622.Spec : Prop :=
  ∀ n, P5783554069507565622.a n = A179995 n

theorem P5783554069507565622.correct : P5783554069507565622.Spec := by
  intro n
  simp only [A179995]

end A179995

/-! ## A179995.P508397782817181098

`A101098(1+n)+3*A000584(n)`
-/

namespace A179995.P508397782817181098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101098 (1 + n) + 3 * A000584 n

end

end A179995.P508397782817181098

namespace A179995

/-- `A101098(1+n)+3*A000584(n)` -/
def P508397782817181098.Spec : Prop :=
  ∀ n, P508397782817181098.a n = A179995 n

end A179995

/-! ## A179995.P18113020309437016038

`A008515(n)+A000584(A289207(n+1))`
-/

namespace A179995.P18113020309437016038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008515 n + A000584 (A289207 (n + 1)).toNat

end

end A179995.P18113020309437016038

namespace A179995

/-- `A008515(n)+A000584(A289207(n+1))` -/
def P18113020309437016038.Spec : Prop :=
  ∀ n, P18113020309437016038.a n = A179995 n

end A179995

/-! ## A179995.P9079657874351792838

`A000539(n+1)-A000539(A289207(n))`
-/

namespace A179995.P9079657874351792838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000539 (n + 1) - A000539 (A289207 n).toNat

end

end A179995.P9079657874351792838

namespace A179995

/-- `A000539(n+1)-A000539(A289207(n))` -/
def P9079657874351792838.Spec : Prop :=
  ∀ n, P9079657874351792838.a n = A179995 n

end A179995

/-! ## A179995.P3125930623881292459

`record[∑[(A001057(n)+1)^5]]`
-/

namespace A179995.P3125930623881292459
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001057 n + 1) ^ 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179995.P3125930623881292459

namespace A179995

/-- `record[∑[(A001057(n)+1)^5]]` -/
def P3125930623881292459.Spec : Prop :=
  ∀ n, P3125930623881292459.a n = A179995 n

end A179995

/-!
# A179996: Composite numbers n such that Sum_{k=0..q} d(k)*10^k is prime where d(k) are the q+1 distinct prime factors of n, d(0)< d(1) < ... < d(q).

The programs for A179996, there is no canonical definition to state claims against.
-/

/-! ## A179996.P17690314076546635089

`eq[A092368(n), A337535(n+1)]`
-/

namespace A179996.P17690314076546635089
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092368 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337535 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A179996.P17690314076546635089

/-! ## A179996.P8390310080809551177

`∩[A170944(n+1), A016945(n)]`
-/

namespace A179996.P8390310080809551177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179996.P8390310080809551177

/-! ## A179996.P1813815728533625887

`∩[A170944(n+1), A270545(n)]`
-/

namespace A179996.P1813815728533625887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170944 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270545 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179996.P1813815728533625887

/-! ## A179996.P13324730550188879372

`filter[A272344(3*n+1), A324917(#)]`
-/

namespace A179996.P13324730550188879372
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272344 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A324917 (f1 j).toNat = 1) n)

end

end A179996.P13324730550188879372

/-! ## A179996.P8828542431423540646

`eq[A095269(n), A212193(3*n)]-1`
-/

namespace A179996.P8828542431423540646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095269 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212193 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => f1 j = f2 j) n : ℤ) - 1

end

end A179996.P8828542431423540646

/-!
# A179998: Numbers which are members of both A000140 and A039909.

The programs for A179998, there is no canonical definition to state claims against.
-/

/-! ## A179998.P6466039876907578371

`record[gcd(A000140(1+n), A039909(n))]`
-/

namespace A179998.P6466039876907578371
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000140 (1 + n)) (A039909 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A179998.P6466039876907578371

/-! ## A179998.P6956966448661938204

`∩[A039909(n+1), Δ[A173489(n+1)]]`
-/

namespace A179998.P6956966448661938204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039909 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173489 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A179998.P6956966448661938204

/-! ## A179998.P10260699072898413212

`A039909(lt[A039951(3*(n+1)), A039950(n+1)])`
-/

namespace A179998.P10260699072898413212
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039951 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039950 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039909 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A179998.P10260699072898413212

/-!
# A179999: Length of the n-th term in the modified Look and Say sequence A110393.

The programs for A179999, the canonical program `A179999.P7874360815428025044` is in `Seq.B000.C030`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A179999 has offset 1).

The definition of A179999 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A179999.P14932260763818981239

`ogf((1+x-x^2+x^3+x^4-x^5)/(1-x-x^2+x^3-x^4+x^5))`
-/

namespace A179999.P14932260763818981239
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, 1, 1, -1] [1, -1, -1, 1, -1, 1] n

end

end A179999.P14932260763818981239

namespace A179999

/-- `ogf((1+x-x^2+x^3+x^4-x^5)/(1-x-x^2+x^3-x^4+x^5))` -/
def P14932260763818981239.Spec : Prop :=
  ∀ n, P14932260763818981239.a n = A179999 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P14932260763818981239.correct : P14932260763818981239.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A179999, Nat.add_sub_cancel, A179999.P14932260763818981239.a, A179999.P7874360815428025044.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A179999

/-! ## A179999.P7874360815428025044

`a(n-1)+a(n-2)-a(n-3)+a(n-4)-a(n-5)` with `a(0)=1, a(1)=2, a(2)=2, a(3)=4, a(4)=6, a(5)=8`

The canonical program, it is in `Seq.B000.C030`.
-/

namespace A179999

/-- `a(n-1)+a(n-2)-a(n-3)+a(n-4)-a(n-5)` -/
def P7874360815428025044.Spec : Prop :=
  ∀ n, P7874360815428025044.a n = A179999 (n + 1)

theorem P7874360815428025044.correct : P7874360815428025044.Spec := by
  intro n
  simp only [A179999, Nat.add_sub_cancel]

end A179999

/-! ## A179999.P5824432700875487723

`∑[a(n-2)+a(n-4)]` with `a(0)=1, a(1)=1, a(2)=0, a(3)=2, a(4)=2, a(5)=2`
-/

namespace A179999.P5824432700875487723
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 0, 2, 2, 2] fun n f1 =>
  f1 (n - 2) + f1 (n - 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179999.P5824432700875487723

namespace A179999

/-- `∑[a(n-2)+a(n-4)]` -/
def P5824432700875487723.Spec : Prop :=
  ∀ n, (P5824432700875487723.a n : ℤ) = A179999 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P5824432700875487723.correct : P5824432700875487723.Spec := by
  sequence_tactic Tactics.keepers_merged [A179999] [A179999.P5824432700875487723.f1, A179999.P5824432700875487723.a, A179999.P7874360815428025044.a] []

end A179999

/-! ## A179999.P8087853270326976466

`∑[A214927(n+1)+C(n, n²)]`
-/

namespace A179999.P8087853270326976466
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (n + 1) + (Nat.choose n (n ^ 2) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179999.P8087853270326976466

namespace A179999

/-- `∑[A214927(n+1)+C(n, n²)]` -/
def P8087853270326976466.Spec : Prop :=
  ∀ n, P8087853270326976466.a n = A179999 (n + 1)

end A179999

/-! ## A179999.P10095489866816597696

`A040000(n)+∑[A214927(n+1)]`
-/

namespace A179999.P10095489866816597696
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179999.P10095489866816597696

namespace A179999

/-- `A040000(n)+∑[A214927(n+1)]` -/
def P10095489866816597696.Spec : Prop :=
  ∀ n, P10095489866816597696.a n = A179999 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10095489866816597696.correct : P10095489866816597696.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179999] [A179999.P10095489866816597696.f1, A179999.P10095489866816597696.a, A179999.P7874360815428025044.a] [A040000, A040000.P13981935369101830614.a, A214927, A214927.P9563668064815521514.a]

end A179999

/-! ## A179999.P6391944510438233531

`∑[A006355(n+1-A263997(n+1))]`
-/

namespace A179999.P6391944510438233531
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006355 ((n + 1 : ℤ) - A263997 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179999.P6391944510438233531

namespace A179999

/-- `∑[A006355(n+1-A263997(n+1))]` -/
def P6391944510438233531.Spec : Prop :=
  ∀ n, P6391944510438233531.a n = A179999 (n + 1)

end A179999

/-! ## A179999.P927255765542915885

`∑[A214927(n+1)]+2-A000007(n)`
-/

namespace A179999.P927255765542915885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (2 - A000007 n)

end

end A179999.P927255765542915885

namespace A179999

/-- `∑[A214927(n+1)]+2-A000007(n)` -/
def P927255765542915885.Spec : Prop :=
  ∀ n, P927255765542915885.a n = A179999 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P927255765542915885.correct : P927255765542915885.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A179999] [A179999.P927255765542915885.f1, A179999.P927255765542915885.a, A179999.P7874360815428025044.a] [A000007, A000007.P6599383543502402472.a, A214927, A214927.P9563668064815521514.a]

end A179999

/-! ## A179999.P13232894495080362310

`∑[A214927(n+1)+A001175(n+1)%2]`
-/

namespace A179999.P13232894495080362310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (n + 1) + Int.tmod (A001175 (n + 1)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179999.P13232894495080362310

namespace A179999

/-- `∑[A214927(n+1)+A001175(n+1)%2]` -/
def P13232894495080362310.Spec : Prop :=
  ∀ n, P13232894495080362310.a n = A179999 (n + 1)

end A179999

/-! ## A179999.P15822072707705126415

`∑[A214927(n+1)+A000007(A004526(n))]`
-/

namespace A179999.P15822072707705126415
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214927 (n + 1) + A000007 (A004526 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A179999.P15822072707705126415

namespace A179999

/-- `∑[A214927(n+1)+A000007(A004526(n))]` -/
def P15822072707705126415.Spec : Prop :=
  ∀ n, P15822072707705126415.a n = A179999 (n + 1)

end A179999

/-! ## A179999.P6306652312013043139

`∑[A118658(A004526(n+1))]-A000007(n)`
-/

namespace A179999.P6306652312013043139
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118658 (A004526 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A000007 n

end

end A179999.P6306652312013043139

namespace A179999

/-- `∑[A118658(A004526(n+1))]-A000007(n)` -/
def P6306652312013043139.Spec : Prop :=
  ∀ n, P6306652312013043139.a n = A179999 (n + 1)

end A179999

