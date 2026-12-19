import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
import Seq.B000.C006
import Seq.B000.C007
import Seq.B000.C010
import Seq.B000.C011
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C015
import Seq.B000.C017
import Seq.B000.C018
import Seq.B000.C019
import Seq.B000.C020
import Seq.B000.C021
import Seq.B000.C022
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C005
import Seq.B001.C008
import Seq.B001.C009
import Seq.B001.C013
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C003
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B006.C002
import Seq.B007.C001
import Seq.B008.C000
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
import SequenceMachineLib.Triangle
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A200706: Number of n X n 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200706, there is no canonical definition to state claims against.
-/

/-! ## A200706.P15583812329359156022

`A200713(∑[4*n]+1)`
-/

namespace A200706.P15583812329359156022
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200706.P15583812329359156022

/-!
# A200707: Number of nX1 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200707, there is no canonical definition to state claims against.
-/

/-! ## A200707.P7122646888716182177

`A200763(A055999(n+4))`
-/

namespace A200707.P7122646888716182177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (A055999 (n + 4)).toNat

end

end A200707.P7122646888716182177

/-! ## A200707.P5459703135883600333

`A200713(∑[n]+1)`
-/

namespace A200707.P5459703135883600333
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200707.P5459703135883600333

/-!
# A200708: Number of nX2 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200708, there is no canonical definition to state claims against.
-/

/-! ## A200708.P516507325158024949

`A200713(∑[n+1]+2)`
-/

namespace A200708.P516507325158024949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A200708.P516507325158024949

/-! ## A200708.P3539756993223061499

`record[gcd(A049600(n), A200713(n+2))]`
-/

namespace A200708.P3539756993223061499
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049600 n) (A200713 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200708.P3539756993223061499

/-! ## A200708.P9496645823890708807

`record[A200713(Δ[A003453(n+5)])]`
-/

namespace A200708.P9496645823890708807
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200708.P9496645823890708807

/-!
# A200709: Number of n X 3 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200709, there is no canonical definition to state claims against.
-/

/-! ## A200709.P1414849423714985799

`A200713(∑[n+2]+4)`
-/

namespace A200709.P1414849423714985799
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A200709.P1414849423714985799

/-! ## A200709.P857378688099704083

`record[gcd(A049600(n+1), A200713(n+4))]`
-/

namespace A200709.P857378688099704083
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A049600 (n + 1)) (A200713 (n + 4))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200709.P857378688099704083

/-!
# A200710: Number of n X 4 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200710, there is no canonical definition to state claims against.
-/

/-! ## A200710.P13865827015555707557

`A200713(A141214(n)+7)`
-/

namespace A200710.P13865827015555707557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (A141214 n + 7).toNat

end

end A200710.P13865827015555707557

/-!
# A200711: Number of nX5 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200711, there is no canonical definition to state claims against.
-/

/-! ## A200711.P8361146415440231022

`A200713(Δ[A264443(n)])`
-/

namespace A200711.P8361146415440231022
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200713 (f1 (n + 1) - f1 n).toNat

end

end A200711.P8361146415440231022

/-!
# A200713: T(n,k)=Number of nXk 0..7 arrays with every row and column running average nondecreasing rightwards and downwards.

The programs for A200713, there is no canonical definition to state claims against.
-/

/-! ## A200713.P9572402710905649952

`A053303(A000040(n+2)-A007318(3*n+2))`
-/

namespace A200713.P9572402710905649952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053303 (A000040 (n + 2) - A007318 (3 * n + 2)).toNat

end

end A200713.P9572402710905649952

/-!
# A200714: Stolarsky representation interpreted as binary to decimal integers.

The programs for A200714, there is no canonical definition to state claims against.
-/

/-! ## A200714.P17477437804905804213

`fo[A385891(n)-1]`
-/

namespace A200714.P17477437804905804213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A385891 n - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A200714.P17477437804905804213

/-! ## A200714.P16611696056098852362

`A367306(A358654(n))`
-/

namespace A200714.P16611696056098852362
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367306 (A358654 n).toNat

end

end A200714.P16611696056098852362

/-! ## A200714.P12501091637863732728

`A358654(n)+A194801(A288117(n))`
-/

namespace A200714.P12501091637863732728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358654 n + A194801 (A288117 n).toNat

end

end A200714.P12501091637863732728

/-! ## A200714.P7000737601488506704

`A028897(A364121(n+1))`
-/

namespace A200714.P7000737601488506704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028897 (A364121 (n + 1)).toNat

end

end A200714.P7000737601488506704

/-!
# A200715: Expansion of (-3*x^2 + x - 1)/(x^3 - 3*x^2 + x - 1).

The programs for A200715, the canonical program `A200715.P3047439603085832376` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200715 has offset 0).

The definition of A200715 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-x+3x^2)/(1-x+3x^2-x^3))` (program `A200715.P3047439603085832376`, by `A200715.P3047439603085832376.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A200715.P3047439603085832376

`ogf((1-x+3x^2)/(1-x+3x^2-x^3))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200715

/-- `ogf((1-x+3x^2)/(1-x+3x^2-x^3))` -/
def P3047439603085832376.Spec : Prop :=
  ∀ n, P3047439603085832376.a n = A200715 n

theorem P3047439603085832376.correct : P3047439603085832376.Spec := by
  intro n
  simp only [A200715]

end A200715

/-! ## A200715.P14282978450634075697

`a(n-1)-3*a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200715.P14282978450634075697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  a (n - 1) - 3 * a (n - 2) + a (n - 3)

end

end A200715.P14282978450634075697

namespace A200715

/-- `a(n-1)-3*a(n-2)+a(n-3)` -/
def P14282978450634075697.Spec : Prop :=
  ∀ n, P14282978450634075697.a n = A200715 n

/-- Found by the tactic `generating_function`. -/
theorem P14282978450634075697.correct : P14282978450634075697.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200715, Nat.add_sub_cancel, A200715.P14282978450634075697.a, A200715.P3047439603085832376.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200715

/-! ## A200715.P1988979592642684724

`a(n-1)-(3*a(n-2)-a(n-3))` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200715.P1988979592642684724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  a (n - 1) - (3 * a (n - 2) - a (n - 3))

end

end A200715.P1988979592642684724

namespace A200715

/-- `a(n-1)-(3*a(n-2)-a(n-3))` -/
def P1988979592642684724.Spec : Prop :=
  ∀ n, P1988979592642684724.a n = A200715 n

/-- Found by the tactic `generating_function`. -/
theorem P1988979592642684724.correct : P1988979592642684724.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200715, Nat.add_sub_cancel, A200715.P1988979592642684724.a, A200715.P3047439603085832376.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200715

/-!
# A200716: G.f. satisfies: A(x) = (1 + x*A(x)^3) * (1 + x^2*A(x)).

The programs for A200716, there is no canonical definition to state claims against.
-/

/-! ## A200716.P9791283663801451934

`A000201(A248608(n!))`
-/

namespace A200716.P9791283663801451934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000201 (A248608 (Nat.factorial n)).toNat

end

end A200716.P9791283663801451934

/-! ## A200716.P5699512816969625257

`A328678(A008000(n))+n`
-/

namespace A200716.P5699512816969625257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328678 (A008000 n).toNat + (n : ℤ)

end

end A200716.P5699512816969625257

/-!
# A200717: G.f. satisfies: A(x) = (1 + x*A(x)^3) * (1 + x^2*A(x)^2).

The programs for A200717, there is no canonical definition to state claims against.
-/

/-! ## A200717.P15225539588588578973

`A116480(A002061(n))-1`
-/

namespace A200717.P15225539588588578973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116480 (A002061 n).toNat - 1

end

end A200717.P15225539588588578973

/-! ## A200717.P9275276304021521043

`A097992(or(n, A083882(n)))`
-/

namespace A200717.P9275276304021521043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097992 (Int.lor (n : ℤ) (A083882 n)).toNat

end

end A200717.P9275276304021521043

/-!
# A200718: G.f. satisfies A(x) = (1 + x*A(x)^2) * (1 + x^2*A(x)^6).

The programs for A200718, there is no canonical definition to state claims against.
-/

/-! ## A200718.P5326774450140387512

`A277193(A317082(n²))`
-/

namespace A200718.P5326774450140387512
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277193 (A317082 (n ^ 2)).toNat

end

end A200718.P5326774450140387512

/-! ## A200718.P8799439172986909249

`A289499(A002893(n))+1`
-/

namespace A200718.P8799439172986909249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289499 (A002893 n).toNat + 1

end

end A200718.P8799439172986909249

/-!
# A200719: G.f. satisfies A(x) = (1 + x*A(x)^2) * (1 + x^2*A(x)^5).

The programs for A200719, there is no canonical definition to state claims against.
-/

/-! ## A200719.P12507105079044693348

`A366026(n)+A007031(A358710(n))`
-/

namespace A200719.P12507105079044693348
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366026 n + A007031 (A358710 n).toNat

end

end A200719.P12507105079044693348

/-! ## A200719.P10532160792622938150

`A371788(A143571(n))+A366026(n)`
-/

namespace A200719.P10532160792622938150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371788 (A143571 n).toNat + A366026 n

end

end A200719.P10532160792622938150

/-! ## A200719.P5104201002236116596

`or(A342991(A007716(n+1)), A366026(n))`
-/

namespace A200719.P5104201002236116596
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A342991 (A007716 (n + 1)).toNat) (A366026 n)

end

end A200719.P5104201002236116596

/-! ## A200719.P5342581871884804133

`A366026(n)+A189135(A255264(3*n+4))`
-/

namespace A200719.P5342581871884804133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366026 n + A189135 (A255264 (3 * n + 4)).toNat

end

end A200719.P5342581871884804133

/-! ## A200719.P9289504871186408567

`or(A342991(A124795(2*n+5)), A366026(n))`
-/

namespace A200719.P9289504871186408567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A342991 (A124795 (2 * n + 5)).toNat) (A366026 n)

end

end A200719.P9289504871186408567

/-!
# A200723: The sum of integers k from 1 to n such that the greatest common unitary divisor of k and n is 1.

The programs for A200723, there is no canonical definition to state claims against.
-/

/-! ## A200723.P5895860727360852024

`xor(∑[n], A306268((n+1)*∏{p}[n+1, #]))`
-/

namespace A200723.P5895860727360852024
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) (A306268 ((n + 1) * (∏ p ∈ Nat.primeFactors (f2 n), p)))

end

end A200723.P5895860727360852024

/-! ## A200723.P10672285003760827338

`C(∑{p}[n+1, #^val(n+1, #)], A008472(4^n))`
-/

namespace A200723.P10672285003760827338
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) p) (A008472 (4 ^ n)).toNat

end

end A200723.P10672285003760827338

/-! ## A200723.P13547053977877321354

`C(∑{p}[n+1, #^val(n+1, #)], 2%A135957(n))`
-/

namespace A200723.P13547053977877321354
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (∑ p ∈ Nat.primeFactors (f1 n), p ^ SequenceMachineLib.valuation (n + 1) p) (Int.tmod 2 (A135957 n)).toNat

end

end A200723.P13547053977877321354

/-! ## A200723.P919908324148145419

`C(∑{p}[n+1, #]^∏{e}[n+1, #], A008472((2^n)²))`
-/

namespace A200723.P919908324148145419
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((∑ p ∈ Nat.primeFactors (f1 n), p) ^ (∏ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p)) (A008472 ((2 ^ n) ^ 2)).toNat

end

end A200723.P919908324148145419

/-! ## A200723.P13020729777894150621

`A057944(A101113(3^n))`
-/

namespace A200723.P13020729777894150621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057944 (A101113 (3 ^ n)).toNat

end

end A200723.P13020729777894150621

/-!
# A200724: Expansion of 1/(1-35*x+x^2).

The programs for A200724, the canonical program `A200724.P11551505688624773817` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200724 has offset 0).

The definition of A200724 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-35x+x^2))` (program `A200724.P11551505688624773817`, by `A200724.P11551505688624773817.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A200724.P11551505688624773817

`ogf(1/(1-35x+x^2))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200724

/-- `ogf(1/(1-35x+x^2))` -/
def P11551505688624773817.Spec : Prop :=
  ∀ n, P11551505688624773817.a n = A200724 n

theorem P11551505688624773817.correct : P11551505688624773817.Spec := by
  intro n
  simp only [A200724]

end A200724

/-! ## A200724.P10532581705136143584

`35*a(n-1)-a(n-2)` with `a(0)=1, a(1)=35`
-/

namespace A200724.P10532581705136143584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 35] fun n a =>
  35 * a (n - 1) - a (n - 2)

end

end A200724.P10532581705136143584

namespace A200724

/-- `35*a(n-1)-a(n-2)` -/
def P10532581705136143584.Spec : Prop :=
  ∀ n, P10532581705136143584.a n = A200724 n

/-- Found by the tactic `generating_function`. -/
theorem P10532581705136143584.correct : P10532581705136143584.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200724, Nat.add_sub_cancel, A200724.P10532581705136143584.a, A200724.P11551505688624773817.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A200724

/-! ## A200724.P11776335164440993799

`(a(n-1)²-1)/a(n-2)` with `a(0)=1, a(1)=35`
-/

namespace A200724.P11776335164440993799
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 35] fun n a =>
  (a (n - 1) ^ 2 - 1) / a (n - 2)

end

end A200724.P11776335164440993799

namespace A200724

/-- `(a(n-1)²-1)/a(n-2)` -/
def P11776335164440993799.Spec : Prop :=
  ∀ n, P11776335164440993799.a n = (A200724 n : ℚ)

end A200724

/-!
# A200725: G.f. A(x) satisfies A(x) = (1+x^2)*(1 + x*A(x)^3).

The programs for A200725, there is no canonical definition to state claims against.
-/

/-! ## A200725.P8532662224425884552

`A255906(n)-A061558(A139398(n))`
-/

namespace A200725.P8532662224425884552
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A255906 n - A061558 (A139398 n).toNat

end

end A200725.P8532662224425884552

/-! ## A200725.P12692049858082383801

`A345439(∑[(2-3/(n+1))*4*a(n-1)])` with `a(0)=2, a(1)=2`
-/

namespace A200725.P12692049858082383801
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [2, 2] fun n f1 =>
  (2 - 3 / (n + 1 : ℚ)) * (4 * f1 (n - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345439 (SequenceMachineLib.roundAway (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A200725.P12692049858082383801

/-!
# A200726: Define a map f from primes to integers mod 4 by f(p) = 0,1,3,2,1 according as p == 1,2,3,4,0 mod 5; a(n) = Sum_{all primes p} v_p(n)*f(p), where v_p(n) is the exponent of the highest power of p dividing n.

The programs for A200726, there is no canonical definition to state claims against.
-/

/-! ## A200726.P10084686015855534428

`A053836(A346105(n+1))%4`
-/

namespace A200726.P10084686015855534428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A053836 (A346105 (n + 1)).toNat) 4

end

end A200726.P10084686015855534428

/-!
# A200727: Number of partitions of n such that the number of parts is not divisible by the greatest part.

The programs for A200727, there is no canonical definition to state claims against.
-/

/-! ## A200727.P15953639306705240744

`Δ[A000070(n)]-A168659(n+1)`
-/

namespace A200727.P15953639306705240744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A168659 (n + 1)

end

end A200727.P15953639306705240744

/-! ## A200727.P2964044597099401073

`record[A035363(n)]-A168659(n+1)`
-/

namespace A200727.P2964044597099401073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A168659 (n + 1)

end

end A200727.P2964044597099401073

/-! ## A200727.P9144818762853826364

`record[A035444(n)]-A168659(n+1)`
-/

namespace A200727.P9144818762853826364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A168659 (n + 1)

end

end A200727.P9144818762853826364

/-! ## A200727.P5090743511996614430

`record[A114099(n)]-A168659(n+1)`
-/

namespace A200727.P5090743511996614430
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A168659 (n + 1)

end

end A200727.P5090743511996614430

/-! ## A200727.P10436143054436179272

`A000041(n+1)-A168659(n+1)`
-/

namespace A200727.P10436143054436179272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A168659 (n + 1)

end

end A200727.P10436143054436179272

/-! ## A200727.P14793753256152003273

`record[A299200(n+1)]-A168659(n+1)`
-/

namespace A200727.P14793753256152003273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299200 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A168659 (n + 1)

end

end A200727.P14793753256152003273

/-! ## A200727.P11144011249851685378

`A064173(n+1)+A064174(n+1)-A168659(n+1)`
-/

namespace A200727.P11144011249851685378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064173 (n + 1) + (A064174 (n + 1) - A168659 (n + 1))

end

end A200727.P11144011249851685378

/-!
# A200731: G.f. satisfies: A(x) = (1 + x*A(x)^3) * (1 + x^2*A(x)^6).

The programs for A200731, the canonical program `A200731.P15540847701771197628` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200731 has offset 0).

The definition of A200731 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200731.P15540847701771197628

`1/(3*n+1)*∑{#}[floor(n/2), C(3*n+1, #)*C(3*n+1, n-2*#)]`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200731

/-- `1/(3*n+1)*∑{#}[floor(n/2), C(3*n+1, #)*C(3*n+1, n-2*#)]` -/
def P15540847701771197628.Spec : Prop :=
  ∀ n, P15540847701771197628.a n = (A200731 n : ℚ)

end A200731

/-! ## A200731.P3292490940214203159

`A262082(∑[n+3]+n+3)`
-/

namespace A200731.P3292490940214203159
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262082 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 3))

end

end A200731.P3292490940214203159

namespace A200731

/-- `A262082(∑[n+3]+n+3)` -/
def P3292490940214203159.Spec : Prop :=
  ∀ n, P3292490940214203159.a n = A200731 n

end A200731

/-!
# A200732: Primes of the form 4*n^3-5.

The programs for A200732, there is no canonical definition to state claims against.
-/

/-! ## A200732.P6454834625854590921

`p?[4*n^3-5]`
-/

namespace A200732.P6454834625854590921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n ^ 3 : ℤ) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A200732.P6454834625854590921

/-!
# A200733: Primes of the form 4*n^3-7.

The programs for A200733, there is no canonical definition to state claims against.
-/

/-! ## A200733.P9091930095702461901

`p?[4*n^3-7]`
-/

namespace A200733.P9091930095702461901
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n ^ 3 : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A200733.P9091930095702461901

/-! ## A200733.P10672569721175051872

`round(sqrt(p?[(n+1)*(2*(n+1))²-7]²+1))`
-/

namespace A200733.P10672569721175051872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (2 * (n + 1)) ^ 2 : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) ^ 2 + 1 : ℝ))

end

end A200733.P10672569721175051872

/-! ## A200733.P1262340117521844234

`p?[n*(2*n)²-7]-A026830(n)`
-/

namespace A200733.P1262340117521844234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n * (2 * n) ^ 2 : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - A026830 n

end

end A200733.P1262340117521844234

/-!
# A200734: Primes of the form 4*n^3-9.

The programs for A200734, there is no canonical definition to state claims against.
-/

/-! ## A200734.P9205886490946628767

`p?[4*n^3-9]`
-/

namespace A200734.P9205886490946628767
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * n ^ 3 : ℤ) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A200734.P9205886490946628767

/-! ## A200734.P3581028546570368555

`or(1, p?[A317614(n+1)-9])`
-/

namespace A200734.P3581028546570368555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317614 (n + 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A200734.P3581028546570368555

/-! ## A200734.P11688636576699405507

`record[p?[n²*A025480(n)-9]]`
-/

namespace A200734.P11688636576699405507
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ 2 : ℤ) * A025480 n - 9

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200734.P11688636576699405507

/-! ## A200734.P9326916791345273459

`A007318(∑[n])*p?[A317614(n+1)-9]`
-/

namespace A200734.P9326916791345273459
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317614 (n + 1) - 9

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 (∑ j ∈ Finset.range (n + 1), f1 j) * f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

end

end A200734.P9326916791345273459

/-! ## A200734.P7500064704329660838

`p?[A317614(n+1)-9]/A007318(floor(n/12))`
-/

namespace A200734.P7500064704329660838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317614 (n + 1) - 9

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ) / (A007318 ⌊(n : ℚ) / 12⌋.toNat : ℚ)

end

end A200734.P7500064704329660838

/-!
# A200736: Primes of the form 5*n^3-4.

The programs for A200736, there is no canonical definition to state claims against.
-/

/-! ## A200736.P10074042536392884352

`p?[5*n^3-4]`
-/

namespace A200736.P10074042536392884352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n ^ 3 : ℤ) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A200736.P10074042536392884352

/-!
# A200737: Table of numbers of the form v*w + w*u + u*v with 1 <= u <= v <= w <= n, with repetitions.

The programs for A200737, there is no canonical definition to state claims against.
-/

/-! ## A200737.P14357776579377390392

`A200741(n+1)%A159234(n+1)`
-/

namespace A200737.P14357776579377390392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A200741 (n + 1)) (A159234 (n + 1))

end

end A200737.P14357776579377390392

/-! ## A200737.P4641463389416898219

`A000034(6*n²)*A200741(n+1)`
-/

namespace A200737.P4641463389416898219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (6 * n ^ 2) * A200741 (n + 1)

end

end A200737.P4641463389416898219

/-! ## A200737.P7839032065726444315

`A200741(n+1)^A034435(n+1)!`
-/

namespace A200737.P7839032065726444315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200741 (n + 1) ^ Nat.factorial (A034435 (n + 1)).toNat

end

end A200737.P7839032065726444315

/-! ## A200737.P6166900389731974594

`A200741(n+1)+A175676(A005897(n))`
-/

namespace A200737.P6166900389731974594
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200741 (n + 1) + A175676 (A005897 n).toNat

end

end A200737.P6166900389731974594

/-!
# A200738: Greatest number such that in the triangle A200737 the first terms in row n coincide with row n+1.

The programs for A200738, there is no canonical definition to state claims against.
-/

/-! ## A200738.P238579865282722228

`eq[1, Δ[A008624(A025050(n+1))]]`
-/

namespace A200738.P238579865282722228
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A025050 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A200738.P238579865282722228

/-! ## A200738.P10829009318054285318

`∑[A066955(2*(n+2))+A066955(2*n+5)]`
-/

namespace A200738.P10829009318054285318
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066955 (2 * (n + 2)) + A066955 (2 * n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A200738.P10829009318054285318

/-! ## A200738.P13051216540239858221

`A323162(A004396(A274761(n)))+A096182(n+1)`
-/

namespace A200738.P13051216540239858221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323162 (A004396 (A274761 n).toNat).toNat + A096182 (n + 1)

end

end A200738.P13051216540239858221

/-! ## A200738.P13351068994322514881

`A374243(n+5)+A122287(A000217(n))`
-/

namespace A200738.P13351068994322514881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374243 (n + 5) + A122287 (A000217 n).toNat

end

end A200738.P13351068994322514881

/-! ## A200738.P926776058256657102

`A036604(n+1)+A011655(A032533(n+1)²)`
-/

namespace A200738.P926776058256657102
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036604 (n + 1) + A011655 (A032533 (n + 1) ^ 2).toNat

end

end A200738.P926776058256657102

/-!
# A200739: Expansion of (-x^2+5*x-1)/(x^3-x^2+5*x-1).

The programs for A200739, the canonical program `A200739.P4416501429605904473` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200739 has offset 0).

The definition of A200739 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-5x+x^2)/(1-5x+x^2-x^3))` (program `A200739.P4416501429605904473`, by `A200739.P4416501429605904473.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A200739.P4416501429605904473

`ogf((1-5x+x^2)/(1-5x+x^2-x^3))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200739

/-- `ogf((1-5x+x^2)/(1-5x+x^2-x^3))` -/
def P4416501429605904473.Spec : Prop :=
  ∀ n, P4416501429605904473.a n = A200739 n

theorem P4416501429605904473.correct : P4416501429605904473.Spec := by
  intro n
  simp only [A200739]

end A200739

/-! ## A200739.P13554581265731465843

`5*a(n-1)+a(n-3)-a(n-2)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200739.P13554581265731465843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  5 * a (n - 1) + (a (n - 3) - a (n - 2))

end

end A200739.P13554581265731465843

namespace A200739

/-- `5*a(n-1)+a(n-3)-a(n-2)` -/
def P13554581265731465843.Spec : Prop :=
  ∀ n, P13554581265731465843.a n = A200739 n

/-- Found by the tactic `generating_function`. -/
theorem P13554581265731465843.correct : P13554581265731465843.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200739, Nat.add_sub_cancel, A200739.P13554581265731465843.a, A200739.P4416501429605904473.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200739

/-! ## A200739.P17946892508595981310

`a(n-3)-(a(n-2)-5*a(n-1))` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200739.P17946892508595981310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  a (n - 3) - (a (n - 2) - 5 * a (n - 1))

end

end A200739.P17946892508595981310

namespace A200739

/-- `a(n-3)-(a(n-2)-5*a(n-1))` -/
def P17946892508595981310.Spec : Prop :=
  ∀ n, P17946892508595981310.a n = A200739 n

/-- Found by the tactic `generating_function`. -/
theorem P17946892508595981310.correct : P17946892508595981310.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200739, Nat.add_sub_cancel, A200739.P17946892508595981310.a, A200739.P4416501429605904473.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200739

/-! ## A200739.P13204017517055789168

`A314770(a(n-1))` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200739.P13204017517055789168
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A314770 (a (n - 1)).toNat

end

end A200739.P13204017517055789168

namespace A200739

/-- `A314770(a(n-1))` -/
def P13204017517055789168.Spec : Prop :=
  ∀ n, P13204017517055789168.a n = A200739 n

end A200739

/-!
# A200740: Generating function satisfies A(x)=1-xA(x)+2x(A(x))^2-x^2(A(x))^3+x^2(A(x))^4.

The programs for A200740, there is no canonical definition to state claims against.
-/

/-! ## A200740.P9010730390081067262

`A370441(n+1)+A046660(A075834(n))`
-/

namespace A200740.P9010730390081067262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370441 (n + 1) + A046660 (A075834 n).toNat

end

end A200740.P9010730390081067262

/-! ## A200740.P13581825201349445733

`A370441(n+1)+A244315(A014384(n))`
-/

namespace A200740.P13581825201349445733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370441 (n + 1) + A244315 (A014384 n).toNat

end

end A200740.P13581825201349445733

/-! ## A200740.P17032847073210513033

`A370441(n+1)-A238133(A291113(n))`
-/

namespace A200740.P17032847073210513033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370441 (n + 1) - A238133 (A291113 n).toNat

end

end A200740.P17032847073210513033

/-!
# A200743: Divide integers 1..n into two sets, minimizing the difference of their products. This sequence is the smaller product.

The programs for A200743, there is no canonical definition to state claims against.
-/

/-! ## A200743.P2287324660124312068

`A200744(n+1)-A038667(n+1)`
-/

namespace A200743.P2287324660124312068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200744 (n + 1) - A038667 (n + 1)

end

end A200743.P2287324660124312068

/-! ## A200743.P9189462254706564634

`A127180(n+1)-A200744(n+1)`
-/

namespace A200743.P9189462254706564634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127180 (n + 1) - A200744 (n + 1)

end

end A200743.P9189462254706564634

/-! ## A200743.P12398909799082368359

`(A127180(n+1)-A038667(n+1))/2`
-/

namespace A200743.P12398909799082368359
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127180 (n + 1) - A038667 (n + 1) : ℚ) / 2

end

end A200743.P12398909799082368359

/-! ## A200743.P8535489843427470359

`∏[n+1]/A200744(n+1)`
-/

namespace A200743.P8535489843427470359
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((∏ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℚ) / (A200744 (n + 1) : ℚ)

end

end A200743.P8535489843427470359

/-!
# A200744: Divide integers 1..n into two sets, minimizing the difference of their products. This sequence is the larger product.

The programs for A200744, there is no canonical definition to state claims against.
-/

/-! ## A200744.P15410117688617042795

`A038667(n+1)+A200743(n+1)`
-/

namespace A200744.P15410117688617042795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038667 (n + 1) + A200743 (n + 1)

end

end A200744.P15410117688617042795

/-! ## A200744.P4423647345406459518

`A127180(n+1)-A200743(n+1)`
-/

namespace A200744.P4423647345406459518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127180 (n + 1) - A200743 (n + 1)

end

end A200744.P4423647345406459518

/-! ## A200744.P5438509816075336738

`(A038667(n+1)+A127180(n+1))/2`
-/

namespace A200744.P5438509816075336738
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038667 (n + 1) + A127180 (n + 1) : ℚ) / 2

end

end A200744.P5438509816075336738

/-! ## A200744.P14876320465995522217

`record[A047920(n)]/A200743(n+1)`
-/

namespace A200744.P14876320465995522217
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A200743 (n + 1) : ℚ)

end

end A200744.P14876320465995522217

/-! ## A200744.P14555804782386633639

`record[A098361(n)]/A200743(n+1)`
-/

namespace A200744.P14555804782386633639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098361 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A200743 (n + 1) : ℚ)

end

end A200744.P14555804782386633639

/-! ## A200744.P6189006546800577567

`A000142(n+1)/A200743(n+1)`
-/

namespace A200744.P6189006546800577567
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000142 (n + 1) : ℚ) / (A200743 (n + 1) : ℚ)

end

end A200744.P6189006546800577567

/-! ## A200744.P8655936839691592337

`record[A094310(n+1)]/A200743(n+1)`
-/

namespace A200744.P8655936839691592337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094310 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A200743 (n + 1) : ℚ)

end

end A200744.P8655936839691592337

/-!
# A200745: Number of partitions of n into distinct non-divisors of n.

The programs for A200745, there is no canonical definition to state claims against.
-/

/-! ## A200745.P8761612244575789341

`A240600(A332001(n))`
-/

namespace A200745.P8761612244575789341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240600 (A332001 n).toNat

end

end A200745.P8761612244575789341

/-! ## A200745.P6304059406734901480

`A003056(A003056(A332001(n)²))`
-/

namespace A200745.P6304059406734901480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A003056 (A332001 n ^ 2).toNat).toNat

end

end A200745.P6304059406734901480

/-! ## A200745.P632981357969880546

`A048766(A004396(A332001(n)²))`
-/

namespace A200745.P632981357969880546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A004396 (A332001 n ^ 2).toNat).toNat

end

end A200745.P632981357969880546

/-! ## A200745.P37885094603311986

`A269381(A098743(n)%A084959(n+1))`
-/

namespace A200745.P37885094603311986
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269381 (Int.tmod (A098743 n) (A084959 (n + 1))).toNat

end

end A200745.P37885094603311986

/-! ## A200745.P11158954047370551577

`and(A341450(A213030(n)), A341450(n))`
-/

namespace A200745.P11158954047370551577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A341450 (A213030 n).toNat) (A341450 n)

end

end A200745.P11158954047370551577

/-!
# A200746: Completely multiplicative function with a(prime(k)) = prime(k)*prime(k-1), a(2) = 2.

The programs for A200746, the canonical program `A200746.P16661720704137132554` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200746 has offset 1).

The definition of A200746 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200746.P16661720704137132554

`(n+1)*A064989(n+1)`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A200746

/-- `(n+1)*A064989(n+1)` -/
def P16661720704137132554.Spec : Prop :=
  ∀ n, P16661720704137132554.a n = A200746 (n + 1)

theorem P16661720704137132554.correct : P16661720704137132554.Spec := by
  intro n
  simp only [A200746, Nat.add_sub_cancel]

end A200746

/-! ## A200746.P5411742579940433417

`(1+n)*abs(A290099(1+n))`
-/

namespace A200746.P5411742579940433417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * |A290099 (1 + n)|

end

end A200746.P5411742579940433417

namespace A200746

/-- `(1+n)*abs(A290099(1+n))` -/
def P5411742579940433417.Spec : Prop :=
  ∀ n, P5411742579940433417.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P6220724207574130218

`(1+n)*∑{d}[n+1, A349127(#)]`
-/

namespace A200746.P6220724207574130218
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 + n : ℤ) * (∑ d ∈ Nat.divisors (f1 n), A349127 d)

end

end A200746.P6220724207574130218

namespace A200746

/-- `(1+n)*∑{d}[n+1, A349127(#)]` -/
def P6220724207574130218.Spec : Prop :=
  ∀ n, P6220724207574130218.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P16189064438268678059

`(n+1)*A252463((n+1)/2^val(n+1, 2))`
-/

namespace A200746.P16189064438268678059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A252463 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ))).toNat

end

end A200746.P16189064438268678059

namespace A200746

/-- `(n+1)*A252463((n+1)/2^val(n+1, 2))` -/
def P16189064438268678059.Spec : Prop :=
  ∀ n, P16189064438268678059.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P2303137020625334580

`(n+1)*A252463((n+1)/and(n+1, -(n+1)))`
-/

namespace A200746.P2303137020625334580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A252463 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (Int.land (n + 1 : ℤ) (-(n + 1 : ℤ)) : ℚ))).toNat

end

end A200746.P2303137020625334580

namespace A200746

/-- `(n+1)*A252463((n+1)/and(n+1, -(n+1)))` -/
def P2303137020625334580.Spec : Prop :=
  ∀ n, P2303137020625334580.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P17433589919428361716

`(n+1)*A064216(floor(n/(xor(n, n+1)+1))+1)`
-/

namespace A200746.P17433589919428361716
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A064216 (⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋ + 1).toNat

end

end A200746.P17433589919428361716

namespace A200746

/-- `(n+1)*A064216(floor(n/(xor(n, n+1)+1))+1)` -/
def P17433589919428361716.Spec : Prop :=
  ∀ n, P17433589919428361716.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P13700879825312350656

`(n+1)*A064216(A003602(n+1))`
-/

namespace A200746.P13700879825312350656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A064216 (A003602 (n + 1)).toNat

end

end A200746.P13700879825312350656

namespace A200746

/-- `(n+1)*A064216(A003602(n+1))` -/
def P13700879825312350656.Spec : Prop :=
  ∀ n, P13700879825312350656.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P15713584218291133486

`(n+1)*A079707(A000265(n+1))`
-/

namespace A200746.P15713584218291133486
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A079707 (A000265 (n + 1)).toNat

end

end A200746.P15713584218291133486

namespace A200746

/-- `(n+1)*A079707(A000265(n+1))` -/
def P15713584218291133486.Spec : Prop :=
  ∀ n, P15713584218291133486.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P2238863446636152583

`(n+1)*A064216(A025480(n)+1)`
-/

namespace A200746.P2238863446636152583
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A064216 (A025480 n + 1).toNat

end

end A200746.P2238863446636152583

namespace A200746

/-- `(n+1)*A064216(A025480(n)+1)` -/
def P2238863446636152583.Spec : Prop :=
  ∀ n, P2238863446636152583.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P3296636040488435482

`(n+1)*A266645(A268674(n+1))`
-/

namespace A200746.P3296636040488435482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A266645 (A268674 (n + 1)).toNat

end

end A200746.P3296636040488435482

namespace A200746

/-- `(n+1)*A266645(A268674(n+1))` -/
def P3296636040488435482.Spec : Prop :=
  ∀ n, P3296636040488435482.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P12787963210338353727

`(n+1)*A353749(n+1)/Δ[A005728(n)]`
-/

namespace A200746.P12787963210338353727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A353749 (n + 1) : ℚ) / (f1 (n + 1) - f1 n : ℚ))

end

end A200746.P12787963210338353727

namespace A200746

/-- `(n+1)*A353749(n+1)/Δ[A005728(n)]` -/
def P12787963210338353727.Spec : Prop :=
  ∀ n, P12787963210338353727.a n = (A200746 (n + 1) : ℚ)

end A200746

/-! ## A200746.P9310229557147069496

`(A349126(n+1)-A349125(n+1))*(n+1)`
-/

namespace A200746.P9310229557147069496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A349126 (n + 1) - A349125 (n + 1)) * (n + 1 : ℤ)

end

end A200746.P9310229557147069496

namespace A200746

/-- `(A349126(n+1)-A349125(n+1))*(n+1)` -/
def P9310229557147069496.Spec : Prop :=
  ∀ n, P9310229557147069496.a n = A200746 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P9310229557147069496.correct : P9310229557147069496.Spec := by
  intro n
  simp only [A200746, Nat.add_sub_cancel, A200746.P9310229557147069496.a, A200746.P16661720704137132554.a, A064989, A064989.P2068368621474667966.f1, A064989.P2068368621474667966.a, A349125, A349125.P4936637679341869880.a, A349126, A349126.P8045301494363547831.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A008578, A008578.P3639467937083264764.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, A158611, A158611.P9275629407611603775.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A200746

/-! ## A200746.P15763286308803876650

`(n+1)*A319627(n+1)*A330749(n+1)`
-/

namespace A200746.P15763286308803876650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A319627 (n + 1) * A330749 (n + 1))

end

end A200746.P15763286308803876650

namespace A200746

/-- `(n+1)*A319627(n+1)*A330749(n+1)` -/
def P15763286308803876650.Spec : Prop :=
  ∀ n, P15763286308803876650.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P17499292280926557953

`(n+1)/A000010(n+1)*A353749(n+1)`
-/

namespace A200746.P17499292280926557953
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A000010 (n + 1) : ℚ) * (A353749 (n + 1) : ℚ)

end

end A200746.P17499292280926557953

namespace A200746

/-- `(n+1)/A000010(n+1)*A353749(n+1)` -/
def P17499292280926557953.Spec : Prop :=
  ∀ n, P17499292280926557953.a n = (A200746 (n + 1) : ℚ)

end A200746

/-! ## A200746.P11578670735742674657

`∑{d}[n+1, A342662(#)*A349125((n+1)/#)]`
-/

namespace A200746.P11578670735742674657
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A342662 d * A349125 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A200746.P11578670735742674657

namespace A200746

/-- `∑{d}[n+1, A342662(#)*A349125((n+1)/#)]` -/
def P11578670735742674657.Spec : Prop :=
  ∀ n, P11578670735742674657.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P13879330904653912991

`∑{d}[n+1, A342661(#)*A349343((n+1)/#)]`
-/

namespace A200746.P13879330904653912991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A342661 d * A349343 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A200746.P13879330904653912991

namespace A200746

/-- `∑{d}[n+1, A342661(#)*A349343((n+1)/#)]` -/
def P13879330904653912991.Spec : Prop :=
  ∀ n, P13879330904653912991.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P14961776262249463

`(n+1)*A353749(n+1)/(1-A051953(n+1)+n)`
-/

namespace A200746.P14961776262249463
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A353749 (n + 1) : ℚ) / (1 - A051953 (n + 1) + (n : ℤ) : ℚ))

end

end A200746.P14961776262249463

namespace A200746

/-- `(n+1)*A353749(n+1)/(1-A051953(n+1)+n)` -/
def P14961776262249463.Spec : Prop :=
  ∀ n, P14961776262249463.a n = (A200746 (n + 1) : ℚ)

end A200746

/-! ## A200746.P12047465202861711255

`(n+1)*A353749(n+1)/(A353643(n+1)*A353644(n+1))`
-/

namespace A200746.P12047465202861711255
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) * ((A353749 (n + 1) : ℚ) / (A353643 (n + 1) * A353644 (n + 1) : ℚ))

end

end A200746.P12047465202861711255

namespace A200746

/-- `(n+1)*A353749(n+1)/(A353643(n+1)*A353644(n+1))` -/
def P12047465202861711255.Spec : Prop :=
  ∀ n, P12047465202861711255.a n = (A200746 (n + 1) : ℚ)

end A200746

/-! ## A200746.P8956723939128009106

`(n+1)*A252463(A353412(2*(n+1)))`
-/

namespace A200746.P8956723939128009106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A252463 (A353412 (2 * (n + 1))).toNat

end

end A200746.P8956723939128009106

namespace A200746

/-- `(n+1)*A252463(A353412(2*(n+1)))` -/
def P8956723939128009106.Spec : Prop :=
  ∀ n, P8956723939128009106.a n = A200746 (n + 1)

end A200746

/-! ## A200746.P16973064774053523446

`(n+1)*A285728(2*(n+1))`
-/

namespace A200746.P16973064774053523446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A285728 (2 * (n + 1))

end

end A200746.P16973064774053523446

namespace A200746

/-- `(n+1)*A285728(2*(n+1))` -/
def P16973064774053523446.Spec : Prop :=
  ∀ n, P16973064774053523446.a n = A200746 (n + 1)

end A200746

/-!
# A200747: Number of iterations of A034968 required to reach 1.

The programs for A200747, the canonical program `A200747.P11630639323719651133` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200747 has offset 1).

The definition of A200747 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200747.P11630639323719651133

`a(A034968(1+n)-1)+1` with `a(0)=0`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A200747

/-- `a(A034968(1+n)-1)+1` -/
def P11630639323719651133.Spec : Prop :=
  ∀ n, (P11630639323719651133.a n : ℤ) = A200747 (n + 1)

theorem P11630639323719651133.correct : P11630639323719651133.Spec := by
  intro n
  simp only [A200747, Nat.add_sub_cancel]

end A200747

/-! ## A200747.P2396206939965552976

`a(n-A219651(n+1))+1` with `a(0)=0`
-/

namespace A200747.P2396206939965552976
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a ((n : ℤ) - A219651 (n + 1)).toNat + 1

end

end A200747.P2396206939965552976

namespace A200747

/-- `a(n-A219651(n+1))+1` -/
def P2396206939965552976.Spec : Prop :=
  ∀ n, (P2396206939965552976.a n : ℤ) = A200747 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P2396206939965552976.correct : P2396206939965552976.Spec := by
  intro n
  simp only [A200747, Nat.add_sub_cancel, A200747.P2396206939965552976.a, A200747.P11630639323719651133.a, A034968, A034968.P11463317321541393924.a, A219651, A219651.P5835350949150730882.a, A099563, A099563.P5019841788924108469.f2, A099563.P5019841788924108469.f1, A099563.P5019841788924108469.f4, A099563.P5019841788924108469.f3, A099563.P5019841788924108469.a, A257687, A257687.P7012285749589745258.a, A084558, A084558.P8374569854218058976.a, A090529, A090529.P4680555822996673914.f1, A090529.P4680555822996673914.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A200747

/-! ## A200747.P10600303858206361028

`A005496(a(n-A219651(n+1)))` with `a(0)=0`
-/

namespace A200747.P10600303858206361028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A005496 (a ((n : ℤ) - A219651 (n + 1)).toNat).toNat

end

end A200747.P10600303858206361028

namespace A200747

/-- `A005496(a(n-A219651(n+1)))` -/
def P10600303858206361028.Spec : Prop :=
  ∀ n, P10600303858206361028.a n = A200747 (n + 1)

end A200747

/-! ## A200747.P8408538239284674487

`A215366(a(n-A219651(n+1)))` with `a(0)=0`
-/

namespace A200747.P8408538239284674487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A215366 (a ((n : ℤ) - A219651 (n + 1)).toNat).toNat

end

end A200747.P8408538239284674487

namespace A200747

/-- `A215366(a(n-A219651(n+1)))` -/
def P8408538239284674487.Spec : Prop :=
  ∀ n, P8408538239284674487.a n = A200747 (n + 1)

end A200747

/-! ## A200747.P6778113476719277763

`a(A139365(A220655(n+2))-1)+1` with `a(0)=0`
-/

namespace A200747.P6778113476719277763
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (A139365 (A220655 (n + 2)).toNat - 1).toNat + 1

end

end A200747.P6778113476719277763

namespace A200747

/-- `a(A139365(A220655(n+2))-1)+1` -/
def P6778113476719277763.Spec : Prop :=
  ∀ n, (P6778113476719277763.a n : ℤ) = A200747 (n + 1)

end A200747

/-!
# A200748: Smallest number requiring n terms to be expressed as a sum of factorials.

The programs for A200748, the canonical program `A200748.P9894556090439625934` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200748 has offset 0).

The definition of A200748 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200748.P9894556090439625934

`A051683(n+1)-1`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A200748

/-- `A051683(n+1)-1` -/
def P9894556090439625934.Spec : Prop :=
  ∀ n, P9894556090439625934.a n = A200748 n

theorem P9894556090439625934.correct : P9894556090439625934.Spec := by
  intro n
  simp only [A200748]

end A200748

/-! ## A200748.P13150090429928964698

`∑[round(sqrt(2*n))!]-1`
-/

namespace A200748.P13150090429928964698
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1

end

end A200748.P13150090429928964698

namespace A200748

/-- `∑[round(sqrt(2*n))!]-1` -/
def P13150090429928964698.Spec : Prop :=
  ∀ n, P13150090429928964698.a n = A200748 n

end A200748

/-! ## A200748.P11499448474068250659

`a(n-1)+round(sqrt(2*n))!` with `a(0)=0`
-/

namespace A200748.P11499448474068250659
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0] fun n a =>
  a (n - 1) + Nat.factorial (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

end

end A200748.P11499448474068250659

namespace A200748

/-- `a(n-1)+round(sqrt(2*n))!` -/
def P11499448474068250659.Spec : Prop :=
  ∀ n, (P11499448474068250659.a n : ℤ) = A200748 n

end A200748

/-! ## A200748.P5271696002615192007

`(col(n)+1)*(row(n)+1)!-1`
-/

namespace A200748.P5271696002615192007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.triCol n + 1) * Nat.factorial (SequenceMachineLib.triRow n + 1) : ℤ) - 1

end

end A200748.P5271696002615192007

namespace A200748

/-- `(col(n)+1)*(row(n)+1)!-1` -/
def P5271696002615192007.Spec : Prop :=
  ∀ n, P5271696002615192007.a n = A200748 n

/-- Found by the tactic `unfold_references`. -/
theorem P5271696002615192007.correct : P5271696002615192007.Spec := by
  intro n
  simp only [A200748, Nat.add_sub_cancel, A200748.P5271696002615192007.a, A200748.P9894556090439625934.a, A051683, A051683.P10231824397598348514.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A200748

/-! ## A200748.P14138086591691811111

`record[A324225(n+1)-1]`
-/

namespace A200748.P14138086591691811111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324225 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200748.P14138086591691811111

namespace A200748

/-- `record[A324225(n+1)-1]` -/
def P14138086591691811111.Spec : Prop :=
  ∀ n, P14138086591691811111.a n = A200748 n

end A200748

/-! ## A200748.P17200510956369133500

`∑[A000142(round(sqrt(2*n)))]-1`
-/

namespace A200748.P17200510956369133500
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A200748.P17200510956369133500

namespace A200748

/-- `∑[A000142(round(sqrt(2*n)))]-1` -/
def P17200510956369133500.Spec : Prop :=
  ∀ n, P17200510956369133500.a n = A200748 n

end A200748

/-! ## A200748.P6847482574691253778

`A162608(A007401(n+1))-1`
-/

namespace A200748.P6847482574691253778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162608 (A007401 (n + 1)).toNat - 1

end

end A200748.P6847482574691253778

namespace A200748

/-- `A162608(A007401(n+1))-1` -/
def P6847482574691253778.Spec : Prop :=
  ∀ n, P6847482574691253778.a n = A200748 n

end A200748

/-! ## A200748.P9388485923374104016

`A324225(A004202(n+1))-1`
-/

namespace A200748.P9388485923374104016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324225 (A004202 (n + 1)).toNat - 1

end

end A200748.P9388485923374104016

namespace A200748

/-- `A324225(A004202(n+1))-1` -/
def P9388485923374104016.Spec : Prop :=
  ∀ n, P9388485923374104016.a n = A200748 n

end A200748

/-! ## A200748.P8965463329072074003

`abs(1-∑[A002024(A028310(n))!])`
-/

namespace A200748.P8965463329072074003
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (A002024 (A028310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)|

end

end A200748.P8965463329072074003

namespace A200748

/-- `abs(1-∑[A002024(A028310(n))!])` -/
def P8965463329072074003.Spec : Prop :=
  ∀ n, P8965463329072074003.a n = A200748 n

end A200748

/-! ## A200748.P11677651742501448846

`A162608(A002024(n+1)+n)-1`
-/

namespace A200748.P11677651742501448846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162608 (A002024 (n + 1) + (n : ℤ)).toNat - 1

end

end A200748.P11677651742501448846

namespace A200748

/-- `A162608(A002024(n+1)+n)-1` -/
def P11677651742501448846.Spec : Prop :=
  ∀ n, P11677651742501448846.a n = A200748 n

end A200748

/-! ## A200748.P9448886249685493765

`record[A004737(n+1)*A214080(n)-1]`
-/

namespace A200748.P9448886249685493765
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004737 (n + 1) * A214080 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200748.P9448886249685493765

namespace A200748

/-- `record[A004737(n+1)*A214080(n)-1]` -/
def P9448886249685493765.Spec : Prop :=
  ∀ n, P9448886249685493765.a n = A200748 n

end A200748

/-! ## A200748.P14848177160840488865

`A003991(n+1)*A077012(n+1)-1`
-/

namespace A200748.P14848177160840488865
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003991 (n + 1) * A077012 (n + 1) - 1

end

end A200748.P14848177160840488865

namespace A200748

/-- `A003991(n+1)*A077012(n+1)-1` -/
def P14848177160840488865.Spec : Prop :=
  ∀ n, P14848177160840488865.a n = A200748 n

end A200748

/-! ## A200748.P3064471544429273966

`A002260(n+1)*A130493(n+1)-1`
-/

namespace A200748.P3064471544429273966
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A130493 (n + 1) - 1

end

end A200748.P3064471544429273966

namespace A200748

/-- `A002260(n+1)*A130493(n+1)-1` -/
def P3064471544429273966.Spec : Prop :=
  ∀ n, P3064471544429273966.a n = A200748 n

end A200748

/-! ## A200748.P5152796858123445756

`A094310(n+1)*A133819(n+1)-1`
-/

namespace A200748.P5152796858123445756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094310 (n + 1) * A133819 (n + 1) - 1

end

end A200748.P5152796858123445756

namespace A200748

/-- `A094310(n+1)*A133819(n+1)-1` -/
def P5152796858123445756.Spec : Prop :=
  ∀ n, P5152796858123445756.a n = A200748 n

end A200748

/-! ## A200748.P14431943164684345799

`record[A000196(n)!*A004737(n+1)]-1`
-/

namespace A200748.P14431943164684345799
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A000196 n).toNat : ℤ) * A004737 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - 1

end

end A200748.P14431943164684345799

namespace A200748

/-- `record[A000196(n)!*A004737(n+1)]-1` -/
def P14431943164684345799.Spec : Prop :=
  ∀ n, P14431943164684345799.a n = A200748 n

end A200748

/-! ## A200748.P12539119135496006437

`A002260(n+1)²*A094310(n+1)-1`
-/

namespace A200748.P12539119135496006437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) ^ 2 * A094310 (n + 1) - 1

end

end A200748.P12539119135496006437

namespace A200748

/-- `A002260(n+1)²*A094310(n+1)-1` -/
def P12539119135496006437.Spec : Prop :=
  ∀ n, P12539119135496006437.a n = A200748 n

end A200748

/-! ## A200748.P3782054691156686233

`A002024(n+1)!*A002260(n+1)-1`
-/

namespace A200748.P3782054691156686233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (A002024 (n + 1)).toNat : ℤ) * A002260 (n + 1) - 1

end

end A200748.P3782054691156686233

namespace A200748

/-- `A002024(n+1)!*A002260(n+1)-1` -/
def P3782054691156686233.Spec : Prop :=
  ∀ n, P3782054691156686233.a n = A200748 n

end A200748

/-! ## A200748.P16885646136574160876

`∏[A130296(n+1)]*A002260(n+1)-1`
-/

namespace A200748.P16885646136574160876
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130296 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) * A002260 (n + 1) - 1

end

end A200748.P16885646136574160876

namespace A200748

/-- `∏[A130296(n+1)]*A002260(n+1)-1` -/
def P16885646136574160876.Spec : Prop :=
  ∀ n, P16885646136574160876.a n = A200748 n

end A200748

/-! ## A200748.P5013176162092701941

`(round(sqrt(2*n+1))-A025581(n))*A002024(n+1)!-1`
-/

namespace A200748.P5013176162092701941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.roundAway (Real.sqrt (2 * n + 1 : ℝ)) - A025581 n) * (Nat.factorial (A002024 (n + 1)).toNat : ℤ) - 1

end

end A200748.P5013176162092701941

namespace A200748

/-- `(round(sqrt(2*n+1))-A025581(n))*A002024(n+1)!-1` -/
def P5013176162092701941.Spec : Prop :=
  ∀ n, P5013176162092701941.a n = A200748 n

end A200748

/-! ## A200748.P12781226769070535720

`(A002024(n+1)-(A004736(n+1)-1))*A002024(n+1)!-1`
-/

namespace A200748.P12781226769070535720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002024 (n + 1) - (A004736 (n + 1) - 1)) * (Nat.factorial (A002024 (n + 1)).toNat : ℤ) - 1

end

end A200748.P12781226769070535720

namespace A200748

/-- `(A002024(n+1)-(A004736(n+1)-1))*A002024(n+1)!-1` -/
def P12781226769070535720.Spec : Prop :=
  ∀ n, P12781226769070535720.a n = A200748 n

end A200748

/-!
# A200749: Number of meanders filling out an n X n grid, not reduced for symmetry.

The programs for A200749, there is no canonical definition to state claims against.
-/

/-! ## A200749.P11247195225208657273

`A201145(∑[1+n])`
-/

namespace A200749.P11247195225208657273
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201145 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A200749.P11247195225208657273

/-!
# A200750: Number of partitions of n such that the number of parts and the greatest part are coprime.

The programs for A200750, there is no canonical definition to state claims against.
-/

/-! ## A200750.P3233822091362592426

`Δ[A000070(n)]-A200792(n+1)`
-/

namespace A200750.P3233822091362592426
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A200792 (n + 1)

end

end A200750.P3233822091362592426

/-! ## A200750.P826324671935276516

`record[A035363(n)]-A200792(n+1)`
-/

namespace A200750.P826324671935276516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200792 (n + 1)

end

end A200750.P826324671935276516

/-! ## A200750.P10503769840021545701

`record[A035444(n)]-A200792(n+1)`
-/

namespace A200750.P10503769840021545701
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200792 (n + 1)

end

end A200750.P10503769840021545701

/-! ## A200750.P14128093693074201620

`record[A114099(n)]-A200792(n+1)`
-/

namespace A200750.P14128093693074201620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200792 (n + 1)

end

end A200750.P14128093693074201620

/-! ## A200750.P10173394367482848633

`A000041(n+1)-A200792(n+1)`
-/

namespace A200750.P10173394367482848633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A200792 (n + 1)

end

end A200750.P10173394367482848633

/-! ## A200750.P8094883463847163736

`record[A124094(n)]-A200792(n+1)`
-/

namespace A200750.P8094883463847163736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124094 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200792 (n + 1)

end

end A200750.P8094883463847163736

/-! ## A200750.P4976587256098905469

`record[A194543(n)]-A200792(n+1)`
-/

namespace A200750.P4976587256098905469
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200792 (n + 1)

end

end A200750.P4976587256098905469

/-! ## A200750.P2820550954617922307

`record[A026794(n+1)]-A200792(n+1)`
-/

namespace A200750.P2820550954617922307
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026794 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200792 (n + 1)

end

end A200750.P2820550954617922307

/-!
# A200751: Expansion of Product_{k>0} (1 - x^k)^(2^(k-1)) in powers of x.

The programs for A200751, there is no canonical definition to state claims against.
-/

/-! ## A200751.P6467687245342534041

`∑{#}[2*n, (-1)^#*A360634(C(2*n+1, 2)+#)]`
-/

namespace A200751.P6467687245342534041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1) ^ k * A360634 (Nat.choose (2 * n + 1) 2 + k)

end

end A200751.P6467687245342534041

/-!
# A200752: Expansion of (-x^2 + 3*x - 1)/(x^3 - x^2 + 3*x - 1).

The programs for A200752, the canonical program `A200752.P11672385476748445239` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200752 has offset 0).

The definition of A200752 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x+x^2)/(1-3x+x^2-x^3))` (program `A200752.P11672385476748445239`, by `A200752.P11672385476748445239.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A200752.P11672385476748445239

`ogf((1-3x+x^2)/(1-3x+x^2-x^3))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200752

/-- `ogf((1-3x+x^2)/(1-3x+x^2-x^3))` -/
def P11672385476748445239.Spec : Prop :=
  ∀ n, P11672385476748445239.a n = A200752 n

theorem P11672385476748445239.correct : P11672385476748445239.Spec := by
  intro n
  simp only [A200752]

end A200752

/-! ## A200752.P14379560450997682701

`3*a(n-1)-a(n-2)+a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200752.P14379560450997682701
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  3 * a (n - 1) - a (n - 2) + a (n - 3)

end

end A200752.P14379560450997682701

namespace A200752

/-- `3*a(n-1)-a(n-2)+a(n-3)` -/
def P14379560450997682701.Spec : Prop :=
  ∀ n, P14379560450997682701.a n = A200752 n

/-- Found by the tactic `generating_function`. -/
theorem P14379560450997682701.correct : P14379560450997682701.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200752, Nat.add_sub_cancel, A200752.P14379560450997682701.a, A200752.P11672385476748445239.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200752

/-! ## A200752.P14169635089962479978

`a(n-3)-(a(n-2)-3*a(n-1))` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A200752.P14169635089962479978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  a (n - 3) - (a (n - 2) - 3 * a (n - 1))

end

end A200752.P14169635089962479978

namespace A200752

/-- `a(n-3)-(a(n-2)-3*a(n-1))` -/
def P14169635089962479978.Spec : Prop :=
  ∀ n, P14169635089962479978.a n = A200752 n

/-- Found by the tactic `generating_function`. -/
theorem P14169635089962479978.correct : P14169635089962479978.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200752, Nat.add_sub_cancel, A200752.P14169635089962479978.a, A200752.P11672385476748445239.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200752

/-! ## A200752.P10654719653151054071

`A098182(n)-Δ[A098182(n)/2]`
-/

namespace A200752.P10654719653151054071
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098182 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098182 n : ℚ) - (f1 (n + 1) - f1 n)

end

end A200752.P10654719653151054071

namespace A200752

/-- `A098182(n)-Δ[A098182(n)/2]` -/
def P10654719653151054071.Spec : Prop :=
  ∀ n, P10654719653151054071.a n = (A200752 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P10654719653151054071.correct : P10654719653151054071.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200752, Nat.add_sub_cancel, A200752.P10654719653151054071.f1, A200752.P10654719653151054071.a, A200752.P11672385476748445239.a, A098182, A098182.P10039713713618037216.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -3, 1] [1, -3, 1, -1] [1] [1, -3, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200752

/-! ## A200752.P9198947590029858749

`A098182(n)-A025480(Δ[A098182(n)])`
-/

namespace A200752.P9198947590029858749
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098182 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098182 n - A025480 (f1 (n + 1) - f1 n).toNat

end

end A200752.P9198947590029858749

namespace A200752

/-- `A098182(n)-A025480(Δ[A098182(n)])` -/
def P9198947590029858749.Spec : Prop :=
  ∀ n, P9198947590029858749.a n = A200752 n

end A200752

/-!
# A200753: G.f. satisfies: A(x) = 1 + (x-x^2)*A(x)^3.

The programs for A200753, the canonical program `A200753.P6497110721407344064` is in `Seq.B001.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200753 has offset 0).

The definition of A200753 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 140 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200753.P6497110721407344064

`∑{#}[n, C(n, #)*A346627(#)]`

The canonical program, it is in `Seq.B001.C009`.
-/

namespace A200753

/-- `∑{#}[n, C(n, #)*A346627(#)]` -/
def P6497110721407344064.Spec : Prop :=
  ∀ n, P6497110721407344064.a n = A200753 n

theorem P6497110721407344064.correct : P6497110721407344064.Spec := by
  intro n
  simp only [A200753]

end A200753

/-! ## A200753.P12741921442004180420

`A004526(A053617(n)+A032351(n))`
-/

namespace A200753.P12741921442004180420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A053617 n + A032351 n).toNat

end

end A200753.P12741921442004180420

namespace A200753

/-- `A004526(A053617(n)+A032351(n))` -/
def P12741921442004180420.Spec : Prop :=
  ∀ n, P12741921442004180420.a n = A200753 n

end A200753

/-! ## A200753.P17238809875329579737

`A001281(A165545(n)+A165542(n))`
-/

namespace A200753.P17238809875329579737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A165545 n + A165542 n).toNat

end

end A200753.P17238809875329579737

namespace A200753

/-- `A001281(A165545(n)+A165542(n))` -/
def P17238809875329579737.Spec : Prop :=
  ∀ n, P17238809875329579737.a n = A200753 n

end A200753

/-! ## A200753.P17622216625964228320

`A004525(A165545(n)+A165542(n))`
-/

namespace A200753.P17622216625964228320
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A165545 n + A165542 n).toNat

end

end A200753.P17622216625964228320

namespace A200753

/-- `A004525(A165545(n)+A165542(n))` -/
def P17622216625964228320.Spec : Prop :=
  ∀ n, P17622216625964228320.a n = A200753 n

end A200753

/-!
# A200754: G.f. satisfies A(x) = 1 + x*A(x)^4 - x^2*A(x)^5.

The programs for A200754, the canonical program `A200754.P7816335539636205220` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200754 has offset 0).

The definition of A200754 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200754.P7816335539636205220

`∑{#}[n, (-1)^(n-#)*C(n+3*#+1, #)*C(#, n-#)/(n+3*#+1)]`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200754

/-- `∑{#}[n, (-1)^(n-#)*C(n+3*#+1, #)*C(#, n-#)/(n+3*#+1)]` -/
def P7816335539636205220.Spec : Prop :=
  ∀ n, P7816335539636205220.a n = (A200754 n : ℚ)

end A200754

/-! ## A200754.P16549439679351777974

`A282166(A198944(n))`
-/

namespace A200754.P16549439679351777974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282166 (A198944 n).toNat

end

end A200754.P16549439679351777974

namespace A200754

/-- `A282166(A198944(n))` -/
def P16549439679351777974.Spec : Prop :=
  ∀ n, P16549439679351777974.a n = A200754 n

end A200754

/-!
# A200755: G.f. satisfies A(x) = 1 + x*A(x)^3 - x^2*A(x)^2.

The programs for A200755, there is no canonical definition to state claims against.
-/

/-! ## A200755.P6183233128379822077

`A092278(A150880(n)+6)`
-/

namespace A200755.P6183233128379822077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092278 (A150880 n + 6).toNat

end

end A200755.P6183233128379822077

/-! ## A200755.P12669613021801610130

`A108954(A015537(n)+n+1)`
-/

namespace A200755.P12669613021801610130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108954 (A015537 n + (n : ℤ) + 1).toNat

end

end A200755.P12669613021801610130

/-! ## A200755.P14260212647697963333

`filter[A331934(n+2), A323511(#)]`
-/

namespace A200755.P14260212647697963333
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331934 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323511 (f1 j).toNat = 1) n)

end

end A200755.P14260212647697963333

/-!
# A200756: Triangle T(n,k) = coefficient of x^n in expansion of ((1 -sqrt(1 - 4*x - 4*x^2))/2)^k.

The programs for A200756, there is no canonical definition to state claims against.
-/

/-! ## A200756.P17544424364420711086

`A378317(A380649(n+1))`
-/

namespace A200756.P17544424364420711086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378317 (A380649 (n + 1)).toNat

end

end A200756.P17544424364420711086

/-! ## A200756.P8204337970637009916

`A167489(A325220(n)+A111146(n+1))`
-/

namespace A200756.P8204337970637009916
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167489 (A325220 n + A111146 (n + 1)).toNat

end

end A200756.P8204337970637009916

/-!
# A200757: Number of noncrossing forests in the regular (n+1)-polygon obtained by a grafting procedure.

The programs for A200757, the canonical program `A200757.P16536874081195773140` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200757 has offset 1).

The definition of A200757 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200757.P16536874081195773140

`∑{#}[n, C(n, #)*C(n+1+2*#, n+1+#-1)/(n+1+#)]`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200757

/-- `∑{#}[n, C(n, #)*C(n+1+2*#, n+1+#-1)/(n+1+#)]` -/
def P16536874081195773140.Spec : Prop :=
  ∀ n, P16536874081195773140.a n = (A200757 (n + 1) : ℚ)

end A200757

/-! ## A200757.P13686276887442064240

`A054727(n+2)-A108447(n+1)`
-/

namespace A200757.P13686276887442064240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054727 (n + 2) - A108447 (n + 1)

end

end A200757.P13686276887442064240

namespace A200757

/-- `A054727(n+2)-A108447(n+1)` -/
def P13686276887442064240.Spec : Prop :=
  ∀ n, P13686276887442064240.a n = A200757 (n + 1)

end A200757

/-! ## A200757.P1212255546621163430

`A108447(n)+A118341(n)-A000007(n)`
-/

namespace A200757.P1212255546621163430
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108447 n + (A118341 n - A000007 n)

end

end A200757.P1212255546621163430

namespace A200757

/-- `A108447(n)+A118341(n)-A000007(n)` -/
def P1212255546621163430.Spec : Prop :=
  ∀ n, P1212255546621163430.a n = A200757 (n + 1)

end A200757

/-! ## A200757.P18248930576775863972

`(A118341(n)+A108447(n))/A054977(n)`
-/

namespace A200757.P18248930576775863972
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A118341 n + A108447 n : ℚ) / (A054977 n : ℚ)

end

end A200757.P18248930576775863972

namespace A200757

/-- `(A118341(n)+A108447(n))/A054977(n)` -/
def P18248930576775863972.Spec : Prop :=
  ∀ n, P18248930576775863972.a n = (A200757 (n + 1) : ℚ)

end A200757

/-! ## A200757.P3884958221658532135

`A108447(n)+A118341(n)%A118342(n)`
-/

namespace A200757.P3884958221658532135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108447 n + Int.tmod (A118341 n) (A118342 n)

end

end A200757.P3884958221658532135

namespace A200757

/-- `A108447(n)+A118341(n)%A118342(n)` -/
def P3884958221658532135.Spec : Prop :=
  ∀ n, P3884958221658532135.a n = A200757 (n + 1)

end A200757

/-! ## A200757.P1591678035387587234

`A118341(n)+A108447(n)%∏[A118362(n+1)]`
-/

namespace A200757.P1591678035387587234
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118362 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118341 n + Int.tmod (A108447 n) (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A200757.P1591678035387587234

namespace A200757

/-- `A118341(n)+A108447(n)%∏[A118362(n+1)]` -/
def P1591678035387587234.Spec : Prop :=
  ∀ n, P1591678035387587234.a n = A200757 (n + 1)

end A200757

/-!
# A200758: Superimperfect numbers.

The programs for A200758, there is no canonical definition to state claims against.
-/

/-! ## A200758.P3584289789550132113

`2^(2^n-floor(atan(n)))`
-/

namespace A200758.P3584289789550132113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((2 ^ n : ℤ) - ⌊Real.arctan (n : ℝ)⌋ : ℤ)

end

end A200758.P3584289789550132113

/-!
# A200759: Number of 0..3 arrays x(0..n-1) of n elements with nondecreasing average value.

The programs for A200759, the canonical program `A200759.P5772272652407154394` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200759 has offset 1).

The definition of A200759 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 341 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200759.P5772272652407154394

`ogf((4-10x+5x^2+4x^3-3x^4-3x^6+2x^7-x^8+x^9)/(1-5x+8x^2-3x^3-3x^4+2x^5-x^6+3x^7-2x^8+x^9-x^10))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200759

/-- `ogf((4-10x+5x^2+4x^3-3x^4-3x^6+2x^7-x^8+x^9)/(1-5x+8x^2-3x^3-3x^4+2x^5-x^6+3x^7-2x^8+x^9-x^10))` -/
def P5772272652407154394.Spec : Prop :=
  ∀ n, P5772272652407154394.a n = A200759 (n + 1)

theorem P5772272652407154394.correct : P5772272652407154394.Spec := by
  intro n
  simp only [A200759, Nat.add_sub_cancel]

end A200759

/-! ## A200759.P11257720966506009722

`A200763(∑[n+3]+1)`
-/

namespace A200759.P11257720966506009722
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200759.P11257720966506009722

namespace A200759

/-- `A200763(∑[n+3]+1)` -/
def P11257720966506009722.Spec : Prop :=
  ∀ n, P11257720966506009722.a n = A200759 (n + 1)

end A200759

/-! ## A200759.P4240638677941807885

`A201216(∑[n]+1)`
-/

namespace A200759.P4240638677941807885
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201216 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200759.P4240638677941807885

namespace A200759

/-- `A201216(∑[n]+1)` -/
def P4240638677941807885.Spec : Prop :=
  ∀ n, P4240638677941807885.a n = A200759 (n + 1)

end A200759

/-! ## A200759.P4257663991044281738

`A201836(∑[n]+1)`
-/

namespace A200759.P4257663991044281738
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A201836 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200759.P4257663991044281738

namespace A200759

/-- `A201836(∑[n]+1)` -/
def P4257663991044281738.Spec : Prop :=
  ∀ n, P4257663991044281738.a n = A200759 (n + 1)

end A200759

/-!
# A200760: Number of 0..4 arrays x(0..n-1) of n elements with nondecreasing average value.

The programs for A200760, there is no canonical definition to state claims against.
-/

/-! ## A200760.P13175317553686538720

`A200763(A027379(n+2))`
-/

namespace A200760.P13175317553686538720
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (A027379 (n + 2)).toNat

end

end A200760.P13175317553686538720

/-! ## A200760.P2507867289160375733

`A200858(∑[n]+1)`
-/

namespace A200760.P2507867289160375733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200858 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200760.P2507867289160375733

/-!
# A200761: Number of 0..5 arrays x(0..n-1) of n elements with nondecreasing average value.

The programs for A200761, there is no canonical definition to state claims against.
-/

/-! ## A200761.P12077884846184136190

`A200763(∑[n+5]+6)`
-/

namespace A200761.P12077884846184136190
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A200761.P12077884846184136190

/-! ## A200761.P10224441305214760771

`A200831(∑[n]+1)`
-/

namespace A200761.P10224441305214760771
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200831 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200761.P10224441305214760771

/-!
# A200762: Number of 0..6 arrays x(0..n-1) of n elements with nondecreasing average value.

The programs for A200762, there is no canonical definition to state claims against.
-/

/-! ## A200762.P10394143012051579921

`A200763(A052905(n+3))`
-/

namespace A200762.P10394143012051579921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (A052905 (n + 3)).toNat

end

end A200762.P10394143012051579921

/-! ## A200762.P7087572455958828434

`A200974(∑[n]+1)`
-/

namespace A200762.P7087572455958828434
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200974 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200762.P7087572455958828434

/-!
# A200763: T(n,k)=Number of 0..k arrays x(0..n-1) of n elements with nondecreasing average value.

The programs for A200763, there is no canonical definition to state claims against.
-/

/-! ## A200763.P15495211168453535456

`A055570(A009999(n))+A051597(n)`
-/

namespace A200763.P15495211168453535456
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055570 (A009999 n).toNat + A051597 n

end

end A200763.P15495211168453535456

/-! ## A200763.P17533113572478918547

`A124778(A008277(n+1))+A124727(n+1)`
-/

namespace A200763.P17533113572478918547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124778 (A008277 (n + 1)).toNat + A124727 (n + 1)

end

end A200763.P17533113572478918547

/-!
# A200764: Number of 0..n arrays x(0..3) of 4 elements with nondecreasing average value.

The programs for A200764, the canonical program `A200764.P6153461746144677299` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200764 has offset 1).

The definition of A200764 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200764.P6153461746144677299

`ogf((5+9x+8x^2+7x^3+4x^4+4x^5-x^6-2x^7+x^8)/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200764

/-- `ogf((5+9x+8x^2+7x^3+4x^4+4x^5-x^6-2x^7+x^8)/(1-2x-x^2+3x^3+x^4-x^5-3x^6+x^7+2x^8-x^9))` -/
def P6153461746144677299.Spec : Prop :=
  ∀ n, P6153461746144677299.a n = A200764 (n + 1)

theorem P6153461746144677299.correct : P6153461746144677299.Spec := by
  intro n
  simp only [A200764, Nat.add_sub_cancel]

end A200764

/-! ## A200764.P3829340908674438485

`A200763(∑[a(n-1)+1]+3)` with `a(0)=7, a(1)=4`
-/

namespace A200764.P3829340908674438485
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [7, 4] fun n f1 =>
  f1 (n - 1) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A200764.P3829340908674438485

namespace A200764

/-- `A200763(∑[a(n-1)+1]+3)` -/
def P3829340908674438485.Spec : Prop :=
  ∀ n, P3829340908674438485.a n = A200764 (n + 1)

end A200764

/-!
# A200765: Number of 0..n arrays x(0..4) of 5 elements with nondecreasing average value.

The programs for A200765, there is no canonical definition to state claims against.
-/

/-! ## A200765.P10712987999637211271

`A200763(A167499(n+3))`
-/

namespace A200765.P10712987999637211271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (A167499 (n + 3)).toNat

end

end A200765.P10712987999637211271

/-!
# A200766: Number of 0..n arrays x(0..5) of 6 elements with nondecreasing average value.

The programs for A200766, there is no canonical definition to state claims against.
-/

/-! ## A200766.P2326287137701180623

`A200763(A167499(n+4)+1)`
-/

namespace A200766.P2326287137701180623
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (A167499 (n + 4) + 1).toNat

end

end A200766.P2326287137701180623

/-!
# A200767: Number of 0..n arrays x(0..6) of 7 elements with nondecreasing average value.

The programs for A200767, there is no canonical definition to state claims against.
-/

/-! ## A200767.P4470473559690896232

`A200763(A167499(n+5)+2)`
-/

namespace A200767.P4470473559690896232
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200763 (A167499 (n + 5) + 2).toNat

end

end A200767.P4470473559690896232

/-!
# A200768: Sum of the n-th powers of the distinct prime divisors of n.

The programs for A200768, the canonical program `A200768.P652362808453542885` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200768 has offset 1).

The definition of A200768 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200768.P652362808453542885

`∑{p}[n+1, #^(n+1)]`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200768

/-- `∑{p}[n+1, #^(n+1)]` -/
def P652362808453542885.Spec : Prop :=
  ∀ n, (P652362808453542885.a n : ℤ) = A200768 (n + 1)

theorem P652362808453542885.correct : P652362808453542885.Spec := by
  intro n
  simp only [A200768, Nat.add_sub_cancel]

end A200768

/-! ## A200768.P12780398575421578506

`∑{d}[n+1, A061397(#)^(n+1)]`
-/

namespace A200768.P12780398575421578506
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A061397 d ^ (n + 1)

end

end A200768.P12780398575421578506

namespace A200768

/-- `∑{d}[n+1, A061397(#)^(n+1)]` -/
def P12780398575421578506.Spec : Prop :=
  ∀ n, P12780398575421578506.a n = A200768 (n + 1)

end A200768

/-! ## A200768.P17336160681234660142

`A322080(2*(n+1)²)`
-/

namespace A200768.P17336160681234660142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322080 (2 * (n + 1) ^ 2)

end

end A200768.P17336160681234660142

namespace A200768

/-- `A322080(2*(n+1)²)` -/
def P17336160681234660142.Spec : Prop :=
  ∀ n, P17336160681234660142.a n = A200768 (n + 1)

end A200768

/-!
# A200769: Number of n X n 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200769, there is no canonical definition to state claims against.
-/

/-! ## A200769.P17821700128487716007

`A200777(∑[4*n]+1)`
-/

namespace A200769.P17821700128487716007
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200769.P17821700128487716007

/-! ## A200769.P5342566395196849907

`record[A200777(A001844(val(n+1, 2)))]`
-/

namespace A200769.P5342566395196849907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (A001844 (SequenceMachineLib.valuation (n + 1) 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200769.P5342566395196849907

/-! ## A200769.P13822348565380371920

`record[A003982(n)*A200777(n+1)]`
-/

namespace A200769.P13822348565380371920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A200777 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200769.P13822348565380371920

/-! ## A200769.P5406594928054609407

`record[gcd(A003987(n), A200777(n+1))]`
-/

namespace A200769.P5406594928054609407
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A003987 n) (A200777 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200769.P5406594928054609407

/-!
# A200770: Number of nX1 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200770, there is no canonical definition to state claims against.
-/

/-! ## A200770.P5203110665237903237

`A200942(∑[2+n])`
-/

namespace A200770.P5203110665237903237
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200942 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A200770.P5203110665237903237

/-! ## A200770.P15492334815267260932

`A200777(∑[n]+1)`
-/

namespace A200770.P15492334815267260932
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200770.P15492334815267260932

/-!
# A200771: Number of nX2 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200771, there is no canonical definition to state claims against.
-/

/-! ## A200771.P870881333517272493

`A200777(∑[n+1]+2)`
-/

namespace A200771.P870881333517272493
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A200771.P870881333517272493

/-!
# A200772: Number of nX3 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200772, there is no canonical definition to state claims against.
-/

/-! ## A200772.P16815074560451454921

`A200777(∑[n+2]+4)`
-/

namespace A200772.P16815074560451454921
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A200772.P16815074560451454921

/-! ## A200772.P13447677305679085391

`A308627(A109377(n))`
-/

namespace A200772.P13447677305679085391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308627 (A109377 n).toNat

end

end A200772.P13447677305679085391

/-!
# A200773: Number of nX4 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200773, there is no canonical definition to state claims against.
-/

/-! ## A200773.P12425914910300135167

`A200777(∑[n+3]+7)`
-/

namespace A200773.P12425914910300135167
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A200773.P12425914910300135167

/-!
# A200774: Number of nX5 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200774, there is no canonical definition to state claims against.
-/

/-! ## A200774.P6279625990756052564

`A200777(A374005(n+1))`
-/

namespace A200774.P6279625990756052564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (A374005 (n + 1)).toNat

end

end A200774.P6279625990756052564

/-!
# A200775: Number of nX6 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200775, there is no canonical definition to state claims against.
-/

/-! ## A200775.P6809430633712639766

`A200777(A374007(n+1))`
-/

namespace A200775.P6809430633712639766
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (A374007 (n + 1)).toNat

end

end A200775.P6809430633712639766

/-!
# A200776: Number of nX7 0..2 arrays with every row and column running average nondecreasing rightwards and downwards, and the number of instances of each value within one of each other.

The programs for A200776, there is no canonical definition to state claims against.
-/

/-! ## A200776.P1274650097991829764

`A200777(A374008(n+1))`
-/

namespace A200776.P1274650097991829764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200777 (A374008 (n + 1)).toNat

end

end A200776.P1274650097991829764

/-!
# A200779: a(n) = number of i in the range 1 <= i <= n such that b(i)=b(n), where b is the sequence A053615 taken with offset 1.

The programs for A200779, the canonical program `A200779.P665373488790890752` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200779 has offset 1).

The definition of A200779 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 104 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200779.P665373488790890752

`A004741(A000037(n+1))/Δ[A164386(n+1)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A200779

/-- `A004741(A000037(n+1))/Δ[A164386(n+1)]` -/
def P665373488790890752.Spec : Prop :=
  ∀ n, P665373488790890752.a n = (A200779 (n + 1) : ℚ)

end A200779

/-! ## A200779.P17941451467667314813

`A004737(n+1)+A053188(n)%A008299(n+2)`
-/

namespace A200779.P17941451467667314813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004737 (n + 1) + Int.tmod (A053188 n) (A008299 (n + 2))

end

end A200779.P17941451467667314813

namespace A200779

/-- `A004737(n+1)+A053188(n)%A008299(n+2)` -/
def P17941451467667314813.Spec : Prop :=
  ∀ n, P17941451467667314813.a n = A200779 (n + 1)

end A200779

/-! ## A200779.P9153252826968576119

`A286558(n+1)%A286597(A286612(n+2))`
-/

namespace A200779.P9153252826968576119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286558 (n + 1)) (A286597 (A286612 (n + 2)).toNat)

end

end A200779.P9153252826968576119

namespace A200779

/-- `A286558(n+1)%A286597(A286612(n+2))` -/
def P9153252826968576119.Spec : Prop :=
  ∀ n, P9153252826968576119.a n = A200779 (n + 1)

end A200779

/-! ## A200779.P14591323075071792524

`A286558(A187829(n+1))`
-/

namespace A200779.P14591323075071792524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286558 (A187829 (n + 1)).toNat

end

end A200779.P14591323075071792524

namespace A200779

/-- `A286558(A187829(n+1))` -/
def P14591323075071792524.Spec : Prop :=
  ∀ n, P14591323075071792524.a n = A200779 (n + 1)

end A200779

/-! ## A200779.P9881873609553653975

`A286558(A077168(n))`
-/

namespace A200779.P9881873609553653975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286558 (A077168 n).toNat

end

end A200779.P9881873609553653975

namespace A200779

/-- `A286558(A077168(n))` -/
def P9881873609553653975.Spec : Prop :=
  ∀ n, P9881873609553653975.a n = A200779 (n + 1)

end A200779

/-!
# A200780: a(n) = number of i in the range 1 <= i <= n such that b(i)=b(n), where b is the sequence A181391 taken with offset 1.

The programs for A200780, there is no canonical definition to state claims against.
-/

/-! ## A200780.P13597298559815320131

`A338899(lt[A122662(n), A043075(n+1)])`
-/

namespace A200780.P13597298559815320131
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122662 (n + 17)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043075 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338899 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A200780.P13597298559815320131

/-! ## A200780.P1682562859418912887

`A338899(∑[∏{e}[A338930(3*(n+1))+1, #!]])`
-/

namespace A200780.P1682562859418912887
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338930 (3 * (n + 1)) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorial (Nat.factorization (f2 n).natAbs p)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338899 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A200780.P1682562859418912887

/-!
# A200781: G.f.: 1/(1-5*x+10*x^3-5*x^4).

The programs for A200781, the canonical program `A200781.P15183415105326495596` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200781 has offset 0).

The definition of A200781 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A200781.P15183415105326495596

`5*a(n-1)-10*a(n-3)+5*a(n-4)` with `a(0)=1, a(1)=5, a(2)=25, a(3)=115`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200781

/-- `5*a(n-1)-10*a(n-3)+5*a(n-4)` -/
def P15183415105326495596.Spec : Prop :=
  ∀ n, P15183415105326495596.a n = A200781 n

theorem P15183415105326495596.correct : P15183415105326495596.Spec := by
  intro n
  simp only [A200781]

end A200781

/-! ## A200781.P16886134431685805529

`ogf(1/(1-5x+10x^3-5x^4))`
-/

namespace A200781.P16886134431685805529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -5, 0, 10, -5] n

end

end A200781.P16886134431685805529

namespace A200781

/-- `ogf(1/(1-5x+10x^3-5x^4))` -/
def P16886134431685805529.Spec : Prop :=
  ∀ n, P16886134431685805529.a n = A200781 n

/-- Found by the tactic `generating_function`. -/
theorem P16886134431685805529.correct : P16886134431685805529.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200781, Nat.add_sub_cancel, A200781.P16886134431685805529.a, A200781.P15183415105326495596.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A200781

/-!
# A200782: Expansion of 1 / (1 - 6*x + 20*x^3 - 15*x^4 + x^6).

The programs for A200782, the canonical program `A200782.P14379696556929520426` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200782 has offset 0).

The definition of A200782 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1-6x+20x^3-15x^4+x^6))` (program `A200782.P14379696556929520426`, by `A200782.P14379696556929520426.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A200782.P14379696556929520426

`ogf(1/(1-6x+20x^3-15x^4+x^6))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200782

/-- `ogf(1/(1-6x+20x^3-15x^4+x^6))` -/
def P14379696556929520426.Spec : Prop :=
  ∀ n, P14379696556929520426.a n = A200782 n

theorem P14379696556929520426.correct : P14379696556929520426.Spec := by
  intro n
  simp only [A200782]

end A200782

/-!
# A200783: G.f.: 1/(1-7*x+35*x^3-35*x^4+7*x^6-x^7).

The programs for A200783, there is no canonical definition to state claims against.
-/

/-! ## A200783.P8446703427643199970

`A189688(A278392(n+1)-A175413(n+1))`
-/

namespace A200783.P8446703427643199970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A189688 (A278392 (n + 1) - A175413 (n + 1)).toNat

end

end A200783.P8446703427643199970

/-!
# A200784: Number of 0..7 arrays x(0..n+1) of n+2 elements without any two consecutive increases.

The programs for A200784, there is no canonical definition to state claims against.
-/

/-! ## A200784.P11608345665295610651

`A200785(A055999(n+4))`
-/

namespace A200784.P11608345665295610651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200785 (A055999 (n + 4)).toNat

end

end A200784.P11608345665295610651

/-!
# A200786: Number of 0..n arrays x(0..3) of 4 elements without any two consecutive increases.

The programs for A200786, the canonical program `A200786.P7310583348556542948` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200786 has offset 1).

The definition of A200786 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200786.P7310583348556542948

`ogf((16-5x+10x^2-5x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200786

/-- `ogf((16-5x+10x^2-5x^3+x^4)/(1-5x+10x^2-10x^3+5x^4-x^5))` -/
def P7310583348556542948.Spec : Prop :=
  ∀ n, P7310583348556542948.a n = A200786 (n + 1)

theorem P7310583348556542948.correct : P7310583348556542948.Spec := by
  intro n
  simp only [A200786, Nat.add_sub_cancel]

end A200786

/-! ## A200786.P5964160846350272105

`(24+106*(n+1)+151*(n+1)²+86*(n+1)^3+17*(n+1)^4)/24`
-/

namespace A200786.P5964160846350272105
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (24 + 106 * (n + 1) + 151 * (n + 1) ^ 2 + 86 * (n + 1) ^ 3 + 17 * (n + 1) ^ 4 : ℚ) / 24

end

end A200786.P5964160846350272105

namespace A200786

/-- `(24+106*(n+1)+151*(n+1)²+86*(n+1)^3+17*(n+1)^4)/24` -/
def P5964160846350272105.Spec : Prop :=
  ∀ n, P5964160846350272105.a n = (A200786 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P5964160846350272105.correct : P5964160846350272105.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P5964160846350272105.a, A200786.P7310583348556542948.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A200786

/-! ## A200786.P7101918056082239765

`A250141(n+1)+A051744(n+1)`
-/

namespace A200786.P7101918056082239765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A250141 (n + 1) + A051744 (n + 1)

end

end A200786.P7101918056082239765

namespace A200786

/-- `A250141(n+1)+A051744(n+1)` -/
def P7101918056082239765.Spec : Prop :=
  ∀ n, P7101918056082239765.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P12139172101378293365

`A271567(n+1)-(A051843(n+1)+A051843(n))`
-/

namespace A200786.P12139172101378293365
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271567 (n + 1) - (A051843 (n + 1) + A051843 n)

end

end A200786.P12139172101378293365

namespace A200786

/-- `A271567(n+1)-(A051843(n+1)+A051843(n))` -/
def P12139172101378293365.Spec : Prop :=
  ∀ n, P12139172101378293365.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12139172101378293365.correct : P12139172101378293365.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P12139172101378293365.a, A200786.P7310583348556542948.a, A051843, A051843.P5681189438586237579.a, A271567, A271567.P9832543670600926707.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 11 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1, -6, 15, -20, 15, -6, 1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [1, 11] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 12) [0, 1, 5] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega, show m + 12 - 3 = m + 9 by omega, show m + 12 - 4 = m + 8 by omega, show m + 12 - 5 = m + 7 by omega, show m + 12 - 6 = m + 6 by omega, show m + 12 - 7 = m + 5 by omega, show m + 12 - 8 = m + 4 by omega, show m + 12 - 9 = m + 3 by omega, show m + 12 - 10 = m + 2 by omega, show m + 12 - 11 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [0, 1, 5] [1, -6, 15, -20, 15, -6, 1] [1, -5, 10, -10, 5, -1] [1, -11, 55, -165, 330, -462, 462, -330, 165, -55, 11, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega, show m + 11 - 9 = m + 2 by omega, show m + 11 - 10 = m + 1 by omega, show m + 11 - 11 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-! ## A200786.P14291316092657687422

`A053134(n+1)+∑[∑[∑[n+1]]]`
-/

namespace A200786.P14291316092657687422
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053134 (n + 1) + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A200786.P14291316092657687422

namespace A200786

/-- `A053134(n+1)+∑[∑[∑[n+1]]]` -/
def P14291316092657687422.Spec : Prop :=
  ∀ n, P14291316092657687422.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P8851756252861491272

`Δ[A056118(n)+A051843(n)]`
-/

namespace A200786.P8851756252861491272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056118 n + A051843 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A200786.P8851756252861491272

namespace A200786

/-- `Δ[A056118(n)+A051843(n)]` -/
def P8851756252861491272.Spec : Prop :=
  ∀ n, P8851756252861491272.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P5518858822180467029

`A005701(n)+Δ[A108650(n)]`
-/

namespace A200786.P5518858822180467029
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108650 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005701 n + (f1 (n + 1) - f1 n)

end

end A200786.P5518858822180467029

namespace A200786

/-- `A005701(n)+Δ[A108650(n)]` -/
def P5518858822180467029.Spec : Prop :=
  ∀ n, P5518858822180467029.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P3257476114035652758

`A290312(n+1)+A190048(n)`
-/

namespace A200786.P3257476114035652758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290312 (n + 1) + A190048 n

end

end A200786.P3257476114035652758

namespace A200786

/-- `A290312(n+1)+A190048(n)` -/
def P3257476114035652758.Spec : Prop :=
  ∀ n, P3257476114035652758.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P3257476114035652758.correct : P3257476114035652758.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P3257476114035652758.a, A200786.P7310583348556542948.a, A190048, A190048.P8316356761629757961.a, A290312, A290312.P15030326888209738730.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [8, 6] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-! ## A200786.P13412364952382618480

`A302560(n+2)+A005701(n)`
-/

namespace A200786.P13412364952382618480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302560 (n + 2) + A005701 n

end

end A200786.P13412364952382618480

namespace A200786

/-- `A302560(n+2)+A005701(n)` -/
def P13412364952382618480.Spec : Prop :=
  ∀ n, P13412364952382618480.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13412364952382618480.correct : P13412364952382618480.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P13412364952382618480.a, A200786.P7310583348556542948.a, A005701, A005701.P2064058240252632397.a, A302560, A302560.P10239202043613080348.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-! ## A200786.P5914545326114470791

`A002419(n+1)+Δ[A056118(n)]`
-/

namespace A200786.P5914545326114470791
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056118 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002419 (n + 1) + (f1 (n + 1) - f1 n)

end

end A200786.P5914545326114470791

namespace A200786

/-- `A002419(n+1)+Δ[A056118(n)]` -/
def P5914545326114470791.Spec : Prop :=
  ∀ n, P5914545326114470791.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P4244434183555800638

`A055268(n+1)+A002419(n+1)`
-/

namespace A200786.P4244434183555800638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055268 (n + 1) + A002419 (n + 1)

end

end A200786.P4244434183555800638

namespace A200786

/-- `A055268(n+1)+A002419(n+1)` -/
def P4244434183555800638.Spec : Prop :=
  ∀ n, P4244434183555800638.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P15684900099635698309

`A213549(n+2)+A052149(n+2)`
-/

namespace A200786.P15684900099635698309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213549 (n + 2) + A052149 (n + 2)

end

end A200786.P15684900099635698309

namespace A200786

/-- `A213549(n+2)+A052149(n+2)` -/
def P15684900099635698309.Spec : Prop :=
  ∀ n, P15684900099635698309.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15684900099635698309.correct : P15684900099635698309.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P15684900099635698309.a, A200786.P7310583348556542948.a, A052149, A052149.P2587543419330662188.a, A213549, A213549.P17047246900857965942.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-! ## A200786.P2453673730162531148

`A076454(n+2)-A338996(n+1)`
-/

namespace A200786.P2453673730162531148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076454 (n + 2) - A338996 (n + 1)

end

end A200786.P2453673730162531148

namespace A200786

/-- `A076454(n+2)-A338996(n+1)` -/
def P2453673730162531148.Spec : Prop :=
  ∀ n, P2453673730162531148.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P1726253074176876103

`A187673(n+1)+2*A004320(n+1)`
-/

namespace A200786.P1726253074176876103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187673 (n + 1) + 2 * A004320 (n + 1)

end

end A200786.P1726253074176876103

namespace A200786

/-- `A187673(n+1)+2*A004320(n+1)` -/
def P1726253074176876103.Spec : Prop :=
  ∀ n, P1726253074176876103.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P15019913760353602501

`A006322(n+2)+2*A052149(n+2)`
-/

namespace A200786.P15019913760353602501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006322 (n + 2) + 2 * A052149 (n + 2)

end

end A200786.P15019913760353602501

namespace A200786

/-- `A006322(n+2)+2*A052149(n+2)` -/
def P15019913760353602501.Spec : Prop :=
  ∀ n, P15019913760353602501.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P15019913760353602501.correct : P15019913760353602501.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P15019913760353602501.a, A200786.P7310583348556542948.a, A006322, A006322.P17801695648679687487.a, A052149, A052149.P2587543419330662188.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-! ## A200786.P11416808269473353412

`2*A213549(n+2)-A006322(n+2)`
-/

namespace A200786.P11416808269473353412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213549 (n + 2) - A006322 (n + 2)

end

end A200786.P11416808269473353412

namespace A200786

/-- `2*A213549(n+2)-A006322(n+2)` -/
def P11416808269473353412.Spec : Prop :=
  ∀ n, P11416808269473353412.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P11416808269473353412.correct : P11416808269473353412.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P11416808269473353412.a, A200786.P7310583348556542948.a, A006322, A006322.P17801695648679687487.a, A213549, A213549.P17047246900857965942.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-! ## A200786.P2900127849565066915

`A002419(n+1)+A056118(n+1)-A056118(n)`
-/

namespace A200786.P2900127849565066915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002419 (n + 1) + (A056118 (n + 1) - A056118 n)

end

end A200786.P2900127849565066915

namespace A200786

/-- `A002419(n+1)+A056118(n+1)-A056118(n)` -/
def P2900127849565066915.Spec : Prop :=
  ∀ n, P2900127849565066915.a n = A200786 (n + 1)

end A200786

/-! ## A200786.P10284194647180367110

`A062392(n+2)+A002418(n+1)`
-/

namespace A200786.P10284194647180367110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062392 (n + 2) + A002418 (n + 1)

end

end A200786.P10284194647180367110

namespace A200786

/-- `A062392(n+2)+A002418(n+1)` -/
def P10284194647180367110.Spec : Prop :=
  ∀ n, P10284194647180367110.a n = A200786 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10284194647180367110.correct : P10284194647180367110.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A200786] [A200786.P10284194647180367110.a, A200786.P7310583348556542948.a] [A002418, A002418.P11204346243049764513.a, A062392, A062392.P10738096969649155249.a]

end A200786

/-! ## A200786.P8925916638519860035

`A212415(n+2)+A103220(n+2)`
-/

namespace A200786.P8925916638519860035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212415 (n + 2) + A103220 (n + 2)

end

end A200786.P8925916638519860035

namespace A200786

/-- `A212415(n+2)+A103220(n+2)` -/
def P8925916638519860035.Spec : Prop :=
  ∀ n, P8925916638519860035.a n = A200786 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8925916638519860035.correct : P8925916638519860035.Spec := by
  sequence_tactic Tactics.window7_closers_references [A200786] [A200786.P8925916638519860035.a, A200786.P7310583348556542948.a] [A103220, A103220.P7853158673666629718.a, A212415, A212415.P18343313608320936492.a]

end A200786

/-! ## A200786.P6827947789261602764

`A236770(n+2)+A112742(n+2)`
-/

namespace A200786.P6827947789261602764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236770 (n + 2) + A112742 (n + 2)

end

end A200786.P6827947789261602764

namespace A200786

/-- `A236770(n+2)+A112742(n+2)` -/
def P6827947789261602764.Spec : Prop :=
  ∀ n, P6827947789261602764.a n = A200786 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P6827947789261602764.correct : P6827947789261602764.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200786, Nat.add_sub_cancel, A200786.P6827947789261602764.a, A200786.P7310583348556542948.a, A112742, A112742.P13190631675762347612.a, A236770, A236770.P11310342048859176280.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [16, -5, 10, -5, 1] [1, -5, 10, -10, 5, -1] [1] [1, -5, 10, -10, 5, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A200786

/-!
# A200787: Number of 0..n arrays x(0..4) of 5 elements without any two consecutive increases.

The programs for A200787, the canonical program `A200787.P12848703228113520280` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200787 has offset 1).

The definition of A200787 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200787.P12848703228113520280

`ogf((32+24x+24x^2-15x^3+6x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200787

/-- `ogf((32+24x+24x^2-15x^3+6x^4-x^5)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P12848703228113520280.Spec : Prop :=
  ∀ n, P12848703228113520280.a n = A200787 (n + 1)

theorem P12848703228113520280.correct : P12848703228113520280.Spec := by
  intro n
  simp only [A200787, Nat.add_sub_cancel]

end A200787

/-! ## A200787.P1716060795105308146

`(1+n+1)²*(12+44*(n+1)+33*(n+1)²+7*(n+1)^3)/12`
-/

namespace A200787.P1716060795105308146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 + (n + 1)) ^ 2 * (12 + 44 * (n + 1) + 33 * (n + 1) ^ 2 + 7 * (n + 1) ^ 3) : ℚ) / 12

end

end A200787.P1716060795105308146

namespace A200787

/-- `(1+n+1)²*(12+44*(n+1)+33*(n+1)²+7*(n+1)^3)/12` -/
def P1716060795105308146.Spec : Prop :=
  ∀ n, P1716060795105308146.a n = (A200787 (n + 1) : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P1716060795105308146.correct : P1716060795105308146.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A200787, Nat.add_sub_cancel, A200787.P1716060795105308146.a, A200787.P12848703228113520280.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A200787

/-! ## A200787.P7795447818671010775

`A200785(∑[2+n]+4)`
-/

namespace A200787.P7795447818671010775
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200785 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A200787.P7795447818671010775

namespace A200787

/-- `A200785(∑[2+n]+4)` -/
def P7795447818671010775.Spec : Prop :=
  ∀ n, P7795447818671010775.a n = A200787 (n + 1)

end A200787

/-!
# A200788: Number of 0..n arrays x(0..5) of 6 elements without any two consecutive increases.

The programs for A200788, the canonical program `A200788.P11732631236898503189` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200788 has offset 1).

The definition of A200788 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200788.P11732631236898503189

`ogf((64+174x+126x^2-30x^3+21x^4-7x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200788

/-- `ogf((64+174x+126x^2-30x^3+21x^4-7x^5+x^6)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P11732631236898503189.Spec : Prop :=
  ∀ n, P11732631236898503189.a n = A200788 (n + 1)

theorem P11732631236898503189.correct : P11732631236898503189.Spec := by
  intro n
  simp only [A200788, Nat.add_sub_cancel]

end A200788

/-! ## A200788.P10638891647987637934

`A200785(A052905(n)+9)`
-/

namespace A200788.P10638891647987637934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200785 (A052905 n + 9).toNat

end

end A200788.P10638891647987637934

namespace A200788

/-- `A200785(A052905(n)+9)` -/
def P10638891647987637934.Spec : Prop :=
  ∀ n, P10638891647987637934.a n = A200788 (n + 1)

end A200788

/-!
# A200789: Number of 0..n arrays x(0..6) of 7 elements without any two consecutive increases.

The programs for A200789, the canonical program `A200789.P15623580674303903858` is in `Seq.B000.C033`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A200789 has offset 1).

The definition of A200789 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A200789.P15623580674303903858

`ogf((128+767x+960x^2+123x^3+60x^4-28x^5+8x^6-x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`

The canonical program, it is in `Seq.B000.C033`.
-/

namespace A200789

/-- `ogf((128+767x+960x^2+123x^3+60x^4-28x^5+8x^6-x^7)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P15623580674303903858.Spec : Prop :=
  ∀ n, P15623580674303903858.a n = A200789 (n + 1)

theorem P15623580674303903858.correct : P15623580674303903858.Spec := by
  intro n
  simp only [A200789, Nat.add_sub_cancel]

end A200789

/-! ## A200789.P2886287528385252799

`A200785(A167499(n+3))`
-/

namespace A200789.P2886287528385252799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200785 (A167499 (n + 3)).toNat

end

end A200789.P2886287528385252799

namespace A200789

/-- `A200785(A167499(n+3))` -/
def P2886287528385252799.Spec : Prop :=
  ∀ n, P2886287528385252799.a n = A200789 (n + 1)

end A200789

/-!
# A200790: Number of 0..n arrays x(0..7) of 8 elements without any two consecutive increases.

The programs for A200790, there is no canonical definition to state claims against.
-/

/-! ## A200790.P4836094146836349048

`A200785(A167499(n+4)+1)`
-/

namespace A200790.P4836094146836349048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200785 (A167499 (n + 4) + 1).toNat

end

end A200790.P4836094146836349048

/-!
# A200791: Number of 0..n arrays x(0..8) of 9 elements without any two consecutive increases.

The programs for A200791, there is no canonical definition to state claims against.
-/

/-! ## A200791.P14858248094536058206

`A200785(A167499(n+5)+2)`
-/

namespace A200791.P14858248094536058206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200785 (A167499 (n + 5) + 2).toNat

end

end A200791.P14858248094536058206

/-!
# A200792: Number of partitions of n such that the number of parts and the greatest part are not coprime.

The programs for A200792, there is no canonical definition to state claims against.
-/

/-! ## A200792.P1287695134615294352

`Δ[A000070(n)]-A200750(n+1)`
-/

namespace A200792.P1287695134615294352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000070 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A200750 (n + 1)

end

end A200792.P1287695134615294352

/-! ## A200792.P17756129509754254815

`record[A035363(n)]-A200750(n+1)`
-/

namespace A200792.P17756129509754254815
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200750 (n + 1)

end

end A200792.P17756129509754254815

/-! ## A200792.P3319354463775609132

`record[A035377(n)]-A200750(n+1)`
-/

namespace A200792.P3319354463775609132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035377 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200750 (n + 1)

end

end A200792.P3319354463775609132

/-! ## A200792.P16832439667794770056

`record[A035444(n)]-A200750(n+1)`
-/

namespace A200792.P16832439667794770056
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035444 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200750 (n + 1)

end

end A200792.P16832439667794770056

/-! ## A200792.P17475872267685021329

`record[A114099(n)]-A200750(n+1)`
-/

namespace A200792.P17475872267685021329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114099 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A200750 (n + 1)

end

end A200792.P17475872267685021329

/-! ## A200792.P16093057444703068891

`A000041(n+1)-A200750(n+1)`
-/

namespace A200792.P16093057444703068891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 (n + 1) - A200750 (n + 1)

end

end A200792.P16093057444703068891

/-! ## A200792.P1583816878209022435

`A035363(2*(n+1))-A200750(n+1)`
-/

namespace A200792.P1583816878209022435
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035363 (2 * (n + 1)) - A200750 (n + 1)

end

end A200792.P1583816878209022435

/-! ## A200792.P12925668913468292796

`A000041(A000027(n+1))%A200750(n+1)`
-/

namespace A200792.P12925668913468292796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 (A000027 (n + 1)).toNat) (A200750 (n + 1))

end

end A200792.P12925668913468292796

/-! ## A200792.P3570553571809296412

`A000041(A007318(A034856(n+1)))%A200750(n+1)`
-/

namespace A200792.P3570553571809296412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000041 (A007318 (A034856 (n + 1)).toNat).toNat) (A200750 (n + 1))

end

end A200792.P3570553571809296412

/-!
# A200793: The number of forests on n nodes of rooted labeled binary trees (each node has degree <=2).

The programs for A200793, there is no canonical definition to state claims against.
-/

/-! ## A200793.P12794270872113674152

`∑{d}[∏[1-2*n], A123070(#)]`
-/

namespace A200793.P12794270872113674152
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (2 * n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A123070 d

end

end A200793.P12794270872113674152

/-! ## A200793.P4681300651318488608

`A266190(A145158(n))`
-/

namespace A200793.P4681300651318488608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266190 (A145158 n).toNat

end

end A200793.P4681300651318488608

/-!
# A200794: Number of n X n 0..3 arrays with values 0..3 introduced in row major order and each element equal to no more than two horizontal and vertical neighbors.

The programs for A200794, there is no canonical definition to state claims against.
-/

/-! ## A200794.P6943161895013115690

`A200801(∑[4*n]+1)`
-/

namespace A200794.P6943161895013115690
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200801 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A200794.P6943161895013115690

/-!
# A200795: Number of n X 2 0..3 arrays with values 0..3 introduced in row major order and each element equal to no more than two horizontal and vertical neighbors.

The programs for A200795, there is no canonical definition to state claims against.
-/

/-! ## A200795.P3619616655546585969

`ogf((2-21x-22x^2+31x^3+68x^4-58x^6-28x^7+16x^8+12x^9)/(1-18x+35x^2+48x^3+11x^4-90x^5-36x^6+12x^7+36x^8))`
-/

namespace A200795.P3619616655546585969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -21, -22, 31, 68, 0, -58, -28, 16, 12] [1, -18, 35, 48, 11, -90, -36, 12, 36] n

end

end A200795.P3619616655546585969

/-! ## A200795.P9421295980469590607

`A200801(∑[n+1]+2)`
-/

namespace A200795.P9421295980469590607
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200801 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A200795.P9421295980469590607

/-! ## A200795.P15135921729458116773

`A241119(∑[n+1]+2)`
-/

namespace A200795.P15135921729458116773
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241119 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A200795.P15135921729458116773

/-! ## A200795.P15986954760244337973

`record[A200801(Δ[A003453(n+5)])]`
-/

namespace A200795.P15986954760244337973
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003453 (n + 5)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200801 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200795.P15986954760244337973

/-! ## A200795.P180289059846218021

`record[gcd(A200801(n+2), A318557(n+2))]`
-/

namespace A200795.P180289059846218021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A200801 (n + 2)) (A318557 (n + 2))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A200795.P180289059846218021

/-!
# A200796: Number of nX3 0..3 arrays with values 0..3 introduced in row major order and each element equal to no more than two horizontal and vertical neighbors.

The programs for A200796, there is no canonical definition to state claims against.
-/

/-! ## A200796.P17778230201199779256

`A200801(∑[n+2]+4)`
-/

namespace A200796.P17778230201199779256
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200801 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A200796.P17778230201199779256

/-!
# A200797: Number of nX4 0..3 arrays with values 0..3 introduced in row major order and each element equal to no more than two horizontal and vertical neighbors.

The programs for A200797, there is no canonical definition to state claims against.
-/

/-! ## A200797.P16779708030409683482

`A200801(∑[n+3]+7)`
-/

namespace A200797.P16779708030409683482
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200801 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A200797.P16779708030409683482

/-!
# A200798: Number of nX5 0..3 arrays with values 0..3 introduced in row major order and each element equal to no more than two horizontal and vertical neighbors.

The programs for A200798, there is no canonical definition to state claims against.
-/

/-! ## A200798.P8957394047302310984

`A200801(Δ[A264443(n)])`
-/

namespace A200798.P8957394047302310984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200801 (f1 (n + 1) - f1 n).toNat

end

end A200798.P8957394047302310984

