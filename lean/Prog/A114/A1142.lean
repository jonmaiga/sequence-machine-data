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
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C045
import Seq.B000.C046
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
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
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
import Seq.B003.C006
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B007.C000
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
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A114200: When the n-th term of this sequence is added to or subtracted from the square of the n-th prime of the form 4k + 1 (i.e., A002144(n)), the result in both cases is a square.

The programs for A114200, there is no canonical definition to state claims against.
-/

/-! ## A114200.P10236837772120804630

`4*A145010(n+1)`
-/

namespace A114200.P10236837772120804630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A145010 (n + 1)

end

end A114200.P10236837772120804630

/-! ## A114200.P7338497756443899233

`A054435(2*A002144(n+1))`
-/

namespace A114200.P7338497756443899233
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054435 (2 * A002144 (n + 1)).toNat

end

end A114200.P7338497756443899233

/-! ## A114200.P11714030249100951093

`2*A145046(n)*A070079(n+1)`
-/

namespace A114200.P11714030249100951093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A145046 n * A070079 (n + 1)

end

end A114200.P11714030249100951093

/-! ## A114200.P15972936881738567219

`(A002365(n+1)+A002365(n+1))*A002366(n+1)`
-/

namespace A114200.P15972936881738567219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002365 (n + 1) + A002365 (n + 1)) * A002366 (n + 1)

end

end A114200.P15972936881738567219

/-! ## A114200.P9845424779976981807

`A008574(A145010(n+1))`
-/

namespace A114200.P9845424779976981807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A145010 (n + 1)).toNat

end

end A114200.P9845424779976981807

/-!
# A114201: a(n) = C(2*n+1,n+1)*C(2*n+6,n).

The programs for A114201, the canonical program `A114201.P13583936649879565724` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114201 has offset 0).

The definition of A114201 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2*n+1, n+1)*C(2*n+6, n)` (program `A114201.P13583936649879565724`, by `A114201.P13583936649879565724.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114201.P13583936649879565724

`C(2*n+1, n+1)*C(2*n+6, n)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114201

/-- `C(2*n+1, n+1)*C(2*n+6, n)` -/
def P13583936649879565724.Spec : Prop :=
  ∀ n, (P13583936649879565724.a n : ℤ) = A114201 n

theorem P13583936649879565724.correct : P13583936649879565724.Spec := by
  intro n
  simp only [A114201]

end A114201

/-! ## A114201.P5495833644765306462

`∏[4-2/(n+1)]/2*A193635(∑[n+3])`
-/

namespace A114201.P5495833644765306462
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  4 - 2 / (n + 1 : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∏ j ∈ Finset.range (n + 1), f1 j) / 2 * (A193635 (∑ j ∈ Finset.range (n + 1), f2 j) : ℚ)

end

end A114201.P5495833644765306462

namespace A114201

/-- `∏[4-2/(n+1)]/2*A193635(∑[n+3])` -/
def P5495833644765306462.Spec : Prop :=
  ∀ n, P5495833644765306462.a n = (A114201 n : ℚ)

end A114201

/-! ## A114201.P6044973678926584340

`A001700(n)*A002696(n+3)`
-/

namespace A114201.P6044973678926584340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001700 n * A002696 (n + 3)

end

end A114201.P6044973678926584340

namespace A114201

/-- `A001700(n)*A002696(n+3)` -/
def P6044973678926584340.Spec : Prop :=
  ∀ n, P6044973678926584340.a n = A114201 n

end A114201

/-! ## A114201.P5662047403570237914

`∑[A097613(n+1)]*A002696(n+3)`
-/

namespace A114201.P5662047403570237914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097613 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * A002696 (n + 3)

end

end A114201.P5662047403570237914

namespace A114201

/-- `∑[A097613(n+1)]*A002696(n+3)` -/
def P5662047403570237914.Spec : Prop :=
  ∀ n, P5662047403570237914.a n = A114201 n

end A114201

/-! ## A114201.P7488325286075204346

`record[A141811(n+1)]*A002696(n+3)`
-/

namespace A114201.P7488325286075204346
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) * A002696 (n + 3)

end

end A114201.P7488325286075204346

namespace A114201

/-- `record[A141811(n+1)]*A002696(n+3)` -/
def P7488325286075204346.Spec : Prop :=
  ∀ n, P7488325286075204346.a n = A114201 n

end A114201

/-! ## A114201.P1168488910509841310

`A002661(2*n+1)*A002696(n+3)`
-/

namespace A114201.P1168488910509841310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002661 (2 * n + 1) * A002696 (n + 3)

end

end A114201.P1168488910509841310

namespace A114201

/-- `A002661(2*n+1)*A002696(n+3)` -/
def P1168488910509841310.Spec : Prop :=
  ∀ n, P1168488910509841310.a n = A114201 n

end A114201

/-! ## A114201.P16897919502476119186

`(2*n+1)*A329687(3*n)*A002696(n+3)`
-/

namespace A114201.P16897919502476119186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n + 1 : ℤ) * A329687 (3 * n) * A002696 (n + 3)

end

end A114201.P16897919502476119186

namespace A114201

/-- `(2*n+1)*A329687(3*n)*A002696(n+3)` -/
def P16897919502476119186.Spec : Prop :=
  ∀ n, P16897919502476119186.a n = A114201 n

end A114201

/-! ## A114201.P10461578841783839637

`(A001791(n)+A000984(n))*A002696(n+3)`
-/

namespace A114201.P10461578841783839637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001791 n + A000984 n) * A002696 (n + 3)

end

end A114201.P10461578841783839637

namespace A114201

/-- `(A001791(n)+A000984(n))*A002696(n+3)` -/
def P10461578841783839637.Spec : Prop :=
  ∀ n, P10461578841783839637.a n = A114201 n

end A114201

/-! ## A114201.P2631448370001854400

`(A003516(n+3)-A002694(n+3))*A001700(n)`
-/

namespace A114201.P2631448370001854400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A003516 (n + 3) - A002694 (n + 3)) * A001700 n

end

end A114201.P2631448370001854400

namespace A114201

/-- `(A003516(n+3)-A002694(n+3))*A001700(n)` -/
def P2631448370001854400.Spec : Prop :=
  ∀ n, P2631448370001854400.a n = A114201 n

end A114201

/-! ## A114201.P4825899736517988388

`A062190(2*n*(n+2)+1)`
-/

namespace A114201.P4825899736517988388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062190 (2 * n * (n + 2) + 1)

end

end A114201.P4825899736517988388

namespace A114201

/-- `A062190(2*n*(n+2)+1)` -/
def P4825899736517988388.Spec : Prop :=
  ∀ n, P4825899736517988388.a n = A114201 n

end A114201

/-!
# A114202: A Pascal-Jacobsthal triangle.

The programs for A114202, there is no canonical definition to state claims against.
-/

/-! ## A114202.P2224752194501144074

`A375244(A081577(n))`
-/

namespace A114202.P2224752194501144074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375244 (A081577 n).toNat

end

end A114202.P2224752194501144074

/-! ## A114202.P596152189129345821

`A181672(A338934(n))`
-/

namespace A114202.P596152189129345821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181672 (A338934 n).toNat

end

end A114202.P596152189129345821

/-! ## A114202.P14806068122101093765

`A228881(A202756(n+1))`
-/

namespace A114202.P14806068122101093765
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A228881 (A202756 (n + 1)).toNat

end

end A114202.P14806068122101093765

/-!
# A114203: Row sums of a Pascal-Jacobsthal triangle.

The programs for A114203, the canonical program `A114203.P17904306399853117387` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114203 has offset 0).

The definition of A114203 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114203.P6630775718844213927

`ogf((1-2x+x^2)/(1-4x+5x^2-2x^3-2x^4))`
-/

namespace A114203.P6630775718844213927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -2, 1] [1, -4, 5, -2, -2] n

end

end A114203.P6630775718844213927

namespace A114203

/-- `ogf((1-2x+x^2)/(1-4x+5x^2-2x^3-2x^4))` -/
def P6630775718844213927.Spec : Prop :=
  ∀ n, P6630775718844213927.a n = A114203 n

/-- Found by the tactic `generating_function`. -/
theorem P6630775718844213927.correct : P6630775718844213927.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114203, Nat.add_sub_cancel, A114203.P6630775718844213927.a, A114203.P17904306399853117387.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A114203

/-! ## A114203.P17904306399853117387

`4*a(n-1)-5*a(n-2)+2*a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=8`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114203

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)+2*a(n-4)` -/
def P17904306399853117387.Spec : Prop :=
  ∀ n, P17904306399853117387.a n = A114203 n

theorem P17904306399853117387.correct : P17904306399853117387.Spec := by
  intro n
  simp only [A114203]

end A114203

/-! ## A114203.P3166175103364721744

`Δ[A101892(n+1)]`
-/

namespace A114203.P3166175103364721744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114203.P3166175103364721744

namespace A114203

/-- `Δ[A101892(n+1)]` -/
def P3166175103364721744.Spec : Prop :=
  ∀ n, P3166175103364721744.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3166175103364721744.correct : P3166175103364721744.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P3166175103364721744.f1, A114203.P3166175103364721744.a, A114203.P17904306399853117387.a] [A101892, A101892.P15812653183657537113.a]

end A114203

/-! ## A114203.P268055540198647494

`Δ[record[A101892(A028242(n))]]`
-/

namespace A114203.P268055540198647494
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 (A028242 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114203.P268055540198647494

namespace A114203

/-- `Δ[record[A101892(A028242(n))]]` -/
def P268055540198647494.Spec : Prop :=
  ∀ n, P268055540198647494.a n = A114203 n

end A114203

/-! ## A114203.P13652794325288419505

`∑[A001333(n)-A101892(n)]`
-/

namespace A114203.P13652794325288419505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n - A101892 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114203.P13652794325288419505

namespace A114203

/-- `∑[A001333(n)-A101892(n)]` -/
def P13652794325288419505.Spec : Prop :=
  ∀ n, P13652794325288419505.a n = A114203 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P13652794325288419505.correct : P13652794325288419505.Spec := by
  sequence_tactic Tactics.window7_closers_references [A114203] [A114203.P13652794325288419505.f1, A114203.P13652794325288419505.a, A114203.P17904306399853117387.a] [A001333, A001333.P7655660048620087713.a, A101892, A101892.P15812653183657537113.a]

end A114203

/-! ## A114203.P13791365482877373834

`A000129(n+1)-A373358(n)`
-/

namespace A114203.P13791365482877373834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 (n + 1) - A373358 n

end

end A114203.P13791365482877373834

namespace A114203

/-- `A000129(n+1)-A373358(n)` -/
def P13791365482877373834.Spec : Prop :=
  ∀ n, P13791365482877373834.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13791365482877373834.correct : P13791365482877373834.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P13791365482877373834.a, A114203.P17904306399853117387.a] [A000129, A000129.P3563729298025900801.a, A373358, A373358.P11543098806142221436.a]

end A114203

/-! ## A114203.P15906079636493549363

`A215928(n+1)-A373358(n)`
-/

namespace A114203.P15906079636493549363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 (n + 1) - A373358 n

end

end A114203.P15906079636493549363

namespace A114203

/-- `A215928(n+1)-A373358(n)` -/
def P15906079636493549363.Spec : Prop :=
  ∀ n, P15906079636493549363.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15906079636493549363.correct : P15906079636493549363.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P15906079636493549363.a, A114203.P17904306399853117387.a] [A215928, A215928.P9292469542158918024.a, A373358, A373358.P11543098806142221436.a]

end A114203

/-! ## A114203.P14036762662810860288

`A101892(n+2)-A101892(n+1)`
-/

namespace A114203.P14036762662810860288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 (n + 2) - A101892 (n + 1)

end

end A114203.P14036762662810860288

namespace A114203

/-- `A101892(n+2)-A101892(n+1)` -/
def P14036762662810860288.Spec : Prop :=
  ∀ n, P14036762662810860288.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14036762662810860288.correct : P14036762662810860288.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P14036762662810860288.a, A114203.P17904306399853117387.a] [A101892, A101892.P15812653183657537113.a]

end A114203

/-! ## A114203.P1144429490693803230

`A009545(n+1)+2*A373358(n)`
-/

namespace A114203.P1144429490693803230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009545 (n + 1) + 2 * A373358 n

end

end A114203.P1144429490693803230

namespace A114203

/-- `A009545(n+1)+2*A373358(n)` -/
def P1144429490693803230.Spec : Prop :=
  ∀ n, P1144429490693803230.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1144429490693803230.correct : P1144429490693803230.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P1144429490693803230.a, A114203.P17904306399853117387.a] [A009545, A009545.P3649878572304201088.a, A373358, A373358.P11543098806142221436.a]

end A114203

/-! ## A114203.P16445578524186520715

`A101892(n+1)+A146559(n)+A101892(n)`
-/

namespace A114203.P16445578524186520715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 (n + 1) + (A146559 n + A101892 n)

end

end A114203.P16445578524186520715

namespace A114203

/-- `A101892(n+1)+A146559(n)+A101892(n)` -/
def P16445578524186520715.Spec : Prop :=
  ∀ n, P16445578524186520715.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16445578524186520715.correct : P16445578524186520715.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P16445578524186520715.a, A114203.P17904306399853117387.a] [A101892, A101892.P15812653183657537113.a, A146559, A146559.P10823798363315330489.a]

end A114203

/-! ## A114203.P10613740351946437785

`Δ[Δ[A373358(n)]]`
-/

namespace A114203.P10613740351946437785
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373358 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114203.P10613740351946437785

namespace A114203

/-- `Δ[Δ[A373358(n)]]` -/
def P10613740351946437785.Spec : Prop :=
  ∀ n, P10613740351946437785.a n = A114203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10613740351946437785.correct : P10613740351946437785.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A114203] [A114203.P10613740351946437785.f2, A114203.P10613740351946437785.f1, A114203.P10613740351946437785.a, A114203.P17904306399853117387.a] [A373358, A373358.P11543098806142221436.a]

end A114203

/-! ## A114203.P413108685694170652

`Δ[record[A101892(A025581(n))]]`
-/

namespace A114203.P413108685694170652
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 (A025581 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114203.P413108685694170652

namespace A114203

/-- `Δ[record[A101892(A025581(n))]]` -/
def P413108685694170652.Spec : Prop :=
  ∀ n, P413108685694170652.a n = A114203 n

end A114203

/-! ## A114203.P18377643300178622325

`Δ[record[A101892(A002262(n))]]`
-/

namespace A114203.P18377643300178622325
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101892 (A002262 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114203.P18377643300178622325

namespace A114203

/-- `Δ[record[A101892(A002262(n))]]` -/
def P18377643300178622325.Spec : Prop :=
  ∀ n, P18377643300178622325.a n = A114203 n

end A114203

/-!
# A114204: Sum {binomial(n,k)^2*J(k+1),k,0,n} with J(n)=A001045(n).

The programs for A114204, there is no canonical definition to state claims against.
-/

/-! ## A114204.P3018240785378889764

`A114202(∑[4*n])`
-/

namespace A114204.P3018240785378889764
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114202 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A114204.P3018240785378889764

/-! ## A114204.P1267925421877494946

`record[A114202(A265225(n))]`
-/

namespace A114204.P1267925421877494946
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114202 (A265225 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114204.P1267925421877494946

/-!
# A114205: Write decimal expansion of 1/n as 0.PPP...PQQQ..., where QQQ... is the cyclic part. If the expansion does not terminate, any leading 0's in QQQ... are regarded as being at the end of the PPP...P part. Sequence gives PPP...P, right justified, with leading zeros omitted.

The programs for A114205, there is no canonical definition to state claims against.
-/

/-! ## A114205.P9688429784408369222

`A175555(6*A037343(n+1))`
-/

namespace A114205.P9688429784408369222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175555 (6 * A037343 (n + 1)).toNat

end

end A114205.P9688429784408369222

/-! ## A114205.P15815987851817449101

`A000027(A276348(n+2))%A276348(n+1)`
-/

namespace A114205.P15815987851817449101
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000027 (A276348 (n + 2)).toNat) (A276348 (n + 1))

end

end A114205.P15815987851817449101

/-!
# A114206: Length of the preperiodic part of the decimal expansion of 1/n, and also leading zeros from the period part if the preperiodic digits are all 0's (if any).

The programs for A114206, the canonical program `A114206.P16844957849663853845` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114206 has offset 2).

The definition of A114206 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A051628, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A114206.P16844957849663853845

`max(A004216(n+2), A051628(n+2))`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A114206

/-- `max(A004216(n+2), A051628(n+2))` -/
def P16844957849663853845.Spec : Prop :=
  ∀ n, P16844957849663853845.a n = A114206 (n + 2)

theorem P16844957849663853845.correct : P16844957849663853845.Spec := by
  intro n
  simp only [A114206, Nat.add_sub_cancel]

end A114206

/-! ## A114206.P3689588278971606493

`A374206(A280345(n))`
-/

namespace A114206.P3689588278971606493
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374206 (A280345 n).toNat

end

end A114206.P3689588278971606493

namespace A114206

/-- `A374206(A280345(n))` -/
def P3689588278971606493.Spec : Prop :=
  ∀ n, P3689588278971606493.a n = A114206 (n + 2)

end A114206

/-! ## A114206.P7868063970709242939

`A358217(A167337(n+2))`
-/

namespace A114206.P7868063970709242939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358217 (A167337 (n + 2)).toNat

end

end A114206.P7868063970709242939

namespace A114206

/-- `A358217(A167337(n+2))` -/
def P7868063970709242939.Spec : Prop :=
  ∀ n, P7868063970709242939.a n = A114206 (n + 2)

end A114206

/-! ## A114206.P6283916240031303888

`A375670(A166663(n+2))`
-/

namespace A114206.P6283916240031303888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A375670 (A166663 (n + 2)).toNat

end

end A114206.P6283916240031303888

namespace A114206

/-- `A375670(A166663(n+2))` -/
def P6283916240031303888.Spec : Prop :=
  ∀ n, P6283916240031303888.a n = A114206 (n + 2)

end A114206

/-!
# A114208: Number of permutations of [n] having exactly one fixed point and avoiding the patterns 123 and 231.

The programs for A114208, the canonical program `A114208.P17444687452238749692` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114208 has offset 1).

The definition of A114208 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114208.P17444687452238749692

`ogf((1+x+x^2+2x^3+2x^4+2x^5+2x^6)/(1+x-2x^2-3x^3+3x^5+2x^6-x^7-x^8))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114208

/-- `ogf((1+x+x^2+2x^3+2x^4+2x^5+2x^6)/(1+x-2x^2-3x^3+3x^5+2x^6-x^7-x^8))` -/
def P17444687452238749692.Spec : Prop :=
  ∀ n, P17444687452238749692.a n = A114208 (n + 1)

theorem P17444687452238749692.correct : P17444687452238749692.Spec := by
  intro n
  simp only [A114208, Nat.add_sub_cancel]

end A114208

/-! ## A114208.P14089421638251111156

`∑[n]+1-(A114210(n+1)+A114209(n+1))`
-/

namespace A114208.P14089421638251111156
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j + 1 : ℕ) : ℤ) - (A114210 (n + 1) + A114209 (n + 1))

end

end A114208.P14089421638251111156

namespace A114208

/-- `∑[n]+1-(A114210(n+1)+A114209(n+1))` -/
def P14089421638251111156.Spec : Prop :=
  ∀ n, P14089421638251111156.a n = A114208 (n + 1)

end A114208

/-!
# A114209: Number of permutations of [n] having exactly two fixed points and avoiding the patterns 123 and 231.

The programs for A114209, the canonical program `A114209.P17958713309836693873` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114209 has offset 1).

The definition of A114209 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114209.P17958713309836693873

`ogf(x/(1-2x^2-x^3+x^4+2x^5-x^7))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114209

/-- `ogf(x/(1-2x^2-x^3+x^4+2x^5-x^7))` -/
def P17958713309836693873.Spec : Prop :=
  ∀ n, P17958713309836693873.a n = A114209 (n + 1)

theorem P17958713309836693873.correct : P17958713309836693873.Spec := by
  intro n
  simp only [A114209, Nat.add_sub_cancel]

end A114209

/-! ## A114209.P14366745749335692388

`floor(((n%2+1)²+n)²/24)`
-/

namespace A114209.P14366745749335692388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((((n % 2 + 1) ^ 2 + n) ^ 2 : ℕ) : ℚ) / 24⌋

end

end A114209.P14366745749335692388

namespace A114209

/-- `floor(((n%2+1)²+n)²/24)` -/
def P14366745749335692388.Spec : Prop :=
  ∀ n, P14366745749335692388.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P8536439757266541298

`round((n+2)²/12)-a(n-1)` with `a(0)=0`
-/

namespace A114209.P8536439757266541298
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  SequenceMachineLib.roundAway (((n + 2) ^ 2 : ℚ) / 12) - a (n - 1)

end

end A114209.P8536439757266541298

namespace A114209

/-- `round((n+2)²/12)-a(n-1)` -/
def P8536439757266541298.Spec : Prop :=
  ∀ n, P8536439757266541298.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P3530136935876284490

`a(n-3)+∑[n]%(n+1)` with `a(0)=0, a(1)=1, a(2)=0`
-/

namespace A114209.P3530136935876284490
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 0] fun n a =>
  a (n - 3) + (∑ j ∈ Finset.range (n + 1), f1 j) % (n + 1)

end

end A114209.P3530136935876284490

namespace A114209

/-- `a(n-3)+∑[n]%(n+1)` -/
def P3530136935876284490.Spec : Prop :=
  ∀ n, (P3530136935876284490.a n : ℤ) = A114209 (n + 1)

end A114209

/-! ## A114209.P18045634184676534412

`∑[∑[char[3*n]]]-C(floor(n/2)+2, 2)`
-/

namespace A114209.P18045634184676534412
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2 : ℤ)

end

end A114209.P18045634184676534412

namespace A114209

/-- `∑[∑[char[3*n]]]-C(floor(n/2)+2, 2)` -/
def P18045634184676534412.Spec : Prop :=
  ∀ n, P18045634184676534412.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P15698309706043069399

`∑[∑[char[3*n]]-∑[n+1]%(n+2)]`
-/

namespace A114209.P15698309706043069399
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = n then 1 else 0

def f4 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - (((∑ j ∈ Finset.range (n + 1), f4 j) % (n + 2) : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114209.P15698309706043069399

namespace A114209

/-- `∑[∑[char[3*n]]-∑[n+1]%(n+2)]` -/
def P15698309706043069399.Spec : Prop :=
  ∀ n, P15698309706043069399.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P9061126778830629604

`floor((C(xor(1, n+3), 3)/(n+1)+1)/4)`
-/

namespace A114209.P9061126778830629604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.choose (Nat.xor 1 (n + 3)) 3 : ℚ) / (n + 1 : ℚ) + 1) / 4⌋

end

end A114209.P9061126778830629604

namespace A114209

/-- `floor((C(xor(1, n+3), 3)/(n+1)+1)/4)` -/
def P9061126778830629604.Spec : Prop :=
  ∀ n, P9061126778830629604.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P5571955806291269177

`A008731(abs(1-n))`
-/

namespace A114209.P5571955806291269177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008731 |1 - (n : ℤ)|.toNat

end

end A114209.P5571955806291269177

namespace A114209

/-- `A008731(abs(1-n))` -/
def P5571955806291269177.Spec : Prop :=
  ∀ n, P5571955806291269177.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P10243050748529387409

`A130518(A052938(n))`
-/

namespace A114209.P10243050748529387409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A052938 n).toNat

end

end A114209.P10243050748529387409

namespace A114209

/-- `A130518(A052938(n))` -/
def P10243050748529387409.Spec : Prop :=
  ∀ n, P10243050748529387409.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P15365531896058690918

`A001399(n)-A008731(n)`
-/

namespace A114209.P15365531896058690918
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n - A008731 n

end

end A114209.P15365531896058690918

namespace A114209

/-- `A001399(n)-A008731(n)` -/
def P15365531896058690918.Spec : Prop :=
  ∀ n, P15365531896058690918.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P1613922928219871373

`A211004(n+1)-A008805(n)`
-/

namespace A114209.P1613922928219871373
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211004 (n + 1) - A008805 n

end

end A114209.P1613922928219871373

namespace A114209

/-- `A211004(n+1)-A008805(n)` -/
def P1613922928219871373.Spec : Prop :=
  ∀ n, P1613922928219871373.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P7683584646741928772

`A114210(n+1)-A124093(n)`
-/

namespace A114209.P7683584646741928772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114210 (n + 1) - A124093 n

end

end A114209.P7683584646741928772

namespace A114209

/-- `A114210(n+1)-A124093(n)` -/
def P7683584646741928772.Spec : Prop :=
  ∀ n, P7683584646741928772.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P12996128677908199703

`A274830(n+1)-A393678(n)`
-/

namespace A114209.P12996128677908199703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274830 (n + 1) - A393678 n

end

end A114209.P12996128677908199703

namespace A114209

/-- `A274830(n+1)-A393678(n)` -/
def P12996128677908199703.Spec : Prop :=
  ∀ n, P12996128677908199703.a n = A114209 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P12996128677908199703.correct : P12996128677908199703.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114209, Nat.add_sub_cancel, A114209.P12996128677908199703.a, A114209.P17958713309836693873.a, A274830, A274830.P11708419349371294296.a, A393678, A393678.P16894942421807432163.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A114209

/-! ## A114209.P2469989974283297109

`A266769(n)-A053090(n+3)`
-/

namespace A114209.P2469989974283297109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266769 n - A053090 (n + 3)

end

end A114209.P2469989974283297109

namespace A114209

/-- `A266769(n)-A053090(n+3)` -/
def P2469989974283297109.Spec : Prop :=
  ∀ n, P2469989974283297109.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P12771870321759965723

`A001400(n)-(A026810(n)+A008731(n))`
-/

namespace A114209.P12771870321759965723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001400 n - (A026810 n + A008731 n)

end

end A114209.P12771870321759965723

namespace A114209

/-- `A001400(n)-(A026810(n)+A008731(n))` -/
def P12771870321759965723.Spec : Prop :=
  ∀ n, P12771870321759965723.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P4426127562485071069

`A309683(xor(1, n+1))`
-/

namespace A114209.P4426127562485071069
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309683 (Nat.xor 1 (n + 1))

end

end A114209.P4426127562485071069

namespace A114209

/-- `A309683(xor(1, n+1))` -/
def P4426127562485071069.Spec : Prop :=
  ∀ n, P4426127562485071069.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P8972815872723633586

`floor(A008796(n+1)/2)`
-/

namespace A114209.P8972815872723633586
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A008796 (n + 1) : ℚ) / 2⌋

end

end A114209.P8972815872723633586

namespace A114209

/-- `floor(A008796(n+1)/2)` -/
def P8972815872723633586.Spec : Prop :=
  ∀ n, P8972815872723633586.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P8548419341001585301

`A005044(n+2)+A005044(n)`
-/

namespace A114209.P8548419341001585301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005044 (n + 2) + A005044 n

end

end A114209.P8548419341001585301

namespace A114209

/-- `A005044(n+2)+A005044(n)` -/
def P8548419341001585301.Spec : Prop :=
  ∀ n, P8548419341001585301.a n = A114209 (n + 1)

end A114209

/-! ## A114209.P14431906121738114698

`A001840(n+1)-A008805(n)`
-/

namespace A114209.P14431906121738114698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001840 (n + 1) - A008805 n

end

end A114209.P14431906121738114698

namespace A114209

/-- `A001840(n+1)-A008805(n)` -/
def P14431906121738114698.Spec : Prop :=
  ∀ n, P14431906121738114698.a n = A114209 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14431906121738114698.correct : P14431906121738114698.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114209, Nat.add_sub_cancel, A114209.P14431906121738114698.a, A114209.P17958713309836693873.a, A001840, A001840.P3786168868741047916.a, A008805, A008805.P1560584299711762519.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1] [1, -2, 1, -1, 2, -1] [1, 2, 1] [1, 0, -2, -1, 1, 2, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 5 = m + 2 by omega, show m + 2 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A114209

/-! ## A114209.P9044982723628969714

`A008805(n+1)-A001399(n+1)`
-/

namespace A114209.P9044982723628969714
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008805 (n + 1) - A001399 (n + 1)

end

end A114209.P9044982723628969714

namespace A114209

/-- `A008805(n+1)-A001399(n+1)` -/
def P9044982723628969714.Spec : Prop :=
  ∀ n, P9044982723628969714.a n = A114209 (n + 1)

end A114209

/-!
# A114210: Number of derangements of [n] avoiding the patterns 123 and 231.

The programs for A114210, the canonical program `A114210.P12712663664200539719` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114210 has offset 1).

The definition of A114210 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114210.P12712663664200539719

`ogf((x+2x^2+2x^3+2x^4+2x^5+x^6+x^7)/(1+x-2x^2-3x^3+3x^5+2x^6-x^7-x^8))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114210

/-- `ogf((x+2x^2+2x^3+2x^4+2x^5+x^6+x^7)/(1+x-2x^2-3x^3+3x^5+2x^6-x^7-x^8))` -/
def P12712663664200539719.Spec : Prop :=
  ∀ n, P12712663664200539719.a n = A114210 (n + 1)

theorem P12712663664200539719.correct : P12712663664200539719.Spec := by
  intro n
  simp only [A114210, Nat.add_sub_cancel]

end A114210

/-! ## A114210.P5748573346667893311

`C(n+1, 2)+1-A114208(n+1)-A114209(n+1)`
-/

namespace A114210.P5748573346667893311
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 1) 2 + 1 : ℤ) - A114208 (n + 1) - A114209 (n + 1)

end

end A114210.P5748573346667893311

namespace A114210

/-- `C(n+1, 2)+1-A114208(n+1)-A114209(n+1)` -/
def P5748573346667893311.Spec : Prop :=
  ∀ n, P5748573346667893311.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P14163795220227250827

`A124093(n)+A114209(n+1)`
-/

namespace A114210.P14163795220227250827
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + A114209 (n + 1)

end

end A114210.P14163795220227250827

namespace A114210

/-- `A124093(n)+A114209(n+1)` -/
def P14163795220227250827.Spec : Prop :=
  ∀ n, P14163795220227250827.a n = A114210 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P14163795220227250827.correct : P14163795220227250827.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114210, Nat.add_sub_cancel, A114210.P14163795220227250827.a, A114210.P12712663664200539719.a, A114209, A114209.P17958713309836693873.a, A124093, A124093.P13548339268058248860.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1, 2, 2, 2, 2, 1, 1] [1, 1, -2, -3, 0, 3, 2, -1, -1] [1] [1, 1, -2, -3, 0, 3, 2, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, 1] [1, 0, -2, -1, 1, 2, 0, -1] [1, 1] [1, 1, -2, -3, 0, 3, 2, -1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 7 - 6 = m + 1 by omega, show m + 1 < m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show m + 2 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A114210

/-! ## A114210.P13268473829079715607

`A130518(A052938(n))+A124093(n)`
-/

namespace A114210.P13268473829079715607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A052938 n).toNat + A124093 n

end

end A114210.P13268473829079715607

namespace A114210

/-- `A130518(A052938(n))+A124093(n)` -/
def P13268473829079715607.Spec : Prop :=
  ∀ n, P13268473829079715607.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P8832897935068053798

`A124093(n)+A008731(abs(A023443(n)))`
-/

namespace A114210.P8832897935068053798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + A008731 |A023443 n|.toNat

end

end A114210.P8832897935068053798

namespace A114210

/-- `A124093(n)+A008731(abs(A023443(n)))` -/
def P8832897935068053798.Spec : Prop :=
  ∀ n, P8832897935068053798.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P7946960171055664681

`A001399(n)+A124093(n)-A008731(n)`
-/

namespace A114210.P7946960171055664681
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001399 n + (A124093 n - A008731 n)

end

end A114210.P7946960171055664681

namespace A114210

/-- `A001399(n)+A124093(n)-A008731(n)` -/
def P7946960171055664681.Spec : Prop :=
  ∀ n, P7946960171055664681.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P10770368990835164148

`A124093(n)+A008799(A165754(n))`
-/

namespace A114210.P10770368990835164148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + A008799 (A165754 n).toNat

end

end A114210.P10770368990835164148

namespace A114210

/-- `A124093(n)+A008799(A165754(n))` -/
def P10770368990835164148.Spec : Prop :=
  ∀ n, P10770368990835164148.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P17786255646502971119

`A124093(n)+Δ[A008763(n+2)]`
-/

namespace A114210.P17786255646502971119
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008763 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + (f1 (n + 1) - f1 n)

end

end A114210.P17786255646502971119

namespace A114210

/-- `A124093(n)+Δ[A008763(n+2)]` -/
def P17786255646502971119.Spec : Prop :=
  ∀ n, P17786255646502971119.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P5875095822914641166

`A130518(A028242(n+3))+A124093(n)`
-/

namespace A114210.P5875095822914641166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130518 (A028242 (n + 3)).toNat + A124093 n

end

end A114210.P5875095822914641166

namespace A114210

/-- `A130518(A028242(n+3))+A124093(n)` -/
def P5875095822914641166.Spec : Prop :=
  ∀ n, P5875095822914641166.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P3396832861841519868

`A124093(n)+A004526(A008796(n+1))`
-/

namespace A114210.P3396832861841519868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + A004526 (A008796 (n + 1)).toNat

end

end A114210.P3396832861841519868

namespace A114210

/-- `A124093(n)+A004526(A008796(n+1))` -/
def P3396832861841519868.Spec : Prop :=
  ∀ n, P3396832861841519868.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P17266939052555810347

`A124093(n)+A002264(Δ[A053307(n)])`
-/

namespace A114210.P17266939052555810347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053307 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + A002264 (f1 (n + 1) - f1 n).toNat

end

end A114210.P17266939052555810347

namespace A114210

/-- `A124093(n)+A002264(Δ[A053307(n)])` -/
def P17266939052555810347.Spec : Prop :=
  ∀ n, P17266939052555810347.a n = A114210 (n + 1)

end A114210

/-! ## A114210.P6641605522720859251

`A124093(n)+A002264(A008795(n+1))`
-/

namespace A114210.P6641605522720859251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124093 n + A002264 (A008795 (n + 1)).toNat

end

end A114210.P6641605522720859251

namespace A114210

/-- `A124093(n)+A002264(A008795(n+1))` -/
def P6641605522720859251.Spec : Prop :=
  ∀ n, P6641605522720859251.a n = A114210 (n + 1)

end A114210

/-!
# A114211: a(n) = (5*n^3+12*n^2+n+6)/6.

The programs for A114211, the canonical program `A114211.P17020909386181903767` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114211 has offset 0).

The definition of A114211 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114211.anchor (n : ℕ) : (A114211 n : ℚ) = (5 * n ^ 3 + 12 * n ^ 2 + n + 6 : ℚ) / 6` in `Proof.A114.A114211`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114211.P793016417394041670

`ogf((1+6x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A114211.P793016417394041670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 6, -2] [1, -4, 6, -4, 1] n

end

end A114211.P793016417394041670

namespace A114211

/-- `ogf((1+6x^2-2x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P793016417394041670.Spec : Prop :=
  ∀ n, P793016417394041670.a n = A114211 n

end A114211

/-! ## A114211.P17020909386181903767

`(5*n^3+12*n²+n+6)/6`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114211

/-- `(5*n^3+12*n²+n+6)/6` -/
def P17020909386181903767.Spec : Prop :=
  ∀ n, P17020909386181903767.a n = (A114211 n : ℚ)

end A114211

/-! ## A114211.P9397835377014614280

`a(n-1)+(n-1)*(n+2)+A104249(n)` with `a(0)=1`
-/

namespace A114211.P9397835377014614280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + ((n : ℤ) - 1) * (n + 2 : ℤ) + A104249 n

end

end A114211.P9397835377014614280

namespace A114211

/-- `a(n-1)+(n-1)*(n+2)+A104249(n)` -/
def P9397835377014614280.Spec : Prop :=
  ∀ n, P9397835377014614280.a n = A114211 n

end A114211

/-! ## A114211.P10259772144935459904

`∑[abs(∑[a(n-1)-5])]` with `a(0)=1`
-/

namespace A114211.P10259772144935459904
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P10259772144935459904

namespace A114211

/-- `∑[abs(∑[a(n-1)-5])]` -/
def P10259772144935459904.Spec : Prop :=
  ∀ n, P10259772144935459904.a n = A114211 n

end A114211

/-! ## A114211.P13749226476034192815

`∑[∑[a(n-1)+5]]` with `a(0)=1, a(1)=2, a(2)=9`
-/

namespace A114211.P13749226476034192815
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 9] fun n f2 =>
  f2 (n - 1) + 5

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P13749226476034192815

namespace A114211

/-- `∑[∑[a(n-1)+5]]` -/
def P13749226476034192815.Spec : Prop :=
  ∀ n, (P13749226476034192815.a n : ℤ) = A114211 n

end A114211

/-! ## A114211.P13700049658524271784

`2-∑[∑[a(n-1)-5]]` with `a(0)=1`
-/

namespace A114211.P13700049658524271784
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) - 5

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P13700049658524271784

namespace A114211

/-- `2-∑[∑[a(n-1)-5]]` -/
def P13700049658524271784.Spec : Prop :=
  ∀ n, P13700049658524271784.a n = A114211 n

end A114211

/-! ## A114211.P3331054501067620832

`A162148(n)+1-n`
-/

namespace A114211.P3331054501067620832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162148 n + (1 - (n : ℤ))

end

end A114211.P3331054501067620832

namespace A114211

/-- `A162148(n)+1-n` -/
def P3331054501067620832.Spec : Prop :=
  ∀ n, P3331054501067620832.a n = A114211 n

end A114211

/-! ## A114211.P2244925433492351159

`∑[abs(1-A147875(n))]`
-/

namespace A114211.P2244925433492351159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - A147875 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P2244925433492351159

namespace A114211

/-- `∑[abs(1-A147875(n))]` -/
def P2244925433492351159.Spec : Prop :=
  ∀ n, P2244925433492351159.a n = A114211 n

end A114211

/-! ## A114211.P3780598381452461543

`∑[abs(∑[2-A016861(n)])]`
-/

namespace A114211.P3780598381452461543
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A016861 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |∑ j ∈ Finset.range (n + 1), f2 j|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P3780598381452461543

namespace A114211

/-- `∑[abs(∑[2-A016861(n)])]` -/
def P3780598381452461543.Spec : Prop :=
  ∀ n, P3780598381452461543.a n = A114211 n

end A114211

/-! ## A114211.P6856822579789993907

`∑[abs(∑[n]-A270710(n))]`
-/

namespace A114211.P6856822579789993907
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - A270710 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P6856822579789993907

namespace A114211

/-- `∑[abs(∑[n]-A270710(n))]` -/
def P6856822579789993907.Spec : Prop :=
  ∀ n, P6856822579789993907.a n = A114211 n

end A114211

/-! ## A114211.P16048512938899748795

`A203552(n+1)-2*n`
-/

namespace A114211.P16048512938899748795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203552 (n + 1) - (2 * n : ℤ)

end

end A114211.P16048512938899748795

namespace A114211

/-- `A203552(n+1)-2*n` -/
def P16048512938899748795.Spec : Prop :=
  ∀ n, P16048512938899748795.a n = A114211 n

end A114211

/-! ## A114211.P10521130870958703027

`∑[abs(2-A005891(n)+n)]`
-/

namespace A114211.P10521130870958703027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - A005891 n + (n : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P10521130870958703027

namespace A114211

/-- `∑[abs(2-A005891(n)+n)]` -/
def P10521130870958703027.Spec : Prop :=
  ∀ n, P10521130870958703027.a n = A114211 n

end A114211

/-! ## A114211.P16795506218370910084

`∑[A045943(n)+abs(1-n²)]`
-/

namespace A114211.P16795506218370910084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045943 n + |1 - (n ^ 2 : ℤ)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P16795506218370910084

namespace A114211

/-- `∑[A045943(n)+abs(1-n²)]` -/
def P16795506218370910084.Spec : Prop :=
  ∀ n, P16795506218370910084.a n = A114211 n

end A114211

/-! ## A114211.P11374434078481802779

`∑[abs(1-n)+A116668(n)-1]`
-/

namespace A114211.P11374434078481802779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + (A116668 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P11374434078481802779

namespace A114211

/-- `∑[abs(1-n)+A116668(n)-1]` -/
def P11374434078481802779.Spec : Prop :=
  ∀ n, P11374434078481802779.a n = A114211 n

end A114211

/-! ## A114211.P6004192393136889206

`∑[gcd(∑[5*n-1], A000038(n))]`
-/

namespace A114211.P6004192393136889206
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 * n : ℤ) - 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (∑ j ∈ Finset.range (n + 1), f2 j) (A000038 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114211.P6004192393136889206

namespace A114211

/-- `∑[gcd(∑[5*n-1], A000038(n))]` -/
def P6004192393136889206.Spec : Prop :=
  ∀ n, (P6004192393136889206.a n : ℤ) = A114211 n

end A114211

/-! ## A114211.P4708873319366723729

`A058331(n)+A004068(n)`
-/

namespace A114211.P4708873319366723729
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058331 n + A004068 n

end

end A114211.P4708873319366723729

namespace A114211

/-- `A058331(n)+A004068(n)` -/
def P4708873319366723729.Spec : Prop :=
  ∀ n, P4708873319366723729.a n = A114211 n

end A114211

/-! ## A114211.P9013866018680337620

`A104249(n)+A002413(n)`
-/

namespace A114211.P9013866018680337620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104249 n + A002413 n

end

end A114211.P9013866018680337620

namespace A114211

/-- `A104249(n)+A002413(n)` -/
def P9013866018680337620.Spec : Prop :=
  ∀ n, P9013866018680337620.a n = A114211 n

end A114211

/-! ## A114211.P9423760090415978934

`A132112(n)+A024001(n)`
-/

namespace A114211.P9423760090415978934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132112 n + A024001 n

end

end A114211.P9423760090415978934

namespace A114211

/-- `A132112(n)+A024001(n)` -/
def P9423760090415978934.Spec : Prop :=
  ∀ n, P9423760090415978934.a n = A114211 n

end A114211

/-! ## A114211.P3283135535746852581

`A101986(n)+A100119(n)`
-/

namespace A114211.P3283135535746852581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101986 n + A100119 n

end

end A114211.P3283135535746852581

namespace A114211

/-- `A101986(n)+A100119(n)` -/
def P3283135535746852581.Spec : Prop :=
  ∀ n, P3283135535746852581.a n = A114211 n

end A114211

/-! ## A114211.P1338614116751619575

`A203551(n)+A143689(n)`
-/

namespace A114211.P1338614116751619575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203551 n + A143689 n

end

end A114211.P1338614116751619575

namespace A114211

/-- `A203551(n)+A143689(n)` -/
def P1338614116751619575.Spec : Prop :=
  ∀ n, P1338614116751619575.a n = A114211 n

end A114211

/-!
# A114212: Generalized Gould sequence.

The programs for A114212, the canonical program `A114212.P1173066601031408073` is in `Seq.B007.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114212 has offset 0).

The definition of A114212 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114212.P15959737218162571499

`(A105321(n)+A060632(n))/2`
-/

namespace A114212.P15959737218162571499
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105321 n + A060632 n : ℚ) / 2

end

end A114212.P15959737218162571499

namespace A114212

/-- `(A105321(n)+A060632(n))/2` -/
def P15959737218162571499.Spec : Prop :=
  ∀ n, P15959737218162571499.a n = (A114212 n : ℚ)

end A114212

/-! ## A114212.P12127211125139899043

`(A105321(n)+Δ[A151566(n)])/2`
-/

namespace A114212.P12127211125139899043
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151566 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A105321 n + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A114212.P12127211125139899043

namespace A114212

/-- `(A105321(n)+Δ[A151566(n)])/2` -/
def P12127211125139899043.Spec : Prop :=
  ∀ n, P12127211125139899043.a n = (A114212 n : ℚ)

end A114212

/-! ## A114212.P1173066601031408073

`ceil(or(A038573(n), A105321(n))/2)`

The canonical program, it is in `Seq.B007.C000`.
-/

namespace A114212

/-- `ceil(or(A038573(n), A105321(n))/2)` -/
def P1173066601031408073.Spec : Prop :=
  ∀ n, P1173066601031408073.a n = A114212 n

theorem P1173066601031408073.correct : P1173066601031408073.Spec := by
  intro n
  simp only [A114212]

end A114212

/-! ## A114212.P14377579814320809749

`A233775(n)-A319650(A233775(n))`
-/

namespace A114212.P14377579814320809749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A233775 n - A319650 (A233775 n).toNat

end

end A114212.P14377579814320809749

namespace A114212

/-- `A233775(n)-A319650(A233775(n))` -/
def P14377579814320809749.Spec : Prop :=
  ∀ n, P14377579814320809749.a n = A114212 n

end A114212

/-! ## A114212.P7552870252207439258

`A060632(n)+A173531(n)/A060632(n)`
-/

namespace A114212.P7552870252207439258
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A060632 n : ℚ) + (A173531 n : ℚ) / (A060632 n : ℚ)

end

end A114212.P7552870252207439258

namespace A114212

/-- `A060632(n)+A173531(n)/A060632(n)` -/
def P7552870252207439258.Spec : Prop :=
  ∀ n, P7552870252207439258.a n = (A114212 n : ℚ)

end A114212

/-! ## A114212.P10080295753049365100

`A001281(A105321(n)+A060632(n))`
-/

namespace A114212.P10080295753049365100
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A105321 n + A060632 n).toNat

end

end A114212.P10080295753049365100

namespace A114212

/-- `A001281(A105321(n)+A060632(n))` -/
def P10080295753049365100.Spec : Prop :=
  ∀ n, P10080295753049365100.a n = A114212 n

end A114212

/-! ## A114212.P7356229820809566823

`A004526(A105321(n)+A060632(n))`
-/

namespace A114212.P7356229820809566823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A105321 n + A060632 n).toNat

end

end A114212.P7356229820809566823

namespace A114212

/-- `A004526(A105321(n)+A060632(n))` -/
def P7356229820809566823.Spec : Prop :=
  ∀ n, P7356229820809566823.a n = A114212 n

end A114212

/-! ## A114212.P2787982156874911196

`round(or(A038573(2*n), A105321(n))/2)`
-/

namespace A114212.P2787982156874911196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Int.lor (A038573 (2 * n)) (A105321 n) : ℚ) / 2)

end

end A114212.P2787982156874911196

namespace A114212

/-- `round(or(A038573(2*n), A105321(n))/2)` -/
def P2787982156874911196.Spec : Prop :=
  ∀ n, P2787982156874911196.a n = A114212 n

end A114212

/-! ## A114212.P6355031680675234165

`(or(A038573(4*n), A105321(n))+1)/2`
-/

namespace A114212.P6355031680675234165
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lor (A038573 (4 * n)) (A105321 n) + 1 : ℚ) / 2

end

end A114212.P6355031680675234165

namespace A114212

/-- `(or(A038573(4*n), A105321(n))+1)/2` -/
def P6355031680675234165.Spec : Prop :=
  ∀ n, P6355031680675234165.a n = (A114212 n : ℚ)

end A114212

/-! ## A114212.P1553816208407359926

`A072406(xor(1, n+1))`
-/

namespace A114212.P1553816208407359926
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072406 (Nat.xor 1 (n + 1))

end

end A114212.P1553816208407359926

namespace A114212

/-- `A072406(xor(1, n+1))` -/
def P1553816208407359926.Spec : Prop :=
  ∀ n, P1553816208407359926.a n = A114212 n

end A114212

/-!
# A114213: A generalized Pascal triangle modulo 2.

The programs for A114213, the canonical program `A114213.P17984217405565445789` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114213 has offset 0).

The definition of A114213 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9940 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114213.P14074761163698769474

`(T(n-1,k-1)+(col(n)+1)*T(n-1,k+1))%2` with `a(0)=1, a(1)=1`
-/

namespace A114213.P14074761163698769474
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triUpRight a n) % 2

end

end A114213.P14074761163698769474

namespace A114213

/-- `(T(n-1,k-1)+(col(n)+1)*T(n-1,k+1))%2` -/
def P14074761163698769474.Spec : Prop :=
  ∀ n, (P14074761163698769474.a n : ℤ) = A114213 n

end A114213

/-! ## A114213.P1680360960834280140

`and(1, T(n-1,k-1)+(col(n)+1)*T(n-1,k+1))` with `a(0)=1, a(1)=1`
-/

namespace A114213.P1680360960834280140
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.land 1 (SequenceMachineLib.triUpLeft a n + (SequenceMachineLib.triCol n + 1) * SequenceMachineLib.triUpRight a n)

end

end A114213.P1680360960834280140

namespace A114213

/-- `and(1, T(n-1,k-1)+(col(n)+1)*T(n-1,k+1))` -/
def P1680360960834280140.Spec : Prop :=
  ∀ n, (P1680360960834280140.a n : ℤ) = A114213 n

end A114213

/-! ## A114213.P7667113244331163645

`(T(n-1,k-1)+(1+(-1)^col(n))/2*T(n-2,k))%2` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A114213.P7667113244331163645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Int.tmod (SequenceMachineLib.roundAway (((SequenceMachineLib.triUpLeft a n : ℤ) : ℚ) + (1 + (-1) ^ SequenceMachineLib.triCol n : ℚ) / 2 * ((SequenceMachineLib.triUp2 a n : ℤ) : ℚ))) 2

end

end A114213.P7667113244331163645

namespace A114213

/-- `(T(n-1,k-1)+(1+(-1)^col(n))/2*T(n-2,k))%2` -/
def P7667113244331163645.Spec : Prop :=
  ∀ n, P7667113244331163645.a n = A114213 n

end A114213

/-! ## A114213.P9941658057977088245

`A047996(n)%2`
-/

namespace A114213.P9941658057977088245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A047996 n) 2

end

end A114213.P9941658057977088245

namespace A114213

/-- `A047996(n)%2` -/
def P9941658057977088245.Spec : Prop :=
  ∀ n, P9941658057977088245.a n = A114213 n

end A114213

/-! ## A114213.P1056140636408473269

`A119326(n)%2`
-/

namespace A114213.P1056140636408473269
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119326 n) 2

end

end A114213.P1056140636408473269

namespace A114213

/-- `A119326(n)%2` -/
def P1056140636408473269.Spec : Prop :=
  ∀ n, P1056140636408473269.a n = A114213 n

end A114213

/-! ## A114213.P3882215359579578641

`A119963(n)%2`
-/

namespace A114213.P3882215359579578641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A119963 n) 2

end

end A114213.P3882215359579578641

namespace A114213

/-- `A119963(n)%2` -/
def P3882215359579578641.Spec : Prop :=
  ∀ n, P3882215359579578641.a n = A114213 n

end A114213

/-! ## A114213.P8268431341646010076

`A157169(n)%2`
-/

namespace A114213.P8268431341646010076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157169 n) 2

end

end A114213.P8268431341646010076

namespace A114213

/-- `A157169(n)%2` -/
def P8268431341646010076.Spec : Prop :=
  ∀ n, P8268431341646010076.a n = A114213 n

end A114213

/-! ## A114213.P5629116685615393562

`A157171(n)%2`
-/

namespace A114213.P5629116685615393562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157171 n) 2

end

end A114213.P5629116685615393562

namespace A114213

/-- `A157171(n)%2` -/
def P5629116685615393562.Spec : Prop :=
  ∀ n, P5629116685615393562.a n = A114213 n

end A114213

/-! ## A114213.P1415220921478336646

`A097806(A286099(n))`
-/

namespace A114213.P1415220921478336646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097806 (A286099 n).toNat

end

end A114213.P1415220921478336646

namespace A114213

/-- `A097806(A286099(n))` -/
def P1415220921478336646.Spec : Prop :=
  ∀ n, P1415220921478336646.a n = A114213 n

end A114213

/-! ## A114213.P17984217405565445789

`and(row(n)-col(n), col(n))!%2`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114213

/-- `and(row(n)-col(n), col(n))!%2` -/
def P17984217405565445789.Spec : Prop :=
  ∀ n, (P17984217405565445789.a n : ℤ) = A114213 n

theorem P17984217405565445789.correct : P17984217405565445789.Spec := by
  intro n
  simp only [A114213]

end A114213

/-! ## A114213.P7790656668522601355

`A106468(A286109(n))`
-/

namespace A114213.P7790656668522601355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106468 (A286109 n).toNat

end

end A114213.P7790656668522601355

namespace A114213

/-- `A106468(A286109(n))` -/
def P7790656668522601355.Spec : Prop :=
  ∀ n, P7790656668522601355.a n = A114213 n

end A114213

/-! ## A114213.P15139898524716663288

`A103450(n)%2`
-/

namespace A114213.P15139898524716663288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A103450 n) 2

end

end A114213.P15139898524716663288

namespace A114213

/-- `A103450(n)%2` -/
def P15139898524716663288.Spec : Prop :=
  ∀ n, P15139898524716663288.a n = A114213 n

end A114213

/-! ## A114213.P8477393543598880201

`A157152(n)%2`
-/

namespace A114213.P8477393543598880201
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157152 n) 2

end

end A114213.P8477393543598880201

namespace A114213

/-- `A157152(n)%2` -/
def P8477393543598880201.Spec : Prop :=
  ∀ n, P8477393543598880201.a n = A114213 n

end A114213

/-! ## A114213.P6047970831204436409

`A141691(n)%2`
-/

namespace A114213.P6047970831204436409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A141691 n) 2

end

end A114213.P6047970831204436409

namespace A114213

/-- `A141691(n)%2` -/
def P6047970831204436409.Spec : Prop :=
  ∀ n, P6047970831204436409.a n = A114213 n

end A114213

/-! ## A114213.P15919255702335282527

`A157147(n)%2`
-/

namespace A114213.P15919255702335282527
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157147 n) 2

end

end A114213.P15919255702335282527

namespace A114213

/-- `A157147(n)%2` -/
def P15919255702335282527.Spec : Prop :=
  ∀ n, P15919255702335282527.a n = A114213 n

end A114213

/-! ## A114213.P7162398548181447127

`A168517(n)%2`
-/

namespace A114213.P7162398548181447127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A168517 n) 2

end

end A114213.P7162398548181447127

namespace A114213

/-- `A168517(n)%2` -/
def P7162398548181447127.Spec : Prop :=
  ∀ n, P7162398548181447127.a n = A114213 n

end A114213

/-! ## A114213.P13021699562789628010

`A157154(n)%2`
-/

namespace A114213.P13021699562789628010
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157154 n) 2

end

end A114213.P13021699562789628010

namespace A114213

/-- `A157154(n)%2` -/
def P13021699562789628010.Spec : Prop :=
  ∀ n, P13021699562789628010.a n = A114213 n

end A114213

/-! ## A114213.P16427488163021901850

`A157149(n)%2`
-/

namespace A114213.P16427488163021901850
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157149 n) 2

end

end A114213.P16427488163021901850

namespace A114213

/-- `A157149(n)%2` -/
def P16427488163021901850.Spec : Prop :=
  ∀ n, P16427488163021901850.a n = A114213 n

end A114213

/-! ## A114213.P13087236619412105316

`A157156(n)%2`
-/

namespace A114213.P13087236619412105316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157156 n) 2

end

end A114213.P13087236619412105316

namespace A114213

/-- `A157156(n)%2` -/
def P13087236619412105316.Spec : Prop :=
  ∀ n, P13087236619412105316.a n = A114213 n

end A114213

/-! ## A114213.P736711973123526877

`A157151(n)%2`
-/

namespace A114213.P736711973123526877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A157151 n) 2

end

end A114213.P736711973123526877

namespace A114213

/-- `A157151(n)%2` -/
def P736711973123526877.Spec : Prop :=
  ∀ n, P736711973123526877.a n = A114213 n

end A114213

/-!
# A114214: Diagonal sums of number triangle A114213.

The programs for A114214, the canonical program `A114214.P11537761350900255498` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114214 has offset 0).

The definition of A114214 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114214.P11537761350900255498

`A002487(or(1, n))`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A114214

/-- `A002487(or(1, n))` -/
def P11537761350900255498.Spec : Prop :=
  ∀ n, P11537761350900255498.a n = A114214 n

theorem P11537761350900255498.correct : P11537761350900255498.Spec := by
  intro n
  simp only [A114214]

end A114214

/-! ## A114214.P12346971140736799165

`A057432(or(1, n))`
-/

namespace A114214.P12346971140736799165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057432 (Nat.lor 1 n)

end

end A114214.P12346971140736799165

namespace A114214

/-- `A057432(or(1, n))` -/
def P12346971140736799165.Spec : Prop :=
  ∀ n, P12346971140736799165.a n = A114214 n

end A114214

/-! ## A114214.P11786355061325173650

`A287896(or(1, n))`
-/

namespace A114214.P11786355061325173650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287896 (Nat.lor 1 n)

end

end A114214.P11786355061325173650

namespace A114214

/-- `A287896(or(1, n))` -/
def P11786355061325173650.Spec : Prop :=
  ∀ n, P11786355061325173650.a n = A114214 n

end A114214

/-! ## A114214.P12648423101539825917

`A127971(and(n, -2))`
-/

namespace A114214.P12648423101539825917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127971 (Int.land (n : ℤ) (-2)).toNat

end

end A114214.P12648423101539825917

namespace A114214

/-- `A127971(and(n, -2))` -/
def P12648423101539825917.Spec : Prop :=
  ∀ n, P12648423101539825917.a n = A114214 n

end A114214

/-! ## A114214.P7259023664989805114

`A007306(∑[char[2*n]])`
-/

namespace A114214.P7259023664989805114
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A114214.P7259023664989805114

namespace A114214

/-- `A007306(∑[char[2*n]])` -/
def P7259023664989805114.Spec : Prop :=
  ∀ n, P7259023664989805114.a n = A114214 n

end A114214

/-! ## A114214.P13717601092833207229

`max(A002487(n), A002487(n+1))`
-/

namespace A114214.P13717601092833207229
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A002487 n) (A002487 (n + 1))

end

end A114214.P13717601092833207229

namespace A114214

/-- `max(A002487(n), A002487(n+1))` -/
def P13717601092833207229.Spec : Prop :=
  ∀ n, P13717601092833207229.a n = A114214 n

end A114214

/-! ## A114214.P2296316287841793228

`A007306(n+1)-A295515(n+1)`
-/

namespace A114214.P2296316287841793228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007306 (n + 1) - A295515 (n + 1)

end

end A114214.P2296316287841793228

namespace A114214

/-- `A007306(n+1)-A295515(n+1)` -/
def P2296316287841793228.Spec : Prop :=
  ∀ n, P2296316287841793228.a n = A114214 n

end A114214

/-! ## A114214.P5334958948167696351

`xor(A283987(n+1), A295515(n+1))`
-/

namespace A114214.P5334958948167696351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A283987 (n + 1)) (A295515 (n + 1))

end

end A114214.P5334958948167696351

namespace A114214

/-- `xor(A283987(n+1), A295515(n+1))` -/
def P5334958948167696351.Spec : Prop :=
  ∀ n, P5334958948167696351.a n = A114214 n

end A114214

/-! ## A114214.P15122496803229806706

`A002487(n+1)+A002487(n)-A295515(n+1)`
-/

namespace A114214.P15122496803229806706
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (n + 1) + A002487 n - A295515 (n + 1)

end

end A114214.P15122496803229806706

namespace A114214

/-- `A002487(n+1)+A002487(n)-A295515(n+1)` -/
def P15122496803229806706.Spec : Prop :=
  ∀ n, P15122496803229806706.a n = A114214 n

end A114214

/-! ## A114214.P14321190962464934546

`A317840(2*or(1, n))`
-/

namespace A114214.P14321190962464934546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317840 (2 * Nat.lor 1 n)

end

end A114214.P14321190962464934546

namespace A114214

/-- `A317840(2*or(1, n))` -/
def P14321190962464934546.Spec : Prop :=
  ∀ n, P14321190962464934546.a n = A114214 n

end A114214

/-! ## A114214.P17617850644068505994

`A283976(2*or(1, n))`
-/

namespace A114214.P17617850644068505994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283976 (2 * Nat.lor 1 n)

end

end A114214.P17617850644068505994

namespace A114214

/-- `A283976(2*or(1, n))` -/
def P17617850644068505994.Spec : Prop :=
  ∀ n, P17617850644068505994.a n = A114214 n

end A114214

/-! ## A114214.P2001544069999676128

`A283977(2*or(1, n))`
-/

namespace A114214.P2001544069999676128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283977 (2 * Nat.lor 1 n)

end

end A114214.P2001544069999676128

namespace A114214

/-- `A283977(2*or(1, n))` -/
def P2001544069999676128.Spec : Prop :=
  ∀ n, P2001544069999676128.a n = A114214 n

end A114214

/-! ## A114214.P2907179347900004482

`A295515(2*or(1, n))`
-/

namespace A114214.P2907179347900004482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A295515 (2 * Nat.lor 1 n)

end

end A114214.P2907179347900004482

namespace A114214

/-- `A295515(2*or(1, n))` -/
def P2907179347900004482.Spec : Prop :=
  ∀ n, P2907179347900004482.a n = A114214 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P2907179347900004482.correct : P2907179347900004482.Spec := by
  sequence_tactic Tactics.window7_closers_references [A114214] [A114214.P2907179347900004482.a, A114214.P11537761350900255498.a] [A002487, A002487.P14011177000981426228.a, A295515, A295515.P11785583445350184235.a]

end A114214

/-! ## A114214.P12137595431522162739

`A288002(or(3, 2*n))`
-/

namespace A114214.P12137595431522162739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288002 (Nat.lor 3 (2 * n))

end

end A114214.P12137595431522162739

namespace A114214

/-- `A288002(or(3, 2*n))` -/
def P12137595431522162739.Spec : Prop :=
  ∀ n, P12137595431522162739.a n = A114214 n

end A114214

/-! ## A114214.P12269788299303495632

`A283104(A168277(n+1))`
-/

namespace A114214.P12269788299303495632
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283104 (A168277 (n + 1)).toNat

end

end A114214.P12269788299303495632

namespace A114214

/-- `A283104(A168277(n+1))` -/
def P12269788299303495632.Spec : Prop :=
  ∀ n, P12269788299303495632.a n = A114214 n

end A114214

/-! ## A114214.P1575347911567483606

`A002487(2*n+1)-A295515(n+1)`
-/

namespace A114214.P1575347911567483606
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002487 (2 * n + 1) - A295515 (n + 1)

end

end A114214.P1575347911567483606

namespace A114214

/-- `A002487(2*n+1)-A295515(n+1)` -/
def P1575347911567483606.Spec : Prop :=
  ∀ n, P1575347911567483606.a n = A114214 n

end A114214

/-! ## A114214.P2455694399431965057

`A057432(2*n+1)-A295515(n+1)`
-/

namespace A114214.P2455694399431965057
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057432 (2 * n + 1) - A295515 (n + 1)

end

end A114214.P2455694399431965057

namespace A114214

/-- `A057432(2*n+1)-A295515(n+1)` -/
def P2455694399431965057.Spec : Prop :=
  ∀ n, P2455694399431965057.a n = A114214 n

end A114214

/-! ## A114214.P4717665006096474629

`max(A295515(2*n+1), A295515(2*(n+1)))`
-/

namespace A114214.P4717665006096474629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  max (A295515 (2 * n + 1)) (A295515 (2 * (n + 1)))

end

end A114214.P4717665006096474629

namespace A114214

/-- `max(A295515(2*n+1), A295515(2*(n+1)))` -/
def P4717665006096474629.Spec : Prop :=
  ∀ n, P4717665006096474629.a n = A114214 n

end A114214

/-! ## A114214.P4870414379397719206

`A288003(A047473(n+1))`
-/

namespace A114214.P4870414379397719206
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288003 (A047473 (n + 1)).toNat

end

end A114214.P4870414379397719206

namespace A114214

/-- `A288003(A047473(n+1))` -/
def P4870414379397719206.Spec : Prop :=
  ∀ n, P4870414379397719206.a n = A114214 n

end A114214

/-! ## A114214.P7832094837537373877

`A309014(A042948(n+1))`
-/

namespace A114214.P7832094837537373877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309014 (A042948 (n + 1)).toNat

end

end A114214.P7832094837537373877

namespace A114214

/-- `A309014(A042948(n+1))` -/
def P7832094837537373877.Spec : Prop :=
  ∀ n, P7832094837537373877.a n = A114214 n

end A114214

/-!
# A114215: Number of derangements of [n] avoiding the patterns 123, 132 and 213.

The programs for A114215, the canonical program `A114215.P17295480692272141026` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114215 has offset 1).

The definition of A114215 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114215.P15769499275265543199

`ogf((x+2x^2+2x^3-x^5)/(1-2x^2-2x^4+x^6))`
-/

namespace A114215.P15769499275265543199
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 2, 2, 0, -1] [1, 0, -2, 0, -2, 0, 1] n

end

end A114215.P15769499275265543199

namespace A114215

/-- `ogf((x+2x^2+2x^3-x^5)/(1-2x^2-2x^4+x^6))` -/
def P15769499275265543199.Spec : Prop :=
  ∀ n, P15769499275265543199.a n = A114215 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P15769499275265543199.correct : P15769499275265543199.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114215, Nat.add_sub_cancel, A114215.P15769499275265543199.a, A114215.P17295480692272141026.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A114215

/-! ## A114215.P17295480692272141026

`2*a(n-2)+2*a(n-4)-a(n-6)` with `a(0)=0, a(1)=1, a(2)=2, a(3)=4, a(4)=4, a(5)=9`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114215

/-- `2*a(n-2)+2*a(n-4)-a(n-6)` -/
def P17295480692272141026.Spec : Prop :=
  ∀ n, P17295480692272141026.a n = A114215 (n + 1)

theorem P17295480692272141026.correct : P17295480692272141026.Spec := by
  intro n
  simp only [A114215, Nat.add_sub_cancel]

end A114215

/-! ## A114215.P8261417784389823788

`gcd(2, n)*A074677(xor(1, n+1))`
-/

namespace A114215.P8261417784389823788
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n : ℤ) * A074677 (Nat.xor 1 (n + 1))

end

end A114215.P8261417784389823788

namespace A114215

/-- `gcd(2, n)*A074677(xor(1, n+1))` -/
def P8261417784389823788.Spec : Prop :=
  ∀ n, P8261417784389823788.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P16997172552278129375

`A094966(n)+A103609(n)²`
-/

namespace A114215.P16997172552278129375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094966 n + A103609 n ^ 2

end

end A114215.P16997172552278129375

namespace A114215

/-- `A094966(n)+A103609(n)²` -/
def P16997172552278129375.Spec : Prop :=
  ∀ n, P16997172552278129375.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P17959942194319558281

`A000045(or(1, n+1))-A380696(n)`
-/

namespace A114215.P17959942194319558281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (Nat.lor 1 (n + 1)) - A380696 n

end

end A114215.P17959942194319558281

namespace A114215

/-- `A000045(or(1, n+1))-A380696(n)` -/
def P17959942194319558281.Spec : Prop :=
  ∀ n, P17959942194319558281.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P9882296965987959817

`A000045(n+1)+Δ[Δ[A103609(n+1)]²]`
-/

namespace A114215.P9882296965987959817
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 1) + (f1 (n + 1) - f1 n)

end

end A114215.P9882296965987959817

namespace A114215

/-- `A000045(n+1)+Δ[Δ[A103609(n+1)]²]` -/
def P9882296965987959817.Spec : Prop :=
  ∀ n, P9882296965987959817.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P5875833170832990176

`A000045(n+2)-A000045(floor(n/2)+1)²`
-/

namespace A114215.P5875833170832990176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (n + 2) - A000045 (⌊(n : ℚ) / 2⌋ + 1).toNat ^ 2

end

end A114215.P5875833170832990176

namespace A114215

/-- `A000045(n+2)-A000045(floor(n/2)+1)²` -/
def P5875833170832990176.Spec : Prop :=
  ∀ n, P5875833170832990176.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P5103245991955902000

`A103609(A163980(n+1))+A103609(n)²`
-/

namespace A114215.P5103245991955902000
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (A163980 (n + 1)).toNat + A103609 n ^ 2

end

end A114215.P5103245991955902000

namespace A114215

/-- `A103609(A163980(n+1))+A103609(n)²` -/
def P5103245991955902000.Spec : Prop :=
  ∀ n, P5103245991955902000.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P2676528559157885799

`Δ[A000071(n+2)+Δ[A103609(n+1)]²]`
-/

namespace A114215.P2676528559157885799
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103609 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000071 (n + 2) + (f2 (n + 1) - f2 n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114215.P2676528559157885799

namespace A114215

/-- `Δ[A000071(n+2)+Δ[A103609(n+1)]²]` -/
def P2676528559157885799.Spec : Prop :=
  ∀ n, P2676528559157885799.a n = A114215 (n + 1)

end A114215

/-! ## A114215.P8064890273621672612

`record[A104763(n+1)]-A104763(A165157(n+3))²`
-/

namespace A114215.P8064890273621672612
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104763 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - A104763 (A165157 (n + 3)).toNat ^ 2

end

end A114215.P8064890273621672612

namespace A114215

/-- `record[A104763(n+1)]-A104763(A165157(n+3))²` -/
def P8064890273621672612.Spec : Prop :=
  ∀ n, P8064890273621672612.a n = A114215 (n + 1)

end A114215

/-!
# A114216: a(0)=0; thereafter a(n) = largest odd divisor of a(n-1) + prime(n).

The programs for A114216, the canonical program `A114216.P3646878605850882704` is in `Seq.B001.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114216 has offset 0).

The definition of A114216 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 5167 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114216.P3646878605850882704

`A000265(A000040(n)+a(n-1))` with `a(0)=0`

The canonical program, it is in `Seq.B001.C005`.
-/

namespace A114216

/-- `A000265(A000040(n)+a(n-1))` -/
def P3646878605850882704.Spec : Prop :=
  ∀ n, P3646878605850882704.a n = A114216 n

theorem P3646878605850882704.correct : P3646878605850882704.Spec := by
  intro n
  simp only [A114216]

end A114216

/-! ## A114216.P14107687916609832565

`A171435(a(n-1)+sqrt(A280076(n+1)))` with `a(0)=0`
-/

namespace A114216.P14107687916609832565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A171435 (SequenceMachineLib.roundAway ((a (n - 1) : ℝ) + Real.sqrt (A280076 (n + 1) : ℝ))).toNat

end

end A114216.P14107687916609832565

namespace A114216

/-- `A171435(a(n-1)+sqrt(A280076(n+1)))` -/
def P14107687916609832565.Spec : Prop :=
  ∀ n, P14107687916609832565.a n = A114216 n

end A114216

/-! ## A114216.P10868134166230487199

`A028234(eq[1, A032742(n+1)]+a(n-1)+1)` with `a(0)=0`
-/

namespace A114216.P10868134166230487199
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.rec [0] fun n a =>
  A028234 ((SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) + a (n - 1) + 1).toNat

end

end A114216.P10868134166230487199

namespace A114216

/-- `A028234(eq[1, A032742(n+1)]+a(n-1)+1)` -/
def P10868134166230487199.Spec : Prop :=
  ∀ n, P10868134166230487199.a n = A114216 n

end A114216

/-!
# A114218: Values of k when A114216(n)=1.

The programs for A114218, there is no canonical definition to state claims against.
-/

/-! ## A114218.P17659377549113528764

`A336391(A296231(n)+n)+n`
-/

namespace A114218.P17659377549113528764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336391 (A296231 n + (n : ℤ)).toNat + (n : ℤ)

end

end A114218.P17659377549113528764

/-! ## A114218.P11446863413366343888

`∑[and(A009005(n+1), A323092(n))]`
-/

namespace A114218.P11446863413366343888
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A009005 (n + 1)) (A323092 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114218.P11446863413366343888

/-! ## A114218.P1775280035706973627

`∑[and(A138167(n+1), A323092(n))]`
-/

namespace A114218.P1775280035706973627
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A138167 (n + 1)) (A323092 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114218.P1775280035706973627

/-! ## A114218.P5998542177653254724

`∑[and(A138167(n+1), A364345(n))]`
-/

namespace A114218.P5998542177653254724
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A138167 (n + 1)) (A364345 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114218.P5998542177653254724

/-! ## A114218.P13205570241724235308

`A299432(n)+∑[∑[A222290(n+1)]]`
-/

namespace A114218.P13205570241724235308
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222290 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299432 n + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114218.P13205570241724235308

/-!
# A114219: Number triangle T(n,k) = (k-(k-1)*0^(n-k))*[k<=n].

The programs for A114219, the canonical program `A114219.P16477603646240172316` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114219 has offset 0).

The definition of A114219 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114219.anchor (n : ℕ) : (A114219 n : ℚ) = (SequenceMachineLib.triCol n : ℚ) - ((SequenceMachineLib.triCol n : ℤ) - 1 : ℚ) * (0 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ)` in `Proof.A114.A114219`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114219.P16477603646240172316

`col(n)-(col(n)-1)*0^(row(n)-col(n))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114219

/-- `col(n)-(col(n)-1)*0^(row(n)-col(n))` -/
def P16477603646240172316.Spec : Prop :=
  ∀ n, P16477603646240172316.a n = (A114219 n : ℚ)

end A114219

/-! ## A114219.P1465720222173537098

`gcd(Δ[row(n)], col(n))`
-/

namespace A114219.P1465720222173537098
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) (SequenceMachineLib.triCol n : ℤ)

end

end A114219.P1465720222173537098

namespace A114219

/-- `gcd(Δ[row(n)], col(n))` -/
def P1465720222173537098.Spec : Prop :=
  ∀ n, (P1465720222173537098.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P4304822267224891352

`abs(1-col(1+n))`
-/

namespace A114219.P4304822267224891352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (SequenceMachineLib.triCol (1 + n) : ℤ)|

end

end A114219.P4304822267224891352

namespace A114219

/-- `abs(1-col(1+n))` -/
def P4304822267224891352.Spec : Prop :=
  ∀ n, P4304822267224891352.a n = A114219 n

end A114219

/-! ## A114219.P4781520205018782518

`T(n-1,k-1)+gcd(T(n-1,k), T(n-2,k-1))` with `a(0)=1, a(1)=0`
-/

namespace A114219.P4781520205018782518
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.triUpLeft a n + Nat.gcd (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUp2Left a n)

end

end A114219.P4781520205018782518

namespace A114219

/-- `T(n-1,k-1)+gcd(T(n-1,k), T(n-2,k-1))` -/
def P4781520205018782518.Spec : Prop :=
  ∀ n, (P4781520205018782518.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P14376186937498714170

`abs(Δ[-∑[col(n)]]+1)`
-/

namespace A114219.P14376186937498714170
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n + 1|

end

end A114219.P14376186937498714170

namespace A114219

/-- `abs(Δ[-∑[col(n)]]+1)` -/
def P14376186937498714170.Spec : Prop :=
  ∀ n, P14376186937498714170.a n = A114219 n

end A114219

/-! ## A114219.P9319198185204489160

`abs(Δ[-∑[1-col(n)]])`
-/

namespace A114219.P9319198185204489160
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.triCol n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A114219.P9319198185204489160

namespace A114219

/-- `abs(Δ[-∑[1-col(n)]])` -/
def P9319198185204489160.Spec : Prop :=
  ∀ n, P9319198185204489160.a n = A114219 n

end A114219

/-! ## A114219.P14599391124661417944

`col(n)^(1-Δ[row(n)])`
-/

namespace A114219.P14599391124661417944
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℚ) ^ (1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ)

end

end A114219.P14599391124661417944

namespace A114219

/-- `col(n)^(1-Δ[row(n)])` -/
def P14599391124661417944.Spec : Prop :=
  ∀ n, P14599391124661417944.a n = (A114219 n : ℚ)

end A114219

/-! ## A114219.P6102111248330910267

`col(n)^(1-C(col(n), row(n)))`
-/

namespace A114219.P6102111248330910267
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℚ) ^ (1 - (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ) : ℤ)

end

end A114219.P6102111248330910267

namespace A114219

/-- `col(n)^(1-C(col(n), row(n)))` -/
def P6102111248330910267.Spec : Prop :=
  ∀ n, P6102111248330910267.a n = (A114219 n : ℚ)

end A114219

/-! ## A114219.P3149246035504015215

`C(col(n), 1-C(col(n), row(n)))`
-/

namespace A114219.P3149246035504015215
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) (1 - (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n) : ℤ)).toNat

end

end A114219.P3149246035504015215

namespace A114219

/-- `C(col(n), 1-C(col(n), row(n)))` -/
def P3149246035504015215.Spec : Prop :=
  ∀ n, (P3149246035504015215.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P8713824625112401626

`col(n)^(row(n)-fp[fp[col(n)]])`
-/

namespace A114219.P8713824625112401626
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f2 j) 0

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.nth (fun j => n < f1 j) 0 : ℤ) : ℤ)

end

end A114219.P8713824625112401626

namespace A114219

/-- `col(n)^(row(n)-fp[fp[col(n)]])` -/
def P8713824625112401626.Spec : Prop :=
  ∀ n, P8713824625112401626.a n = (A114219 n : ℚ)

end A114219

/-! ## A114219.P10687228922135201141

`col(n)+(1-T(n-1,k))*(T(n-2,k-1)-T(n,k-1))` with `a(0)=1`
-/

namespace A114219.P10687228922135201141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) + (1 - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triLeft a n)

end

end A114219.P10687228922135201141

namespace A114219

/-- `col(n)+(1-T(n-1,k))*(T(n-2,k-1)-T(n,k-1))` -/
def P10687228922135201141.Spec : Prop :=
  ∀ n, P10687228922135201141.a n = A114219 n

end A114219

/-! ## A114219.P5974887273874329746

`col(n)-(1-T(n-1,k))*(T(n,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A114219.P5974887273874329746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) - (1 - SequenceMachineLib.triUp a n) * (SequenceMachineLib.triLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A114219.P5974887273874329746

namespace A114219

/-- `col(n)-(1-T(n-1,k))*(T(n,k-1)-T(n-2,k-1))` -/
def P5974887273874329746.Spec : Prop :=
  ∀ n, P5974887273874329746.a n = A114219 n

end A114219

/-! ## A114219.P3259249710631223712

`col(n)+(1-T(n-2,k-1))*(T(n-2,k-1)-T(n,k-1))` with `a(0)=1`
-/

namespace A114219.P3259249710631223712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) + (1 - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triUp2Left a n - SequenceMachineLib.triLeft a n)

end

end A114219.P3259249710631223712

namespace A114219

/-- `col(n)+(1-T(n-2,k-1))*(T(n-2,k-1)-T(n,k-1))` -/
def P3259249710631223712.Spec : Prop :=
  ∀ n, P3259249710631223712.a n = A114219 n

end A114219

/-! ## A114219.P16354604382482728205

`col(n)-(1-T(n-2,k-1))*(T(n,k-1)-T(n-2,k-1))` with `a(0)=1`
-/

namespace A114219.P16354604382482728205
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triCol n : ℤ) - (1 - SequenceMachineLib.triUp2Left a n) * (SequenceMachineLib.triLeft a n - SequenceMachineLib.triUp2Left a n)

end

end A114219.P16354604382482728205

namespace A114219

/-- `col(n)-(1-T(n-2,k-1))*(T(n,k-1)-T(n-2,k-1))` -/
def P16354604382482728205.Spec : Prop :=
  ∀ n, P16354604382482728205.a n = A114219 n

end A114219

/-! ## A114219.P11049215199093662044

`C(col(n), col(n)^C(col(n), row(n)))`
-/

namespace A114219.P11049215199093662044
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triCol n ^ Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n))

end

end A114219.P11049215199093662044

namespace A114219

/-- `C(col(n), col(n)^C(col(n), row(n)))` -/
def P11049215199093662044.Spec : Prop :=
  ∀ n, (P11049215199093662044.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P14276279687299482895

`C(col(n), C(col(n), C(col(n), row(n))))`
-/

namespace A114219.P14276279687299482895
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.triCol n) (Nat.choose (SequenceMachineLib.triCol n) (Nat.choose (SequenceMachineLib.triCol n) (SequenceMachineLib.triRow n)))

end

end A114219.P14276279687299482895

namespace A114219

/-- `C(col(n), C(col(n), C(col(n), row(n))))` -/
def P14276279687299482895.Spec : Prop :=
  ∀ n, (P14276279687299482895.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P14964364984367717472

`T(n-1,k-1)+T(n-1,k)-T(col(n), T(n-1,k)-1)` with `a(0)=1`
-/

namespace A114219.P14964364984367717472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n + SequenceMachineLib.triUp a n - SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) (SequenceMachineLib.triUp a n - 1)

end

end A114219.P14964364984367717472

namespace A114219

/-- `T(n-1,k-1)+T(n-1,k)-T(col(n), T(n-1,k)-1)` -/
def P14964364984367717472.Spec : Prop :=
  ∀ n, P14964364984367717472.a n = A114219 n

end A114219

/-! ## A114219.P17937530586048003064

`T(T(n-1,k)*T(col(n), T(n-1,k)), 1)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A114219.P17937530586048003064
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n * SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) : ℤ) 1 + SequenceMachineLib.triUpLeft a n

end

end A114219.P17937530586048003064

namespace A114219

/-- `T(T(n-1,k)*T(col(n), T(n-1,k)), 1)+T(n-1,k-1)` -/
def P17937530586048003064.Spec : Prop :=
  ∀ n, (P17937530586048003064.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P6044556852788941289

`T(T(col(n), T(n-1,k))+T(n-1,k-1), T(n-1,k))+T(n-1,k-1)` with `a(0)=1`
-/

namespace A114219.P6044556852788941289
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n : ℤ) ((SequenceMachineLib.triUp a n : ℕ) : ℤ) + SequenceMachineLib.triUpLeft a n

end

end A114219.P6044556852788941289

namespace A114219

/-- `T(T(col(n), T(n-1,k))+T(n-1,k-1), T(n-1,k))+T(n-1,k-1)` -/
def P6044556852788941289.Spec : Prop :=
  ∀ n, (P6044556852788941289.a n : ℤ) = A114219 n

end A114219

/-! ## A114219.P7820724185309670786

`abs(C(round(sqrt(2*(n+2))), 2)-n)`
-/

namespace A114219.P7820724185309670786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 2) : ℝ))).toNat 2 : ℤ) - (n : ℤ)|

end

end A114219.P7820724185309670786

namespace A114219

/-- `abs(C(round(sqrt(2*(n+2))), 2)-n)` -/
def P7820724185309670786.Spec : Prop :=
  ∀ n, P7820724185309670786.a n = A114219 n

end A114219

/-!
# A114220: a(n) = Sum_{k=0..floor(n/2)} (k - (k-1)*0^(n-2*k)).

The programs for A114220, the canonical program `A114220.P6090057398799714214` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114220 has offset 0).

The definition of A114220 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114220.P17198785369376722372

`ogf((1-x-x^2+2x^3)/(1-x-2x^2+2x^3+x^4-x^5))`
-/

namespace A114220.P17198785369376722372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -1, 2] [1, -1, -2, 2, 1, -1] n

end

end A114220.P17198785369376722372

namespace A114220

/-- `ogf((1-x-x^2+2x^3)/(1-x-2x^2+2x^3+x^4-x^5))` -/
def P17198785369376722372.Spec : Prop :=
  ∀ n, P17198785369376722372.a n = A114220 n

/-- Found by the tactic `generating_function`. -/
theorem P17198785369376722372.correct : P17198785369376722372.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114220, Nat.add_sub_cancel, A114220.P17198785369376722372.a, A114220.P6090057398799714214.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A114220

/-! ## A114220.P12403791798031276520

`(2*n²-2*n+7+(9-2*n)*(-1)^n)/16`
-/

namespace A114220.P12403791798031276520
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 2 : ℤ) - (2 * n : ℤ) + 7 + (9 - (2 * n : ℤ)) * (-1) ^ n : ℚ) / 16

end

end A114220.P12403791798031276520

namespace A114220

/-- `(2*n²-2*n+7+(9-2*n)*(-1)^n)/16` -/
def P12403791798031276520.Spec : Prop :=
  ∀ n, P12403791798031276520.a n = (A114220 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P12403791798031276520.correct : P12403791798031276520.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [A114220, Nat.add_sub_cancel, A114220.P12403791798031276520.a, A114220.P6090057398799714214.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 5 =>
      have h1 := ih (m + 4) (by omega)
      have h2 := ih (m + 3) (by omega)
      have h3 := ih (m + 2) (by omega)
      have h4 := ih (m + 1) (by omega)
      have h5 := ih m (by omega)
      simp only [A114220, Nat.add_sub_cancel, A114220.P12403791798031276520.a, A114220.P6090057398799714214.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 h5 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega, show m + 4 < m + 5 by omega, show m + 3 < m + 5 by omega, show m + 2 < m + 5 by omega, show m + 1 < m + 5 by omega, show m < m + 5 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 h5 ⊢
      rw [← h1, ← h2, ← h3, ← h4, ← h5]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A114220

/-! ## A114220.P6090057398799714214

`a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` with `a(0)=1, a(1)=0, a(2)=1, a(3)=1, a(4)=2`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114220

/-- `a(n-1)+2*a(n-2)-2*a(n-3)-a(n-4)+a(n-5)` -/
def P6090057398799714214.Spec : Prop :=
  ∀ n, P6090057398799714214.a n = A114220 n

theorem P6090057398799714214.correct : P6090057398799714214.Spec := by
  intro n
  simp only [A114220]

end A114220

/-! ## A114220.P6683044716357393100

`∑{#}[floor(n/2), #-(#-1)*0^(n-2*#)]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A114220.P6683044716357393100
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, ((k : ℚ) - ((k : ℤ) - 1 : ℚ) * (0 : ℚ) ^ ((n : ℤ) - (2 * k : ℤ) : ℤ))

end

end A114220.P6683044716357393100

namespace A114220

/-- `∑{#}[floor(n/2), #-(#-1)*0^(n-2*#)]` -/
def P6683044716357393100.Spec : Prop :=
  ∀ n, P6683044716357393100.a n = (A114220 n : ℚ)

end A114220

/-! ## A114220.P7881300464571392517

`∑[((n-3)/2)^(n%2)]`
-/

namespace A114220.P7881300464571392517
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 3 : ℚ) / 2) ^ (n % 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114220.P7881300464571392517

namespace A114220

/-- `∑[((n-3)/2)^(n%2)]` -/
def P7881300464571392517.Spec : Prop :=
  ∀ n, P7881300464571392517.a n = (A114220 n : ℚ)

end A114220

/-! ## A114220.P5956893088831795602

`∑[((n-3)/2)^and(1, n)]`
-/

namespace A114220.P5956893088831795602
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 3 : ℚ) / 2) ^ Nat.land 1 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114220.P5956893088831795602

namespace A114220

/-- `∑[((n-3)/2)^and(1, n)]` -/
def P5956893088831795602.Spec : Prop :=
  ∀ n, P5956893088831795602.a n = (A114220 n : ℚ)

end A114220

/-! ## A114220.P10299110731363445880

`char[2*n]+C(ceil(n/2), 2)`
-/

namespace A114220.P10299110731363445880
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f1 j = n then 1 else 0) + Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2

end

end A114220.P10299110731363445880

namespace A114220

/-- `char[2*n]+C(ceil(n/2), 2)` -/
def P10299110731363445880.Spec : Prop :=
  ∀ n, (P10299110731363445880.a n : ℤ) = A114220 n

end A114220

/-! ## A114220.P13194284885423164977

`∑[a(n-2)+and(1, n)]` with `a(0)=1, a(1)=-1`
-/

namespace A114220.P13194284885423164977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, -1] fun n f1 =>
  f1 (n - 2) + (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114220.P13194284885423164977

namespace A114220

/-- `∑[a(n-2)+and(1, n)]` -/
def P13194284885423164977.Spec : Prop :=
  ∀ n, P13194284885423164977.a n = A114220 n

end A114220

/-! ## A114220.P5090578621131302856

`C(ceil(n/2), 2)+(n+1)%2`
-/

namespace A114220.P5090578621131302856
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ⌈(n : ℚ) / 2⌉.toNat 2 + (n + 1) % 2

end

end A114220.P5090578621131302856

namespace A114220

/-- `C(ceil(n/2), 2)+(n+1)%2` -/
def P5090578621131302856.Spec : Prop :=
  ∀ n, (P5090578621131302856.a n : ℤ) = A114220 n

end A114220

/-! ## A114220.P9932147830779877590

`floor(a(n-2)+(n-1)/2)` with `a(0)=1, a(1)=0`
-/

namespace A114220.P9932147830779877590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ⌊(a (n - 2) : ℚ) + ((n : ℤ) - 1 : ℚ) / 2⌋

end

end A114220.P9932147830779877590

namespace A114220

/-- `floor(a(n-2)+(n-1)/2)` -/
def P9932147830779877590.Spec : Prop :=
  ∀ n, P9932147830779877590.a n = A114220 n

end A114220

/-! ## A114220.P14234655534991590125

`a(n-2)-floor((2-n)/2)` with `a(0)=1, a(1)=0`
-/

namespace A114220.P14234655534991590125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 2) - ⌊(2 - (n : ℤ) : ℚ) / 2⌋

end

end A114220.P14234655534991590125

namespace A114220

/-- `a(n-2)-floor((2-n)/2)` -/
def P14234655534991590125.Spec : Prop :=
  ∀ n, P14234655534991590125.a n = A114220 n

end A114220

/-! ## A114220.P2963558391373770140

`ceil(a(n-2)+(n-2)/2)` with `a(0)=1, a(1)=0`
-/

namespace A114220.P2963558391373770140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  ⌈(a (n - 2) : ℚ) + ((n : ℤ) - 2 : ℚ) / 2⌉

end

end A114220.P2963558391373770140

namespace A114220

/-- `ceil(a(n-2)+(n-2)/2)` -/
def P2963558391373770140.Spec : Prop :=
  ∀ n, P2963558391373770140.a n = A114220 n

end A114220

/-! ## A114220.P9463473493677789290

`round(a(n-2)+(n-2)/2)` with `a(0)=1, a(1)=0`
-/

namespace A114220.P9463473493677789290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  SequenceMachineLib.roundAway ((a (n - 2) : ℚ) + ((n : ℤ) - 2 : ℚ) / 2)

end

end A114220.P9463473493677789290

namespace A114220

/-- `round(a(n-2)+(n-2)/2)` -/
def P9463473493677789290.Spec : Prop :=
  ∀ n, P9463473493677789290.a n = A114220 n

end A114220

/-! ## A114220.P14364065897569119863

`∑[∑[a(n-2)-(-1)^n]]` with `a(0)=1, a(1)=-2, a(2)=2`
-/

namespace A114220.P14364065897569119863
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 2] fun n f2 =>
  f2 (n - 2) - (-1) ^ n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114220.P14364065897569119863

namespace A114220

/-- `∑[∑[a(n-2)-(-1)^n]]` -/
def P14364065897569119863.Spec : Prop :=
  ∀ n, P14364065897569119863.a n = A114220 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14364065897569119863.correct : P14364065897569119863.Spec := by
  sequence_tactic Tactics.keepers_merged [A114220] [A114220.P14364065897569119863.f2, A114220.P14364065897569119863.f1, A114220.P14364065897569119863.a, A114220.P6090057398799714214.a] []

end A114220

/-! ## A114220.P555105249918318753

`a(n-2)-∑[a(n-2)²]+n` with `a(0)=1, a(1)=0`
-/

namespace A114220.P555105249918318753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (n : ℤ)

end

end A114220.P555105249918318753

namespace A114220

/-- `a(n-2)-∑[a(n-2)²]+n` -/
def P555105249918318753.Spec : Prop :=
  ∀ n, P555105249918318753.a n = A114220 n

end A114220

/-! ## A114220.P2862707803227681905

`a(n-2)-∑[floor(a(n-2))]+n` with `a(0)=1, a(1)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A114220.P2862707803227681905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 2) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) + (n : ℤ)

end

end A114220.P2862707803227681905

namespace A114220

/-- `a(n-2)-∑[floor(a(n-2))]+n` -/
def P2862707803227681905.Spec : Prop :=
  ∀ n, P2862707803227681905.a n = A114220 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2862707803227681905.correct : P2862707803227681905.Spec := by
  sequence_tactic Tactics.keepers_merged [A114220] [A114220.P2862707803227681905.f1, A114220.P2862707803227681905.a, A114220.P6090057398799714214.a] []

end A114220

/-! ## A114220.P16842473671414734572

`2-(∑[a(n-2)-1]+a(n-1))` with `a(0)=1, a(1)=0`
-/

namespace A114220.P16842473671414734572
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  2 - (∑ j ∈ Finset.range (n + 1), f1 j + a (n - 1))

end

end A114220.P16842473671414734572

namespace A114220

/-- `2-(∑[a(n-2)-1]+a(n-1))` -/
def P16842473671414734572.Spec : Prop :=
  ∀ n, P16842473671414734572.a n = A114220 n

/-- Found by the tactic `keepers_merged`. -/
theorem P16842473671414734572.correct : P16842473671414734572.Spec := by
  sequence_tactic Tactics.keepers_merged [A114220] [A114220.P16842473671414734572.f1, A114220.P16842473671414734572.a, A114220.P6090057398799714214.a] []

end A114220

/-! ## A114220.P9536715363340239223

`2-a(n-1)-∑[a(n-2)-1]` with `a(0)=1, a(1)=0`
-/

namespace A114220.P9536715363340239223
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  2 - a (n - 1) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114220.P9536715363340239223

namespace A114220

/-- `2-a(n-1)-∑[a(n-2)-1]` -/
def P9536715363340239223.Spec : Prop :=
  ∀ n, P9536715363340239223.a n = A114220 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9536715363340239223.correct : P9536715363340239223.Spec := by
  sequence_tactic Tactics.keepers_merged [A114220] [A114220.P9536715363340239223.f1, A114220.P9536715363340239223.a, A114220.P6090057398799714214.a] []

end A114220

/-! ## A114220.P10305572727906793672

`Δ[a(n-2)+n-3]+a(n-2)` with `a(0)=1, a(1)=0`
-/

namespace A114220.P10305572727906793672
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n f1 =>
  f1 (n - 2) + ((n : ℤ) - 3)

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  f1 (n + 1) - f1 n + a (n - 2)

end

end A114220.P10305572727906793672

namespace A114220

/-- `Δ[a(n-2)+n-3]+a(n-2)` -/
def P10305572727906793672.Spec : Prop :=
  ∀ n, P10305572727906793672.a n = A114220 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10305572727906793672.correct : P10305572727906793672.Spec := by
  sequence_tactic Tactics.keepers_merged [A114220] [A114220.P10305572727906793672.f1, A114220.P10305572727906793672.a, A114220.P6090057398799714214.a] []

end A114220

/-! ## A114220.P2389250280010283

`A033638(n-1)-a(n-1)` with `a(0)=1`
-/

namespace A114220.P2389250280010283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A033638 (n - 1) - a (n - 1)

end

end A114220.P2389250280010283

namespace A114220

/-- `A033638(n-1)-a(n-1)` -/
def P2389250280010283.Spec : Prop :=
  ∀ n, P2389250280010283.a n = A114220 n

end A114220

/-!
# A114221: Numbers m such that A114216(m)=3.

The programs for A114221, there is no canonical definition to state claims against.
-/

/-! ## A114221.P16783272699379739882

`eq[3, A114216(n)]`
-/

namespace A114221.P16783272699379739882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114216 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A114221.P16783272699379739882

/-! ## A114221.P13714506176409239502

`eq[3, A000265(A000040(n)+a(n-1))]` with `a(0)=0`
-/

namespace A114221.P13714506176409239502
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  A000265 (A000040 n + f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A114221.P13714506176409239502

/-! ## A114221.P2574149967398725575

`eq[3, A302034(A000040(n)+a(n-1))]` with `a(0)=27`
-/

namespace A114221.P2574149967398725575
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def f2 : ℕ → ℤ := SequenceMachineLib.rec [27] fun n f2 =>
  A302034 (A000040 n + f2 (n - 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A114221.P2574149967398725575

/-! ## A114221.P4508416126646646581

`lt[A359734(A114216(n)), A135010(n+1)]`
-/

namespace A114221.P4508416126646646581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A359734 (A114216 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135010 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A114221.P4508416126646646581

/-!
# A114225: A Pascal-Thue-Morse triangle.

The programs for A114225, there is no canonical definition to state claims against.
-/

/-! ## A114225.P5738811770694237518

`A119335(n)+A004247(n)`
-/

namespace A114225.P5738811770694237518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 n + A004247 n

end

end A114225.P5738811770694237518

/-! ## A114225.P6102139294784211283

`A119335(n)+log2(A117401(n))`
-/

namespace A114225.P6102139294784211283
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A119335 n : ℝ) + Real.logb 2 (A117401 n : ℝ)

end

end A114225.P6102139294784211283

/-! ## A114225.P17019314940402349077

`A077028(n)+A119335(n)-1`
-/

namespace A114225.P17019314940402349077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + (A119335 n - 1)

end

end A114225.P17019314940402349077

/-! ## A114225.P18020620444692834188

`A077028(n)+1-A307156(n)`
-/

namespace A114225.P18020620444692834188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077028 n + (1 - A307156 n)

end

end A114225.P18020620444692834188

/-! ## A114225.P3074252071197612848

`A004247(n)+2-A307156(n)`
-/

namespace A114225.P3074252071197612848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004247 n + (2 - A307156 n)

end

end A114225.P3074252071197612848

/-! ## A114225.P16994826659595934424

`A119335(n)+A002837(A077028(n))`
-/

namespace A114225.P16994826659595934424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 n + A002837 (A077028 n).toNat

end

end A114225.P16994826659595934424

/-! ## A114225.P13850486537438700213

`A119335(n)+A053186(A082046(n))`
-/

namespace A114225.P13850486537438700213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 n + A053186 (A082046 n).toNat

end

end A114225.P13850486537438700213

/-! ## A114225.P5307021502976988917

`A119335(n)+A004526(A157528(n))`
-/

namespace A114225.P5307021502976988917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 n + A004526 (A157528 n).toNat

end

end A114225.P5307021502976988917

/-! ## A114225.P6280277913900011067

`A119335(n)+A086520(A082043(n))`
-/

namespace A114225.P6280277913900011067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 n + A086520 (A082043 n).toNat

end

end A114225.P6280277913900011067

/-! ## A114225.P14356030173037424831

`A119335(n)+A055941(A173787(n))`
-/

namespace A114225.P14356030173037424831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119335 n + A055941 (A173787 n).toNat

end

end A114225.P14356030173037424831

/-!
# A114226: Row sums of a Pascal-Thue-Morse triangle.

The programs for A114226, the canonical program `A114226.P15564824550159561083` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114226 has offset 0).

The definition of A114226 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114226.P15564824550159561083

`∑{#}[n, C(n, #)*A095190(#+2)]`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A114226

/-- `∑{#}[n, C(n, #)*A095190(#+2)]` -/
def P15564824550159561083.Spec : Prop :=
  ∀ n, P15564824550159561083.a n = A114226 n

theorem P15564824550159561083.correct : P15564824550159561083.Spec := by
  intro n
  simp only [A114226]

end A114226

/-! ## A114226.P15017326879954519772

`A306607(A267444(n+1))`
-/

namespace A114226.P15017326879954519772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306607 (A267444 (n + 1)).toNat

end

end A114226.P15017326879954519772

namespace A114226

/-- `A306607(A267444(n+1))` -/
def P15017326879954519772.Spec : Prop :=
  ∀ n, P15017326879954519772.a n = A114226 n

end A114226

/-! ## A114226.P6146412685343875051

`record[A306607(A076972(n+1))]`
-/

namespace A114226.P6146412685343875051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306607 (A076972 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114226.P6146412685343875051

namespace A114226

/-- `record[A306607(A076972(n+1))]` -/
def P6146412685343875051.Spec : Prop :=
  ∀ n, P6146412685343875051.a n = A114226 n

end A114226

/-! ## A114226.P3966904286717576938

`A308702(A119968(n+1))`
-/

namespace A114226.P3966904286717576938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308702 (A119968 (n + 1)).toNat

end

end A114226.P3966904286717576938

namespace A114226

/-- `A308702(A119968(n+1))` -/
def P3966904286717576938.Spec : Prop :=
  ∀ n, P3966904286717576938.a n = A114226 n

end A114226

/-!
# A114228: Smallest number m such that prime(n)+2*prime(m) is a prime.

The programs for A114228, there is no canonical definition to state claims against.
-/

/-! ## A114228.P684653124188823881

`A347381(A290839(ceil(p?[2*n+1]/2))²)`
-/

namespace A114228.P684653124188823881
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347381 (A290839 ⌈(f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℚ) / 2⌉.toNat ^ 2).toNat

end

end A114228.P684653124188823881

/-! ## A114228.P4723451488787140025

`A393612(n+2)/A393595(A003242(n))`
-/

namespace A114228.P4723451488787140025
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A393612 (n + 2) : ℚ) / (A393595 (A003242 n).toNat : ℚ)

end

end A114228.P4723451488787140025

/-! ## A114228.P16107919127726215902

`A186187(A128361(n+1))`
-/

namespace A114228.P16107919127726215902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186187 (A128361 (n + 1)).toNat

end

end A114228.P16107919127726215902

/-!
# A114229: Smallest number m such that A114228(m) = n.

The programs for A114229, there is no canonical definition to state claims against.
-/

/-! ## A114229.P5993894152630043170

`fo[A114228(n+2)-1]+2`
-/

namespace A114229.P5993894152630043170
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114228 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A114229.P5993894152630043170

/-!
# A114230: Largest prime p < prime(n) such that prime(n) + 2 * p is a prime.

The programs for A114230, there is no canonical definition to state claims against.
-/

/-! ## A114230.P17624243091464186337

`A000040(2-A114231(n+2)+n)`
-/

namespace A114230.P17624243091464186337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (2 - A114231 (n + 2) + (n : ℤ)).toNat

end

end A114230.P17624243091464186337

/-! ## A114230.P4268252883546827610

`A008578(n+3-A114231(n+2))`
-/

namespace A114230.P4268252883546827610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 ((n + 3 : ℤ) - A114231 (n + 2)).toNat

end

end A114230.P4268252883546827610

/-! ## A114230.P5941140462258977773

`A008864(2-A114231(n+2)+n)-1`
-/

namespace A114230.P5941140462258977773
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (2 - A114231 (n + 2) + (n : ℤ)).toNat - 1

end

end A114230.P5941140462258977773

/-!
# A114231: Smallest number m such that prime(n) + 2*prime(n-m) is a prime.

The programs for A114231, there is no canonical definition to state claims against.
-/

/-! ## A114231.P1100600670283899945

`2-A000720(A114230(2+n))+n`
-/

namespace A114231.P1100600670283899945
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A000720 (A114230 (2 + n)).toNat + (n : ℤ)

end

end A114231.P1100600670283899945

/-! ## A114231.P2331870664429786988

`n+2-A061395(A114230(n+2))`
-/

namespace A114231.P2331870664429786988
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A061395 (A114230 (n + 2)).toNat

end

end A114231.P2331870664429786988

/-! ## A114231.P1901509276768253624

`1-A079067(A114230(n+2))+n`
-/

namespace A114231.P1901509276768253624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A079067 (A114230 (n + 2)).toNat + (n : ℤ)

end

end A114231.P1901509276768253624

/-! ## A114231.P13923755605165219227

`A058933(A008578(n+1))-A084360(A114230(n+2))`
-/

namespace A114231.P13923755605165219227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A008578 (n + 1)).toNat - A084360 (A114230 (n + 2)).toNat

end

end A114231.P13923755605165219227

/-! ## A114231.P8725476662858304801

`A058933(A065091(n+1))-A058933(A114230(n+2))`
-/

namespace A114231.P8725476662858304801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A065091 (n + 1)).toNat - A058933 (A114230 (n + 2)).toNat

end

end A114231.P8725476662858304801

/-! ## A114231.P17884041328761051877

`A003056(A000124(n))-A084360(A114230(n+2))`
-/

namespace A114231.P17884041328761051877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A000124 n).toNat - A084360 (A114230 (n + 2)).toNat

end

end A114231.P17884041328761051877

/-!
# A114232: n(k) is the minimum number of n that need at least another number of k to make Prime[n]+2*Prime[n-k]a prime.

The programs for A114232, there is no canonical definition to state claims against.
-/

/-! ## A114232.P5454883679440715351

`fo[A114231(n+2)-1]+2`
-/

namespace A114232.P5454883679440715351
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114231 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A114232.P5454883679440715351

/-!
# A114233: Smallest number m such that 2*prime(n) + prime(m) is a prime.

The programs for A114233, there is no canonical definition to state claims against.
-/

/-! ## A114233.P12018965092978511481

`A000720(A073703(3+n))`
-/

namespace A114233.P12018965092978511481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A073703 (3 + n)).toNat

end

end A114233.P12018965092978511481

/-! ## A114233.P3048250999497738954

`A061395(A020483(p?[A007310(n+1)]))`
-/

namespace A114233.P3048250999497738954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007310 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061395 (A020483 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A114233.P3048250999497738954

/-! ## A114233.P13648133320043099867

`A230980(A020483(p?[A047259(n+1)]))`
-/

namespace A114233.P13648133320043099867
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047259 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230980 (A020483 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat).toNat

end

end A114233.P13648133320043099867

/-! ## A114233.P16925275959818361293

`A204901(A215848(n+1))+1`
-/

namespace A114233.P16925275959818361293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204901 (A215848 (n + 1)).toNat + 1

end

end A114233.P16925275959818361293

/-! ## A114233.P7959579447898374640

`A204901(A065091(n+2))+1`
-/

namespace A114233.P7959579447898374640
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204901 (A065091 (n + 2)).toNat + 1

end

end A114233.P7959579447898374640

/-! ## A114233.P4706552181532581410

`A204901(A000040(n+3))+1`
-/

namespace A114233.P4706552181532581410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204901 (A000040 (n + 3)).toNat + 1

end

end A114233.P4706552181532581410

/-! ## A114233.P2261229694119380809

`A204893(A197638(n+1))`
-/

namespace A114233.P2261229694119380809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204893 (A197638 (n + 1)).toNat

end

end A114233.P2261229694119380809

/-!
# A114235: Largest prime p < prime(n) such that 2*prime(n) + p is a prime.

The programs for A114235, there is no canonical definition to state claims against.
-/

/-! ## A114235.P15542386210863841875

`A065091(2-A114236(3+n)+n)`
-/

namespace A114235.P15542386210863841875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (2 - A114236 (3 + n) + (n : ℤ)).toNat

end

end A114235.P15542386210863841875

/-! ## A114235.P10181084589287920942

`A000040(3-A114236(n+3)+n)`
-/

namespace A114235.P10181084589287920942
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (3 - A114236 (n + 3) + (n : ℤ)).toNat

end

end A114235.P10181084589287920942

/-! ## A114235.P11379898756402256469

`A006005(n+3-A114236(n+3))`
-/

namespace A114235.P11379898756402256469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 ((n + 3 : ℤ) - A114236 (n + 3)).toNat

end

end A114235.P11379898756402256469

/-! ## A114235.P13185154507452751806

`A008578(n+4-A114236(n+3))`
-/

namespace A114235.P13185154507452751806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 ((n + 4 : ℤ) - A114236 (n + 3)).toNat

end

end A114235.P13185154507452751806

/-! ## A114235.P5383526769579226954

`A160656(Δ[n²]-A114236(n+3)-n+2)`
-/

namespace A114235.P5383526769579226954
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160656 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - A114236 (n + 3) - (n : ℤ) + 2).toNat

end

end A114235.P5383526769579226954

/-!
# A114236: Smallest number m such that 2*prime(n)+prime(n-m) is a prime.

The programs for A114236, there is no canonical definition to state claims against.
-/

/-! ## A114236.P3459421420627040643

`3-A000720(A114235(3+n))+n`
-/

namespace A114236.P3459421420627040643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - A000720 (A114235 (3 + n)).toNat + (n : ℤ)

end

end A114236.P3459421420627040643

/-! ## A114236.P7934285419122773877

`3-(A061395(A114235(n+3))+A001489(n))`
-/

namespace A114236.P7934285419122773877
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 - (A061395 (A114235 (n + 3)).toNat + A001489 n)

end

end A114236.P7934285419122773877

/-! ## A114236.P10012487327911001369

`Δ[A028552(n)]-(A061395(A114235(n+3))+n+1)`
-/

namespace A114236.P10012487327911001369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028552 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - (A061395 (A114235 (n + 3)).toNat + (n + 1 : ℤ))

end

end A114236.P10012487327911001369

/-! ## A114236.P16708162952554128469

`A008619(2*n+5)-A061395(A114235(n+3))`
-/

namespace A114236.P16708162952554128469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * n + 5) - A061395 (A114235 (n + 3)).toNat

end

end A114236.P16708162952554128469

/-! ## A114236.P18199015524184678270

`n+2-A079067(A114235(n+3))`
-/

namespace A114236.P18199015524184678270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℤ) - A079067 (A114235 (n + 3)).toNat

end

end A114236.P18199015524184678270

/-!
# A114238: a(n) = binomial(2+2*n, 2+n) * binomial(7+2*n, n).

The programs for A114238, the canonical program `A114238.P5442092469993467284` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114238 has offset 0).

The definition of A114238 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(2+2*n, 2+n)*C(7+2*n, n)` (program `A114238.P5442092469993467284`, by `A114238.P5442092469993467284.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114238.P5442092469993467284

`C(2+2*n, 2+n)*C(7+2*n, n)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114238

/-- `C(2+2*n, 2+n)*C(7+2*n, n)` -/
def P5442092469993467284.Spec : Prop :=
  ∀ n, (P5442092469993467284.a n : ℤ) = A114238 n

theorem P5442092469993467284.correct : P5442092469993467284.Spec := by
  intro n
  simp only [A114238]

end A114238

/-! ## A114238.P1832379958581836598

`A001791(n+1)*A030053(n+3)`
-/

namespace A114238.P1832379958581836598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001791 (n + 1) * A030053 (n + 3)

end

end A114238.P1832379958581836598

namespace A114238

/-- `A001791(n+1)*A030053(n+3)` -/
def P1832379958581836598.Spec : Prop :=
  ∀ n, P1832379958581836598.a n = A114238 n

end A114238

/-! ## A114238.P12797519696514901497

`A030053(n+3)*A062344(A034856(n+1))`
-/

namespace A114238.P12797519696514901497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030053 (n + 3) * A062344 (A034856 (n + 1)).toNat

end

end A114238.P12797519696514901497

namespace A114238

/-- `A030053(n+3)*A062344(A034856(n+1))` -/
def P12797519696514901497.Spec : Prop :=
  ∀ n, P12797519696514901497.a n = A114238 n

end A114238

/-! ## A114238.P10112950915450552626

`(A002696(n+4)-A003516(n+3))*A001791(n+1)`
-/

namespace A114238.P10112950915450552626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002696 (n + 4) - A003516 (n + 3)) * A001791 (n + 1)

end

end A114238.P10112950915450552626

namespace A114238

/-- `(A002696(n+4)-A003516(n+3))*A001791(n+1)` -/
def P10112950915450552626.Spec : Prop :=
  ∀ n, P10112950915450552626.a n = A114238 n

end A114238

/-! ## A114238.P5896037239659707601

`A062190(C(2*n+3, 2)+n)`
-/

namespace A114238.P5896037239659707601
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062190 (Nat.choose (2 * n + 3) 2 + n)

end

end A114238.P5896037239659707601

namespace A114238

/-- `A062190(C(2*n+3, 2)+n)` -/
def P5896037239659707601.Spec : Prop :=
  ∀ n, P5896037239659707601.a n = A114238 n

end A114238

/-!
# A114239: a(n) = (n+1)(n+2)^3*(n+3)(n^2 + 4n + 5)/120.

The programs for A114239, the canonical program `A114239.P12593152605643686974` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114239 has offset 0).

The definition of A114239 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114239.anchor (n : ℕ) : (A114239 n : ℚ) = ((n + 1) * (n + 2) ^ 3 * (n + 3) * (n ^ 2 + 4 * n + 5) : ℚ) / 120` in `Proof.A114.A114239`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114239.P17566131585892493345

`ogf((1+10x+20x^2+10x^3+x^4)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A114239.P17566131585892493345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 10, 20, 10, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A114239.P17566131585892493345

namespace A114239

/-- `ogf((1+10x+20x^2+10x^3+x^4)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P17566131585892493345.Spec : Prop :=
  ∀ n, P17566131585892493345.a n = A114239 n

end A114239

/-! ## A114239.P12593152605643686974

`(n+1)*(n+2)^3*(n+3)*(n²+4*n+5)/120`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114239

/-- `(n+1)*(n+2)^3*(n+3)*(n²+4*n+5)/120` -/
def P12593152605643686974.Spec : Prop :=
  ∀ n, P12593152605643686974.a n = (A114239 n : ℚ)

end A114239

/-! ## A114239.P13968682483681543345

`∑[∑[∑[A160747(n)]]]`
-/

namespace A114239.P13968682483681543345
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160747 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114239.P13968682483681543345

namespace A114239

/-- `∑[∑[∑[A160747(n)]]]` -/
def P13968682483681543345.Spec : Prop :=
  ∀ n, P13968682483681543345.a n = A114239 n

end A114239

/-! ## A114239.P4570444618952682839

`(n/2+1)*A213547(n+1)`
-/

namespace A114239.P4570444618952682839
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℚ) / 2 + 1) * (A213547 (n + 1) : ℚ)

end

end A114239.P4570444618952682839

namespace A114239

/-- `(n/2+1)*A213547(n+1)` -/
def P4570444618952682839.Spec : Prop :=
  ∀ n, P4570444618952682839.a n = (A114239 n : ℚ)

end A114239

/-! ## A114239.P1251133648597184150

`∑[A083200(n+2)]`
-/

namespace A114239.P1251133648597184150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083200 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114239.P1251133648597184150

namespace A114239

/-- `∑[A083200(n+2)]` -/
def P1251133648597184150.Spec : Prop :=
  ∀ n, P1251133648597184150.a n = A114239 n

end A114239

/-! ## A114239.P13518430992262862396

`Δ[(A107968(n)-A107969(n))/2]`
-/

namespace A114239.P13518430992262862396
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A107968 n - A107969 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114239.P13518430992262862396

namespace A114239

/-- `Δ[(A107968(n)-A107969(n))/2]` -/
def P13518430992262862396.Spec : Prop :=
  ∀ n, P13518430992262862396.a n = (A114239 n : ℚ)

end A114239

/-!
# A114240: a(n) = (n+1)*(n+2)^2*(n+3)*(7*n^2 + 23*n + 20)/240.

The programs for A114240, the canonical program `A114240.P4776257588951217897` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114240 has offset 0).

The definition of A114240 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114240.anchor (n : ℕ) : (A114240 n : ℚ) = ((n + 1) * (n + 2) ^ 2 * (n + 3) * (7 * n ^ 2 + 23 * n + 20) : ℚ) / 240` in `Proof.A114.A114240`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114240.P3391244760457369153

`ogf((1+8x+10x^2+2x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A114240.P3391244760457369153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 8, 10, 2] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A114240.P3391244760457369153

namespace A114240

/-- `ogf((1+8x+10x^2+2x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P3391244760457369153.Spec : Prop :=
  ∀ n, P3391244760457369153.a n = A114240 n

end A114240

/-! ## A114240.P15882979599995323143

`(n+1)*(n+2)²*(n+3)*((7*n+23)*n+20)/240`
-/

namespace A114240.P15882979599995323143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1) * (n + 2) ^ 2 * (n + 3) * ((7 * n + 23) * n + 20) : ℚ) / 240

end

end A114240.P15882979599995323143

namespace A114240

/-- `(n+1)*(n+2)²*(n+3)*((7*n+23)*n+20)/240` -/
def P15882979599995323143.Spec : Prop :=
  ∀ n, P15882979599995323143.a n = (A114240 n : ℚ)

end A114240

/-! ## A114240.P4776257588951217897

`(n+1)*(n+2)²*(n+3)*(7*n²+23*n+20)/240`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114240

/-- `(n+1)*(n+2)²*(n+3)*(7*n²+23*n+20)/240` -/
def P4776257588951217897.Spec : Prop :=
  ∀ n, P4776257588951217897.a n = (A114240 n : ℚ)

end A114240

/-! ## A114240.P1488403407674334501

`2*A213547(n+1)-A051923(n)`
-/

namespace A114240.P1488403407674334501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A213547 (n + 1) - A051923 n

end

end A114240.P1488403407674334501

namespace A114240

/-- `2*A213547(n+1)-A051923(n)` -/
def P1488403407674334501.Spec : Prop :=
  ∀ n, P1488403407674334501.a n = A114240 n

end A114240

/-! ## A114240.P11527932524304663243

`∑[∑[A213843(n+1)+A212415(n)]]`
-/

namespace A114240.P11527932524304663243
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213843 (n + 1) + A212415 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114240.P11527932524304663243

namespace A114240

/-- `∑[∑[A213843(n+1)+A212415(n)]]` -/
def P11527932524304663243.Spec : Prop :=
  ∀ n, P11527932524304663243.a n = A114240 n

end A114240

/-! ## A114240.P13643373269928185658

`∑[A271662(n)+∑[A172123(n+1)]]`
-/

namespace A114240.P13643373269928185658
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172123 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271662 n + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114240.P13643373269928185658

namespace A114240

/-- `∑[A271662(n)+∑[A172123(n+1)]]` -/
def P13643373269928185658.Spec : Prop :=
  ∀ n, P13643373269928185658.a n = A114240 n

end A114240

/-! ## A114240.P290025217206463180

`∑[∑[A213549(n+1)+A185355(n+1)]]`
-/

namespace A114240.P290025217206463180
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213549 (n + 1) + A185355 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114240.P290025217206463180

namespace A114240

/-- `∑[∑[A213549(n+1)+A185355(n+1)]]` -/
def P290025217206463180.Spec : Prop :=
  ∀ n, P290025217206463180.a n = A114240 n

end A114240

/-! ## A114240.P8372433145373122136

`A108649(n)+A108683(n)-A108677(n)`
-/

namespace A114240.P8372433145373122136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108649 n + (A108683 n - A108677 n)

end

end A114240.P8372433145373122136

namespace A114240

/-- `A108649(n)+A108683(n)-A108677(n)` -/
def P8372433145373122136.Spec : Prop :=
  ∀ n, P8372433145373122136.a n = A114240 n

end A114240

/-! ## A114240.P4564547952838437838

`∑[A085461(n+1)+A006414(n)]-A006414(n)`
-/

namespace A114240.P4564547952838437838
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085461 (n + 1) + A006414 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A006414 n

end

end A114240.P4564547952838437838

namespace A114240

/-- `∑[A085461(n+1)+A006414(n)]-A006414(n)` -/
def P4564547952838437838.Spec : Prop :=
  ∀ n, P4564547952838437838.a n = A114240 n

end A114240

/-! ## A114240.P1309222691637760121

`∑[∑[A002378((n+1)²)-A001296(n+1)]]`
-/

namespace A114240.P1309222691637760121
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002378 ((n + 1) ^ 2) - A001296 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114240.P1309222691637760121

namespace A114240

/-- `∑[∑[A002378((n+1)²)-A001296(n+1)]]` -/
def P1309222691637760121.Spec : Prop :=
  ∀ n, P1309222691637760121.a n = A114240 n

end A114240

/-!
# A114241: a(n) = (n+1)*(n+2)*(n+3)*(11*n^2 + 29*n + 20)/120.

The programs for A114241, the canonical program `A114241.P4888421832462924666` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114241 has offset 0).

The definition of A114241 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114241.anchor (n : ℕ) : (A114241 n : ℚ) = ((n + 1) * (n + 2) * (n + 3) * (11 * n ^ 2 + 29 * n + 20) : ℚ) / 120` in `Proof.A114.A114241`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114241.P17479366867101189405

`ogf((1+6x+4x^2)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))`
-/

namespace A114241.P17479366867101189405
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 4] [1, -6, 15, -20, 15, -6, 1] n

end

end A114241.P17479366867101189405

namespace A114241

/-- `ogf((1+6x+4x^2)/(1-6x+15x^2-20x^3+15x^4-6x^5+x^6))` -/
def P17479366867101189405.Spec : Prop :=
  ∀ n, P17479366867101189405.a n = A114241 n

end A114241

/-! ## A114241.P16161849772230902893

`C(n+3, 3)*(11*n²+29*n+20)/20`
-/

namespace A114241.P16161849772230902893
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.choose (n + 3) 3 * (11 * n ^ 2 + 29 * n + 20) : ℚ) / 20

end

end A114241.P16161849772230902893

namespace A114241

/-- `C(n+3, 3)*(11*n²+29*n+20)/20` -/
def P16161849772230902893.Spec : Prop :=
  ∀ n, P16161849772230902893.a n = (A114241 n : ℚ)

end A114241

/-! ## A114241.P4888421832462924666

`(n+1)*(n+2)*(n+3)*(11*n²+29*n+20)/120`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114241

/-- `(n+1)*(n+2)*(n+3)*(11*n²+29*n+20)/120` -/
def P4888421832462924666.Spec : Prop :=
  ∀ n, P4888421832462924666.a n = (A114241 n : ℚ)

end A114241

/-! ## A114241.P13995829472261180999

`∑[∑[∑[∑[a(n-1)+11]]]]` with `a(0)=1, a(1)=8`
-/

namespace A114241.P13995829472261180999
noncomputable section

def f4 : ℕ → ℕ := SequenceMachineLib.rec [1, 8] fun n f4 =>
  f4 (n - 1) + 11

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114241.P13995829472261180999

namespace A114241

/-- `∑[∑[∑[∑[a(n-1)+11]]]]` -/
def P13995829472261180999.Spec : Prop :=
  ∀ n, (P13995829472261180999.a n : ℤ) = A114241 n

end A114241

/-! ## A114241.P16958272088044453565

`∑[∑[∑[∑[ogf((1+6x+4x^2)/(1-2x+x^2))]]]]`
-/

namespace A114241.P16958272088044453565
noncomputable section

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 4] [1, -2, 1] n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f4 j

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114241.P16958272088044453565

namespace A114241

/-- `∑[∑[∑[∑[ogf((1+6x+4x^2)/(1-2x+x^2))]]]]` -/
def P16958272088044453565.Spec : Prop :=
  ∀ n, P16958272088044453565.a n = A114241 n

end A114241

/-! ## A114241.P10486142370296457349

`∑[∑[(n+1)*n²]]+(n+1)*C(n+4, 4)`
-/

namespace A114241.P10486142370296457349
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * n ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n + 1) * Nat.choose (n + 4) 4

end

end A114241.P10486142370296457349

namespace A114241

/-- `∑[∑[(n+1)*n²]]+(n+1)*C(n+4, 4)` -/
def P10486142370296457349.Spec : Prop :=
  ∀ n, (P10486142370296457349.a n : ℤ) = A114241 n

end A114241

/-! ## A114241.P3351118005280373834

`A056118(n)-A033488(n)`
-/

namespace A114241.P3351118005280373834
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056118 n - A033488 n

end

end A114241.P3351118005280373834

namespace A114241

/-- `A056118(n)-A033488(n)` -/
def P3351118005280373834.Spec : Prop :=
  ∀ n, P3351118005280373834.a n = A114241 n

end A114241

/-! ## A114241.P6380137476002955407

`A277935(n+1)+A271662(n)`
-/

namespace A114241.P6380137476002955407
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277935 (n + 1) + A271662 n

end

end A114241.P6380137476002955407

namespace A114241

/-- `A277935(n+1)+A271662(n)` -/
def P6380137476002955407.Spec : Prop :=
  ∀ n, P6380137476002955407.a n = A114241 n

end A114241

/-! ## A114241.P11352358889644133558

`A027800(n)+2*A051836(n)`
-/

namespace A114241.P11352358889644133558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027800 n + 2 * A051836 n

end

end A114241.P11352358889644133558

namespace A114241

/-- `A027800(n)+2*A051836(n)` -/
def P11352358889644133558.Spec : Prop :=
  ∀ n, P11352358889644133558.a n = A114241 n

end A114241

/-! ## A114241.P15509176400116641290

`A006324(n+1)+∑[A264854(n)]`
-/

namespace A114241.P15509176400116641290
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264854 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006324 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114241.P15509176400116641290

namespace A114241

/-- `A006324(n+1)+∑[A264854(n)]` -/
def P15509176400116641290.Spec : Prop :=
  ∀ n, P15509176400116641290.a n = A114241 n

end A114241

/-! ## A114241.P12563562598940365794

`A271662(n)+∑[A033488(n)/2]`
-/

namespace A114241.P12563562598940365794
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A033488 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A271662 n : ℚ) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114241.P12563562598940365794

namespace A114241

/-- `A271662(n)+∑[A033488(n)/2]` -/
def P12563562598940365794.Spec : Prop :=
  ∀ n, P12563562598940365794.a n = (A114241 n : ℚ)

end A114241

/-! ## A114241.P4468676106864851621

`A207361(n+1)+A051836(n)`
-/

namespace A114241.P4468676106864851621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207361 (n + 1) + A051836 n

end

end A114241.P4468676106864851621

namespace A114241

/-- `A207361(n+1)+A051836(n)` -/
def P4468676106864851621.Spec : Prop :=
  ∀ n, P4468676106864851621.a n = A114241 n

end A114241

/-! ## A114241.P12304149036774811373

`A207361(n+1)+∑[A001296(n)]`
-/

namespace A114241.P12304149036774811373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001296 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A207361 (n + 1) + ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114241.P12304149036774811373

namespace A114241

/-- `A207361(n+1)+∑[A001296(n)]` -/
def P12304149036774811373.Spec : Prop :=
  ∀ n, P12304149036774811373.a n = A114241 n

end A114241

/-!
# A114242: a(n) = (n+1)(n+2)^2*(n+3)^2*(n+4)(2n+5)/720.

The programs for A114242, the canonical program `A114242.P13012136345172198952` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114242 has offset 0).

The definition of A114242 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114242.anchor (n : ℕ) : (A114242 n : ℚ) = ((n + 1) * (n + 2) ^ 2 * (n + 3) ^ 2 * (n + 4) * (2 * n + 5) : ℚ) / 720` in `Proof.A114.A114242`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114242.P17073978204057164975

`ogf((1+6x+6x^2+x^3)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))`
-/

namespace A114242.P17073978204057164975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 6, 1] [1, -8, 28, -56, 70, -56, 28, -8, 1] n

end

end A114242.P17073978204057164975

namespace A114242

/-- `ogf((1+6x+6x^2+x^3)/(1-8x+28x^2-56x^3+70x^4-56x^5+28x^6-8x^7+x^8))` -/
def P17073978204057164975.Spec : Prop :=
  ∀ n, P17073978204057164975.a n = A114242 n

end A114242

/-! ## A114242.P13012136345172198952

`(n+1)*(n+2)²*(n+3)²*(n+4)*(2*n+5)/720`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114242

/-- `(n+1)*(n+2)²*(n+3)²*(n+4)*(2*n+5)/720` -/
def P13012136345172198952.Spec : Prop :=
  ∀ n, P13012136345172198952.a n = (A114242 n : ℚ)

end A114242

/-! ## A114242.P3815165514989528136

`∑[A114244(n)]`
-/

namespace A114242.P3815165514989528136
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114244 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114242.P3815165514989528136

namespace A114242

/-- `∑[A114244(n)]` -/
def P3815165514989528136.Spec : Prop :=
  ∀ n, P3815165514989528136.a n = A114242 n

end A114242

/-! ## A114242.P10226018019335337179

`∑[∑[A085463(1+n)]]`
-/

namespace A114242.P10226018019335337179
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085463 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114242.P10226018019335337179

namespace A114242

/-- `∑[∑[A085463(1+n)]]` -/
def P10226018019335337179.Spec : Prop :=
  ∀ n, P10226018019335337179.a n = A114242 n

end A114242

/-! ## A114242.P11639246842277261263

`∑[∑[∑[A185505(n+1)]]]`
-/

namespace A114242.P11639246842277261263
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185505 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114242.P11639246842277261263

namespace A114242

/-- `∑[∑[∑[A185505(n+1)]]]` -/
def P11639246842277261263.Spec : Prop :=
  ∀ n, P11639246842277261263.a n = A114242 n

end A114242

/-! ## A114242.P3242083720264262967

`2*A107891(n)-A107968(n)`
-/

namespace A114242.P3242083720264262967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A107891 n - A107968 n

end

end A114242.P3242083720264262967

namespace A114242

/-- `2*A107891(n)-A107968(n)` -/
def P3242083720264262967.Spec : Prop :=
  ∀ n, P3242083720264262967.a n = A114242 n

end A114242

/-! ## A114242.P9549270379648461574

`2*A108680(n)-A107959(n)`
-/

namespace A114242.P9549270379648461574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108680 n - A107959 n

end

end A114242.P9549270379648461574

namespace A114242

/-- `2*A108680(n)-A107959(n)` -/
def P9549270379648461574.Spec : Prop :=
  ∀ n, P9549270379648461574.a n = A114242 n

end A114242

/-! ## A114242.P10685614038958315005

`2*A114239(n)-A107969(n)`
-/

namespace A114242.P10685614038958315005
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A114239 n - A107969 n

end

end A114242.P10685614038958315005

namespace A114242

/-- `2*A114239(n)-A107969(n)` -/
def P10685614038958315005.Spec : Prop :=
  ∀ n, P10685614038958315005.a n = A114242 n

end A114242

/-! ## A114242.P4887680106264698521

`A006857(n)+A108680(n)-A107891(n)`
-/

namespace A114242.P4887680106264698521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006857 n + (A108680 n - A107891 n)

end

end A114242.P4887680106264698521

namespace A114242

/-- `A006857(n)+A108680(n)-A107891(n)` -/
def P4887680106264698521.Spec : Prop :=
  ∀ n, P4887680106264698521.a n = A114242 n

end A114242

/-! ## A114242.P1915992296565170633

`A107891(n)+A108680(n)-A107956(n)`
-/

namespace A114242.P1915992296565170633
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107891 n + (A108680 n - A107956 n)

end

end A114242.P1915992296565170633

namespace A114242

/-- `A107891(n)+A108680(n)-A107956(n)` -/
def P1915992296565170633.Spec : Prop :=
  ∀ n, P1915992296565170633.a n = A114242 n

end A114242

/-! ## A114242.P10771711817117089255

`A114239(n)+A114244(n)-A108682(n)`
-/

namespace A114242.P10771711817117089255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114239 n + (A114244 n - A108682 n)

end

end A114242.P10771711817117089255

namespace A114242

/-- `A114239(n)+A114244(n)-A108682(n)` -/
def P10771711817117089255.Spec : Prop :=
  ∀ n, P10771711817117089255.a n = A114242 n

end A114242

/-! ## A114242.P4811068635001236005

`∑[A213547(n+1)+A040977(n)]-A040977(n)`
-/

namespace A114242.P4811068635001236005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213547 (n + 1) + A040977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A040977 n

end

end A114242.P4811068635001236005

namespace A114242

/-- `∑[A213547(n+1)+A040977(n)]-A040977(n)` -/
def P4811068635001236005.Spec : Prop :=
  ∀ n, P4811068635001236005.a n = A114242 n

end A114242

/-! ## A114242.P778009530898895080

`Δ[A107968(n)]-A107969(n+1)`
-/

namespace A114242.P778009530898895080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107968 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A107969 (n + 1)

end

end A114242.P778009530898895080

namespace A114242

/-- `Δ[A107968(n)]-A107969(n+1)` -/
def P778009530898895080.Spec : Prop :=
  ∀ n, P778009530898895080.a n = A114242 n

end A114242

/-! ## A114242.P2690118424783668027

`A107969(n+1)-A107970(n+1)`
-/

namespace A114242.P2690118424783668027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107969 (n + 1) - A107970 (n + 1)

end

end A114242.P2690118424783668027

namespace A114242

/-- `A107969(n+1)-A107970(n+1)` -/
def P2690118424783668027.Spec : Prop :=
  ∀ n, P2690118424783668027.a n = A114242 n

end A114242

/-! ## A114242.P139439714167153423

`A108671(n+1)-A108646(n+1)`
-/

namespace A114242.P139439714167153423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108671 (n + 1) - A108646 (n + 1)

end

end A114242.P139439714167153423

namespace A114242

/-- `A108671(n+1)-A108646(n+1)` -/
def P139439714167153423.Spec : Prop :=
  ∀ n, P139439714167153423.a n = A114242 n

end A114242

/-! ## A114242.P7864988321759824250

`A114239(n+1)-A108682(n+1)`
-/

namespace A114242.P7864988321759824250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114239 (n + 1) - A108682 (n + 1)

end

end A114242.P7864988321759824250

namespace A114242

/-- `A114239(n+1)-A108682(n+1)` -/
def P7864988321759824250.Spec : Prop :=
  ∀ n, P7864988321759824250.a n = A114242 n

end A114242

/-! ## A114242.P11398566083261582644

`Δ[A107968(n)-A107969(n)]-A107969(n)`
-/

namespace A114242.P11398566083261582644
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107968 n - A107969 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A107969 n

end

end A114242.P11398566083261582644

namespace A114242

/-- `Δ[A107968(n)-A107969(n)]-A107969(n)` -/
def P11398566083261582644.Spec : Prop :=
  ∀ n, P11398566083261582644.a n = A114242 n

end A114242

/-! ## A114242.P8583140062175954667

`A006857(n+1)-(A114244(n+1)+A006857(n))`
-/

namespace A114242.P8583140062175954667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006857 (n + 1) - (A114244 (n + 1) + A006857 n)

end

end A114242.P8583140062175954667

namespace A114242

/-- `A006857(n+1)-(A114244(n+1)+A006857(n))` -/
def P8583140062175954667.Spec : Prop :=
  ∀ n, P8583140062175954667.a n = A114242 n

end A114242

/-!
# A114243: a(n) = (n+1)*(n+2)^2*(n+3)*(n+4)*(3*n+5)/240.

The programs for A114243, the canonical program `A114243.P1043288665764533513` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114243 has offset 0).

The definition of A114243 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114243.anchor (n : ℕ) : (A114243 n : ℚ) = ((n + 1) * (n + 2) ^ 2 * (n + 3) * (n + 4) * (3 * n + 5) : ℚ) / 240` in `Proof.A114.A114243`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114243.P87174967050307209

`ogf((1+5x+3x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A114243.P87174967050307209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 3] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A114243.P87174967050307209

namespace A114243

/-- `ogf((1+5x+3x^2)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P87174967050307209.Spec : Prop :=
  ∀ n, P87174967050307209.a n = A114243 n

end A114243

/-! ## A114243.P1043288665764533513

`(n+1)*(n+2)²*(n+3)*(n+4)*(3*n+5)/240`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114243

/-- `(n+1)*(n+2)²*(n+3)*(n+4)*(3*n+5)/240` -/
def P1043288665764533513.Spec : Prop :=
  ∀ n, P1043288665764533513.a n = (A114243 n : ℚ)

end A114243

/-! ## A114243.P16470704804741892263

`∑[A110159(n)]`
-/

namespace A114243.P16470704804741892263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110159 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114243.P16470704804741892263

namespace A114243

/-- `∑[A110159(n)]` -/
def P16470704804741892263.Spec : Prop :=
  ∀ n, P16470704804741892263.a n = A114243 n

end A114243

/-! ## A114243.P16907762306978282698

`∑[∑[A187673(n)]]`
-/

namespace A114243.P16907762306978282698
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187673 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114243.P16907762306978282698

namespace A114243

/-- `∑[∑[A187673(n)]]` -/
def P16907762306978282698.Spec : Prop :=
  ∀ n, P16907762306978282698.a n = A114243 n

end A114243

/-! ## A114243.P13349722294137299453

`∑[∑[∑[A005920(n)]]]`
-/

namespace A114243.P13349722294137299453
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005920 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114243.P13349722294137299453

namespace A114243

/-- `∑[∑[∑[A005920(n)]]]` -/
def P13349722294137299453.Spec : Prop :=
  ∀ n, P13349722294137299453.a n = A114243 n

end A114243

/-! ## A114243.P5794718618975743347

`2*A108683(n)-A108677(n)`
-/

namespace A114243.P5794718618975743347
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A108683 n - A108677 n

end

end A114243.P5794718618975743347

namespace A114243

/-- `2*A108683(n)-A108677(n)` -/
def P5794718618975743347.Spec : Prop :=
  ∀ n, P5794718618975743347.a n = A114243 n

end A114243

/-! ## A114243.P13012225041688968679

`A050405(n)-∑[∑[A027480(n)]]`
-/

namespace A114243.P13012225041688968679
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027480 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050405 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114243.P13012225041688968679

namespace A114243

/-- `A050405(n)-∑[∑[A027480(n)]]` -/
def P13012225041688968679.Spec : Prop :=
  ∀ n, P13012225041688968679.a n = A114243 n

end A114243

/-! ## A114243.P14103654910427229684

`A050405(n)+A051879(n)-A271567(n)`
-/

namespace A114243.P14103654910427229684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050405 n + (A051879 n - A271567 n)

end

end A114243.P14103654910427229684

namespace A114243

/-- `A050405(n)+A051879(n)-A271567(n)` -/
def P14103654910427229684.Spec : Prop :=
  ∀ n, P14103654910427229684.a n = A114243 n

end A114243

/-! ## A114243.P4010387301719878055

`A107963(n)-A000579(A020710(n))`
-/

namespace A114243.P4010387301719878055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107963 n - A000579 (A020710 n).toNat

end

end A114243.P4010387301719878055

namespace A114243

/-- `A107963(n)-A000579(A020710(n))` -/
def P4010387301719878055.Spec : Prop :=
  ∀ n, P4010387301719878055.a n = A114243 n

end A114243

/-! ## A114243.P4838292323188929329

`A051172(2*(n+4))-A011797(n+3)`
-/

namespace A114243.P4838292323188929329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051172 (2 * (n + 4)) - A011797 (n + 3)

end

end A114243.P4838292323188929329

namespace A114243

/-- `A051172(2*(n+4))-A011797(n+3)` -/
def P4838292323188929329.Spec : Prop :=
  ∀ n, P4838292323188929329.a n = A114243 n

end A114243

/-!
# A114244: a(n) = (n+1)*(n+2)^2*(n+3)*(7n^2 + 28n + 30)/360.

The programs for A114244, the canonical program `A114244.P3005946817853319940` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114244 has offset 0).

The definition of A114244 is `verified`: an anchor theorem with a hand-written proof shows that the Lean definition equals an independent definition of the sequence: the theorem `A114244.anchor (n : ℕ) : (A114244 n : ℚ) = ((n + 1) * (n + 2) ^ 2 * (n + 3) * (7 * n ^ 2 + 28 * n + 30) : ℚ) / 360` in `Proof.A114.A114244`. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114244.P12329485846112648075

`ogf((1+6x+6x^2+x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))`
-/

namespace A114244.P12329485846112648075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 6, 6, 1] [1, -7, 21, -35, 35, -21, 7, -1] n

end

end A114244.P12329485846112648075

namespace A114244

/-- `ogf((1+6x+6x^2+x^3)/(1-7x+21x^2-35x^3+35x^4-21x^5+7x^6-x^7))` -/
def P12329485846112648075.Spec : Prop :=
  ∀ n, P12329485846112648075.a n = A114244 n

end A114244

/-! ## A114244.P3005946817853319940

`(n+1)*(n+2)²*(n+3)*(7*n²+28*n+30)/360`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114244

/-- `(n+1)*(n+2)²*(n+3)*(7*n²+28*n+30)/360` -/
def P3005946817853319940.Spec : Prop :=
  ∀ n, P3005946817853319940.a n = (A114244 n : ℚ)

end A114244

/-! ## A114244.P8235801955661575798

`∑[A085463(1+n)]`
-/

namespace A114244.P8235801955661575798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085463 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114244.P8235801955661575798

namespace A114244

/-- `∑[A085463(1+n)]` -/
def P8235801955661575798.Spec : Prop :=
  ∀ n, P8235801955661575798.a n = A114244 n

end A114244

/-! ## A114244.P8060941134238321483

`∑[∑[A185505(n+1)]]`
-/

namespace A114244.P8060941134238321483
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185505 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114244.P8060941134238321483

namespace A114244

/-- `∑[∑[A185505(n+1)]]` -/
def P8060941134238321483.Spec : Prop :=
  ∀ n, P8060941134238321483.a n = A114244 n

end A114244

/-! ## A114244.P17240912028017378527

`∑[∑[∑[A063490(n+1)]]]`
-/

namespace A114244.P17240912028017378527
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063490 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114244.P17240912028017378527

namespace A114244

/-- `∑[∑[∑[A063490(n+1)]]]` -/
def P17240912028017378527.Spec : Prop :=
  ∀ n, P17240912028017378527.a n = A114244 n

end A114244

/-! ## A114244.P18298969303804033615

`A108682(n)+A114239(n)-A107969(n)`
-/

namespace A114244.P18298969303804033615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108682 n + (A114239 n - A107969 n)

end

end A114244.P18298969303804033615

namespace A114244

/-- `A108682(n)+A114239(n)-A107969(n)` -/
def P18298969303804033615.Spec : Prop :=
  ∀ n, P18298969303804033615.a n = A114244 n

end A114244

/-! ## A114244.P13407938362539075950

`A108682(n)+A114242(n)-A114239(n)`
-/

namespace A114244.P13407938362539075950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A108682 n + (A114242 n - A114239 n)

end

end A114244.P13407938362539075950

namespace A114244

/-- `A108682(n)+A114242(n)-A114239(n)` -/
def P13407938362539075950.Spec : Prop :=
  ∀ n, P13407938362539075950.a n = A114244 n

end A114244

/-! ## A114244.P13093223115301240291

`Δ[A107969(n)-A107970(n)]`
-/

namespace A114244.P13093223115301240291
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107969 n - A107970 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114244.P13093223115301240291

namespace A114244

/-- `Δ[A107969(n)-A107970(n)]` -/
def P13093223115301240291.Spec : Prop :=
  ∀ n, P13093223115301240291.a n = A114244 n

end A114244

/-!
# A114245: Number of Fermat pseudoprimes to base 3 less than 10^n.

The programs for A114245, there is no canonical definition to state claims against.
-/

/-! ## A114245.P6341903823667433801

`floor((A001629(2*(n+1))-A048158(A230655(n+2)))/3)`
-/

namespace A114245.P6341903823667433801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A001629 (2 * (n + 1)) - A048158 (A230655 (n + 2)).toNat : ℚ) / 3⌋

end

end A114245.P6341903823667433801

/-! ## A114245.P8763558849457080649

`floor(∑[log2(A045529(n))])`
-/

namespace A114245.P8763558849457080649
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (A045529 n : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊∑ j ∈ Finset.range (n + 1), f1 j⌋

end

end A114245.P8763558849457080649

/-!
# A114246: Number of Fermat pseudoprimes to bases 2 and 3 less than 10^n.

The programs for A114246, there is no canonical definition to state claims against.
-/

/-! ## A114246.P7082505322477948987

`A098182(n)-A136757((5^n-1)/4)`
-/

namespace A114246.P7082505322477948987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098182 n - A136757 (SequenceMachineLib.roundAway (((5 ^ n : ℤ) - 1 : ℚ) / 4)).toNat

end

end A114246.P7082505322477948987

/-! ## A114246.P3241260747411982947

`A338726(n)-A175632(A338729(n))`
-/

namespace A114246.P3241260747411982947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338726 n - A175632 (A338729 n).toNat

end

end A114246.P3241260747411982947

/-! ## A114246.P7222601592392573449

`∑[A002605(n)]-A001221(A057088(n))`
-/

namespace A114246.P7222601592392573449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002605 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A001221 (A057088 n).toNat

end

end A114246.P7222601592392573449

/-!
# A114247: Number of Fermat pseudoprimes to base 5 less than 10^n.

The programs for A114247, there is no canonical definition to state claims against.
-/

/-! ## A114247.P3401782439294072841

`A220496(2^n-1)-(2^n-2)`
-/

namespace A114247.P3401782439294072841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220496 (2 ^ n - 1) - ((2 ^ n : ℤ) - 2)

end

end A114247.P3401782439294072841

/-! ## A114247.P13915933578131743055

`A008651(A255613(n+1))`
-/

namespace A114247.P13915933578131743055
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008651 (A255613 (n + 1)).toNat

end

end A114247.P13915933578131743055

/-!
# A114249: Number of Fermat pseudoprimes to base 7 less than 10^n.

The programs for A114249, there is no canonical definition to state claims against.
-/

/-! ## A114249.P1575284988840826037

`A113981(A184877(n))+A000217(n)`
-/

namespace A114249.P1575284988840826037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113981 (A184877 n).toNat + A000217 n

end

end A114249.P1575284988840826037

/-! ## A114249.P3747277712071810934

`A376597(A002478(n))+A071660(n)`
-/

namespace A114249.P3747277712071810934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376597 (A002478 n).toNat + A071660 n

end

end A114249.P3747277712071810934

/-!
# A114250: Number of Fermat pseudoprimes to bases 2, 3, 5 and 7 less than 10^n.

The programs for A114250, there is no canonical definition to state claims against.
-/

/-! ## A114250.P7923633445829472748

`A242666(A011930(n)+1)`
-/

namespace A114250.P7923633445829472748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A242666 (A011930 n + 1).toNat

end

end A114250.P7923633445829472748

/-! ## A114250.P17392717118729721835

`A212971(A003178(2*n+1))%A212804(2*n)`
-/

namespace A114250.P17392717118729721835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A212971 (A003178 (2 * n + 1)).toNat) (A212804 (2 * n))

end

end A114250.P17392717118729721835

/-!
# A114251: a(n) = C(3+2*n,3+n)*C(8+2*n,0+n).

The programs for A114251, the canonical program `A114251.P4531183285810892198` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114251 has offset 0).

The definition of A114251 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(3+2*n, 3+n)*C(8+2*n, 0+n)` (program `A114251.P4531183285810892198`, by `A114251.P4531183285810892198.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114251.P17428548890016255317

`C(3+2*n, 3+n)*C(8+2*n, n)`
-/

namespace A114251.P17428548890016255317
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (3 + 2 * n) (3 + n) * Nat.choose (8 + 2 * n) n

end

end A114251.P17428548890016255317

namespace A114251

/-- `C(3+2*n, 3+n)*C(8+2*n, n)` -/
def P17428548890016255317.Spec : Prop :=
  ∀ n, (P17428548890016255317.a n : ℤ) = A114251 n

/-- Found by the tactic `unfold_ring`. -/
theorem P17428548890016255317.correct : P17428548890016255317.Spec := by
  intro n
  simp only [A114251, Nat.add_sub_cancel, A114251.P17428548890016255317.a, A114251.P4531183285810892198.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A114251

/-! ## A114251.P4531183285810892198

`C(3+2*n, 3+n)*C(8+2*n, 0+n)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114251

/-- `C(3+2*n, 3+n)*C(8+2*n, 0+n)` -/
def P4531183285810892198.Spec : Prop :=
  ∀ n, (P4531183285810892198.a n : ℤ) = A114251 n

theorem P4531183285810892198.correct : P4531183285810892198.Spec := by
  intro n
  simp only [A114251]

end A114251

/-! ## A114251.P16907014934193643899

`A002054(n+1)*A004310(n+4)`
-/

namespace A114251.P16907014934193643899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002054 (n + 1) * A004310 (n + 4)

end

end A114251.P16907014934193643899

namespace A114251

/-- `A002054(n+1)*A004310(n+4)` -/
def P16907014934193643899.Spec : Prop :=
  ∀ n, P16907014934193643899.a n = A114251 n

end A114251

/-! ## A114251.P5228799988173993595

`C(2*(n+4), n)*A116385(2*(n+1))`
-/

namespace A114251.P5228799988173993595
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 4)) n : ℤ) * A116385 (2 * (n + 1))

end

end A114251.P5228799988173993595

namespace A114251

/-- `C(2*(n+4), n)*A116385(2*(n+1))` -/
def P5228799988173993595.Spec : Prop :=
  ∀ n, P5228799988173993595.a n = A114251 n

end A114251

/-! ## A114251.P15217533370820483924

`C(2*(n+4), n)*A037951(2*n+3)`
-/

namespace A114251.P15217533370820483924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 4)) n : ℤ) * A037951 (2 * n + 3)

end

end A114251.P15217533370820483924

namespace A114251

/-- `C(2*(n+4), n)*A037951(2*n+3)` -/
def P15217533370820483924.Spec : Prop :=
  ∀ n, P15217533370820483924.a n = A114251 n

end A114251

/-! ## A114251.P8799639898382550987

`C(2*(n+4), n)*A037955(2*n+3)`
-/

namespace A114251.P8799639898382550987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 4)) n : ℤ) * A037955 (2 * n + 3)

end

end A114251.P8799639898382550987

namespace A114251

/-- `C(2*(n+4), n)*A037955(2*n+3)` -/
def P8799639898382550987.Spec : Prop :=
  ∀ n, P8799639898382550987.a n = A114251 n

end A114251

/-! ## A114251.P4007823968432539588

`A276666(n+2)/2*C(2*(n+4), n)`
-/

namespace A114251.P4007823968432539588
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276666 (n + 2) : ℚ) / 2 * (Nat.choose (2 * (n + 4)) n : ℚ)

end

end A114251.P4007823968432539588

namespace A114251

/-- `A276666(n+2)/2*C(2*(n+4), n)` -/
def P4007823968432539588.Spec : Prop :=
  ∀ n, P4007823968432539588.a n = (A114251 n : ℚ)

end A114251

/-! ## A114251.P14785124639597689542

`A024483(n+3)/2*C(2*(n+4), n)`
-/

namespace A114251.P14785124639597689542
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A024483 (n + 3) : ℚ) / 2 * (Nat.choose (2 * (n + 4)) n : ℚ)

end

end A114251.P14785124639597689542

namespace A114251

/-- `A024483(n+3)/2*C(2*(n+4), n)` -/
def P14785124639597689542.Spec : Prop :=
  ∀ n, P14785124639597689542.a n = (A114251 n : ℚ)

end A114251

/-! ## A114251.P16394764960156268135

`(A047182(2*n+3)+1)*C(2*(n+4), n)`
-/

namespace A114251.P16394764960156268135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A047182 (2 * n + 3) + 1) * (Nat.choose (2 * (n + 4)) n : ℤ)

end

end A114251.P16394764960156268135

namespace A114251

/-- `(A047182(2*n+3)+1)*C(2*(n+4), n)` -/
def P16394764960156268135.Spec : Prop :=
  ∀ n, P16394764960156268135.a n = A114251 n

end A114251

/-! ## A114251.P9329591243044012546

`A276666(n+2)/2*A004310(n+4)`
-/

namespace A114251.P9329591243044012546
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276666 (n + 2) : ℚ) / 2 * (A004310 (n + 4) : ℚ)

end

end A114251.P9329591243044012546

namespace A114251

/-- `A276666(n+2)/2*A004310(n+4)` -/
def P9329591243044012546.Spec : Prop :=
  ∀ n, P9329591243044012546.a n = (A114251 n : ℚ)

end A114251

/-!
# A114252: a(n) = C(4+2*n,4+n)*C(9+2*n,0+n).

The programs for A114252, the canonical program `A114252.P11422788218285711879` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114252 has offset 0).

The definition of A114252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(4+2*n, 4+n)*C(9+2*n, 0+n)` (program `A114252.P11422788218285711879`, by `A114252.P11422788218285711879.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114252.P18413801897745141662

`C(4+2*n, 4+n)*C(9+2*n, n)`
-/

namespace A114252.P18413801897745141662
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (4 + 2 * n) (4 + n) * Nat.choose (9 + 2 * n) n

end

end A114252.P18413801897745141662

namespace A114252

/-- `C(4+2*n, 4+n)*C(9+2*n, n)` -/
def P18413801897745141662.Spec : Prop :=
  ∀ n, (P18413801897745141662.a n : ℤ) = A114252 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18413801897745141662.correct : P18413801897745141662.Spec := by
  intro n
  simp only [A114252, Nat.add_sub_cancel, A114252.P18413801897745141662.a, A114252.P11422788218285711879.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A114252

/-! ## A114252.P11422788218285711879

`C(4+2*n, 4+n)*C(9+2*n, 0+n)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114252

/-- `C(4+2*n, 4+n)*C(9+2*n, 0+n)` -/
def P11422788218285711879.Spec : Prop :=
  ∀ n, (P11422788218285711879.a n : ℤ) = A114252 n

theorem P11422788218285711879.correct : P11422788218285711879.Spec := by
  intro n
  simp only [A114252]

end A114252

/-! ## A114252.P11532948527994749802

`A002694(n+2)*A030054(n+4)`
-/

namespace A114252.P11532948527994749802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002694 (n + 2) * A030054 (n + 4)

end

end A114252.P11532948527994749802

namespace A114252

/-- `A002694(n+2)*A030054(n+4)` -/
def P11532948527994749802.Spec : Prop :=
  ∀ n, P11532948527994749802.a n = A114252 n

end A114252

/-! ## A114252.P10043198864481763744

`A006659(n+1)/2*C(2*n+9, n)`
-/

namespace A114252.P10043198864481763744
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A006659 (n + 1) : ℚ) / 2 * (Nat.choose (2 * n + 9) n : ℚ)

end

end A114252.P10043198864481763744

namespace A114252

/-- `A006659(n+1)/2*C(2*n+9, n)` -/
def P10043198864481763744.Spec : Prop :=
  ∀ n, P10043198864481763744.a n = (A114252 n : ℚ)

end A114252

/-! ## A114252.P14492534750024888094

`C(2*n+9, n)*A037951(2*(n+2))`
-/

namespace A114252.P14492534750024888094
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 9) n : ℤ) * A037951 (2 * (n + 2))

end

end A114252.P14492534750024888094

namespace A114252

/-- `C(2*n+9, n)*A037951(2*(n+2))` -/
def P14492534750024888094.Spec : Prop :=
  ∀ n, P14492534750024888094.a n = A114252 n

end A114252

/-! ## A114252.P15537981221986981695

`C(2*n+9, n)*A037956(2*(n+2))`
-/

namespace A114252.P15537981221986981695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * n + 9) n : ℤ) * A037956 (2 * (n + 2))

end

end A114252.P15537981221986981695

namespace A114252

/-- `C(2*n+9, n)*A037956(2*(n+2))` -/
def P15537981221986981695.Spec : Prop :=
  ∀ n, P15537981221986981695.a n = A114252 n

end A114252

/-! ## A114252.P15267239018567169533

`(A048060(2*(n+2))+1)*C(2*n+9, n)`
-/

namespace A114252.P15267239018567169533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A048060 (2 * (n + 2)) + 1) * (Nat.choose (2 * n + 9) n : ℤ)

end

end A114252.P15267239018567169533

namespace A114252

/-- `(A048060(2*(n+2))+1)*C(2*n+9, n)` -/
def P15267239018567169533.Spec : Prop :=
  ∀ n, P15267239018567169533.a n = A114252 n

end A114252

/-! ## A114252.P6790287035148821096

`(n+2)/2*A002057(n)*C(2*n+9, n)`
-/

namespace A114252.P6790287035148821096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 2 : ℚ) / 2 * (A002057 n : ℚ) * (Nat.choose (2 * n + 9) n : ℚ)

end

end A114252.P6790287035148821096

namespace A114252

/-- `(n+2)/2*A002057(n)*C(2*n+9, n)` -/
def P6790287035148821096.Spec : Prop :=
  ∀ n, P6790287035148821096.a n = (A114252 n : ℚ)

end A114252

/-! ## A114252.P12982328520665241657

`A030054(n+4)*A037951(2*(n+2))`
-/

namespace A114252.P12982328520665241657
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030054 (n + 4) * A037951 (2 * (n + 2))

end

end A114252.P12982328520665241657

namespace A114252

/-- `A030054(n+4)*A037951(2*(n+2))` -/
def P12982328520665241657.Spec : Prop :=
  ∀ n, P12982328520665241657.a n = A114252 n

end A114252

/-! ## A114252.P7791284301266688521

`A030054(n+4)*A037956(2*(n+2))`
-/

namespace A114252.P7791284301266688521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030054 (n + 4) * A037956 (2 * (n + 2))

end

end A114252.P7791284301266688521

namespace A114252

/-- `A030054(n+4)*A037956(2*(n+2))` -/
def P7791284301266688521.Spec : Prop :=
  ∀ n, P7791284301266688521.a n = A114252 n

end A114252

/-!
# A114253: a(n) = C(5+2*n,5+n)*C(10+2*n,0+n).

The programs for A114253, the canonical program `A114253.P416875679892151618` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114253 has offset 0).

The definition of A114253 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `C(5+2*n, 5+n)*C(10+2*n, 0+n)` (program `A114253.P416875679892151618`, by `A114253.P416875679892151618.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114253.P1381064065722960677

`C(2*n+5, n+5)*C(2*n+10, n)`
-/

namespace A114253.P1381064065722960677
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (2 * n + 5) (n + 5) * Nat.choose (2 * n + 10) n

end

end A114253.P1381064065722960677

namespace A114253

/-- `C(2*n+5, n+5)*C(2*n+10, n)` -/
def P1381064065722960677.Spec : Prop :=
  ∀ n, (P1381064065722960677.a n : ℤ) = A114253 n

/-- Found by the tactic `unfold_ring`. -/
theorem P1381064065722960677.correct : P1381064065722960677.Spec := by
  intro n
  simp only [A114253, Nat.add_sub_cancel, A114253.P1381064065722960677.a, A114253.P416875679892151618.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A114253

/-! ## A114253.P416875679892151618

`C(5+2*n, 5+n)*C(10+2*n, 0+n)`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114253

/-- `C(5+2*n, 5+n)*C(10+2*n, 0+n)` -/
def P416875679892151618.Spec : Prop :=
  ∀ n, (P416875679892151618.a n : ℤ) = A114253 n

theorem P416875679892151618.correct : P416875679892151618.Spec := by
  intro n
  simp only [A114253]

end A114253

/-! ## A114253.P5557094872151062663

`A003516(n+2)*A004311(n+5)`
-/

namespace A114253.P5557094872151062663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003516 (n + 2) * A004311 (n + 5)

end

end A114253.P5557094872151062663

namespace A114253

/-- `A003516(n+2)*A004311(n+5)` -/
def P5557094872151062663.Spec : Prop :=
  ∀ n, P5557094872151062663.a n = A114253 n

end A114253

/-! ## A114253.P14106693374988995666

`C(2*(n+5), n)*A037953(2*n+5)`
-/

namespace A114253.P14106693374988995666
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose (2 * (n + 5)) n : ℤ) * A037953 (2 * n + 5)

end

end A114253.P14106693374988995666

namespace A114253

/-- `C(2*(n+5), n)*A037953(2*n+5)` -/
def P14106693374988995666.Spec : Prop :=
  ∀ n, P14106693374988995666.a n = A114253 n

end A114253

/-! ## A114253.P5977746194329038609

`A002058(n+5)/2*C(2*(n+5), n)`
-/

namespace A114253.P5977746194329038609
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002058 (n + 5) : ℚ) / 2 * (Nat.choose (2 * (n + 5)) n : ℚ)

end

end A114253.P5977746194329038609

namespace A114253

/-- `A002058(n+5)/2*C(2*(n+5), n)` -/
def P5977746194329038609.Spec : Prop :=
  ∀ n, P5977746194329038609.a n = (A114253 n : ℚ)

end A114253

/-! ## A114253.P2957404349584581022

`A004311(n+5)*A037953(2*n+5)`
-/

namespace A114253.P2957404349584581022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004311 (n + 5) * A037953 (2 * n + 5)

end

end A114253.P2957404349584581022

namespace A114253

/-- `A004311(n+5)*A037953(2*n+5)` -/
def P2957404349584581022.Spec : Prop :=
  ∀ n, P2957404349584581022.a n = A114253 n

end A114253

/-! ## A114253.P6021459735462655031

`A004311(n+5)*A037956(2*n+5)`
-/

namespace A114253.P6021459735462655031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004311 (n + 5) * A037956 (2 * n + 5)

end

end A114253.P6021459735462655031

namespace A114253

/-- `A004311(n+5)*A037956(2*n+5)` -/
def P6021459735462655031.Spec : Prop :=
  ∀ n, P6021459735462655031.a n = A114253 n

end A114253

/-! ## A114253.P12435257727849963129

`A003516(n+2)*A034870((n+5)²+n)`
-/

namespace A114253.P12435257727849963129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003516 (n + 2) * A034870 ((n + 5) ^ 2 + n)

end

end A114253.P12435257727849963129

namespace A114253

/-- `A003516(n+2)*A034870((n+5)²+n)` -/
def P12435257727849963129.Spec : Prop :=
  ∀ n, P12435257727849963129.a n = A114253 n

end A114253

/-! ## A114253.P10366110463092319150

`A003516(n+2)*A062344(A055999(n+3))`
-/

namespace A114253.P10366110463092319150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003516 (n + 2) * A062344 (A055999 (n + 3)).toNat

end

end A114253.P10366110463092319150

namespace A114253

/-- `A003516(n+2)*A062344(A055999(n+3))` -/
def P10366110463092319150.Spec : Prop :=
  ∀ n, P10366110463092319150.a n = A114253 n

end A114253

/-! ## A114253.P14289979430344455422

`(A004310(n+5)-A001392(n+5))*A003516(n+2)`
-/

namespace A114253.P14289979430344455422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A004310 (n + 5) - A001392 (n + 5)) * A003516 (n + 2)

end

end A114253.P14289979430344455422

namespace A114253

/-- `(A004310(n+5)-A001392(n+5))*A003516(n+2)` -/
def P14289979430344455422.Spec : Prop :=
  ∀ n, P14289979430344455422.a n = A114253 n

end A114253

/-!
# A114254: Sum of all terms on the two principal diagonals of a 2n+1 X 2n+1 square spiral.

The programs for A114254, the canonical program `A114254.P5585742149795723038` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114254 has offset 0).

The definition of A114254 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114254.P17501978448025461029

`1+10*n²+(16*n^3+26*n)/3`
-/

namespace A114254.P17501978448025461029
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 + 10 * n ^ 2 : ℚ) + (16 * n ^ 3 + 26 * n : ℚ) / 3

end

end A114254.P17501978448025461029

namespace A114254

/-- `1+10*n²+(16*n^3+26*n)/3` -/
def P17501978448025461029.Spec : Prop :=
  ∀ n, P17501978448025461029.a n = (A114254 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P17501978448025461029.correct : P17501978448025461029.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114254, Nat.add_sub_cancel, A114254.P17501978448025461029.a, A114254.P5585742149795723038.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A114254

/-! ## A114254.P5585742149795723038

`ogf((1+15x-104x^2+256x^3-318x^4+214x^5-80x^6+24x^7-11x^8+3x^9)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114254

/-- `ogf((1+15x-104x^2+256x^3-318x^4+214x^5-80x^6+24x^7-11x^8+3x^9)/(1-10x+45x^2-120x^3+210x^4-252x^5+210x^6-120x^7+45x^8-10x^9+x^10))` -/
def P5585742149795723038.Spec : Prop :=
  ∀ n, P5585742149795723038.a n = A114254 n

theorem P5585742149795723038.correct : P5585742149795723038.Spec := by
  intro n
  simp only [A114254]

end A114254

/-! ## A114254.P7065827730772551797

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=25, a(2)=101, a(3)=261`
-/

namespace A114254.P7065827730772551797
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 25, 101, 261] fun n a =>
  4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

end

end A114254.P7065827730772551797

namespace A114254

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P7065827730772551797.Spec : Prop :=
  ∀ n, P7065827730772551797.a n = A114254 n

/-- Found by the tactic `generating_function`. -/
theorem P7065827730772551797.correct : P7065827730772551797.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114254, Nat.add_sub_cancel, A114254.P7065827730772551797.a, A114254.P5585742149795723038.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 10 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 10) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show m + 4 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 4 = m + 5 by omega, show m + 5 < m + 9 by omega, show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 10) _ _ (by simp)]
        simp only [show m + 10 - 1 = m + 9 by omega, show m + 9 < m + 10 by omega, show m + 10 - 2 = m + 8 by omega, show m + 8 < m + 10 by omega, show m + 10 - 3 = m + 7 by omega, show m + 7 < m + 10 by omega, show m + 10 - 4 = m + 6 by omega, show m + 6 < m + 10 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega, show m + 10 - 10 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A114254

/-! ## A114254.P12652950729275743800

`∑[(2*n+2*n+1)²]-C(2*n, 2)`
-/

namespace A114254.P12652950729275743800
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (2 * n + (2 * n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - (Nat.choose (2 * n) 2 : ℤ)

end

end A114254.P12652950729275743800

namespace A114254

/-- `∑[(2*n+2*n+1)²]-C(2*n, 2)` -/
def P12652950729275743800.Spec : Prop :=
  ∀ n, P12652950729275743800.a n = A114254 n

end A114254

/-! ## A114254.P791293203457867210

`A325958(n)+a(n-1)` with `a(0)=1`
-/

namespace A114254.P791293203457867210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A325958 n + a (n - 1)

end

end A114254.P791293203457867210

namespace A114254

/-- `A325958(n)+a(n-1)` -/
def P791293203457867210.Spec : Prop :=
  ∀ n, P791293203457867210.a n = A114254 n

end A114254

/-! ## A114254.P1244620291110377221

`Δ[(n-1)*A001845(n)]`
-/

namespace A114254.P1244620291110377221
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * A001845 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114254.P1244620291110377221

namespace A114254

/-- `Δ[(n-1)*A001845(n)]` -/
def P1244620291110377221.Spec : Prop :=
  ∀ n, P1244620291110377221.a n = A114254 n

end A114254

/-! ## A114254.P18059706570658988491

`Δ[(n-1)*∑[∑[A086570(n)]]]`
-/

namespace A114254.P18059706570658988491
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086570 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114254.P18059706570658988491

namespace A114254

/-- `Δ[(n-1)*∑[∑[A086570(n)]]]` -/
def P18059706570658988491.Spec : Prop :=
  ∀ n, P18059706570658988491.a n = A114254 n

end A114254

/-! ## A114254.P13490027592348694143

`Δ[A001845(n)*A023443(n)]`
-/

namespace A114254.P13490027592348694143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001845 n * A023443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114254.P13490027592348694143

namespace A114254

/-- `Δ[A001845(n)*A023443(n)]` -/
def P13490027592348694143.Spec : Prop :=
  ∀ n, P13490027592348694143.a n = A114254 n

end A114254

/-! ## A114254.P14834087114071147623

`A137930(Δ[n²])`
-/

namespace A114254.P14834087114071147623
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137930 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A114254.P14834087114071147623

namespace A114254

/-- `A137930(Δ[n²])` -/
def P14834087114071147623.Spec : Prop :=
  ∀ n, P14834087114071147623.a n = A114254 n

end A114254

/-! ## A114254.P10233604870817562907

`record[A137930(n)^(n%2)]`
-/

namespace A114254.P10233604870817562907
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137930 n ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114254.P10233604870817562907

namespace A114254

/-- `record[A137930(n)^(n%2)]` -/
def P10233604870817562907.Spec : Prop :=
  ∀ n, P10233604870817562907.a n = A114254 n

end A114254

/-! ## A114254.P3338443413725790215

`∑[A103517(2*n)²-12*n]`
-/

namespace A114254.P3338443413725790215
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103517 (2 * n) ^ 2 - (12 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114254.P3338443413725790215

namespace A114254

/-- `∑[A103517(2*n)²-12*n]` -/
def P3338443413725790215.Spec : Prop :=
  ∀ n, P3338443413725790215.a n = A114254 n

end A114254

/-! ## A114254.P562928011927232412

`record[A137930(A014681(n)+1)]`
-/

namespace A114254.P562928011927232412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137930 (A014681 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114254.P562928011927232412

namespace A114254

/-- `record[A137930(A014681(n)+1)]` -/
def P562928011927232412.Spec : Prop :=
  ∀ n, P562928011927232412.a n = A114254 n

end A114254

/-! ## A114254.P9324658174149704895

`record[A137930(A033999(n)+n)]`
-/

namespace A114254.P9324658174149704895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137930 (A033999 n + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114254.P9324658174149704895

namespace A114254

/-- `record[A137930(A033999(n)+n)]` -/
def P9324658174149704895.Spec : Prop :=
  ∀ n, P9324658174149704895.a n = A114254 n

end A114254

/-!
# A114255: Numbers that are nontrivial (3 digits or more) palindromes when expressed in some base 2 or greater.

The programs for A114255, there is no canonical definition to state claims against.
-/

/-! ## A114255.P3824861726229610953

`lt[0, A100563(n+1)]+1`
-/

namespace A114255.P3824861726229610953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100563 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A114255.P3824861726229610953

/-! ## A114255.P4748171078999355338

`comp[A123586(1+n)-1]+1`
-/

namespace A114255.P4748171078999355338
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123586 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A114255.P4748171078999355338

/-! ## A114255.P18158511196056888372

`comp[lt[n, A016026(n+1)²]]+1`
-/

namespace A114255.P18158511196056888372
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016026 (n + 1) ^ 2

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) < f3 j) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + 1

end

end A114255.P18158511196056888372

/-! ## A114255.P4684108545960261768

`lt[0, A100563(A028310(n))]`
-/

namespace A114255.P4684108545960261768
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100563 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A114255.P4684108545960261768

/-! ## A114255.P6207753590248914385

`A020725(lt[0, A100563(n+1)])`
-/

namespace A114255.P6207753590248914385
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100563 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n)

end

end A114255.P6207753590248914385

/-! ## A114255.P17401166807392574949

`lt[0, A100563(A233583(n+1))]`
-/

namespace A114255.P17401166807392574949
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100563 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A114255.P17401166807392574949

/-! ## A114255.P17768412256168318735

`lt[0, A100563(A000007(n)+n)]`
-/

namespace A114255.P17768412256168318735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100563 (A000007 n + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A114255.P17768412256168318735

/-! ## A114255.P1494372322746624733

`lt[0, A100563(xor(n, A000007(n)))]`
-/

namespace A114255.P1494372322746624733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100563 (Int.xor (n : ℤ) (A000007 n)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A114255.P1494372322746624733

/-! ## A114255.P1617671656383229772

`eq[char[A123586(n+1)], char[A187612(n+3)]]`
-/

namespace A114255.P1617671656383229772
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123586 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187612 (n + 3)

open Classical in
def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f4 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f3 j) n

end

end A114255.P1617671656383229772

/-! ## A114255.P17161416233248240407

`lt[A033831(A028310(n)), A135551(n)]`
-/

namespace A114255.P17161416233248240407
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033831 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135551 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A114255.P17161416233248240407

/-!
# A114256: Prime numbers in A014285.

The programs for A114256, there is no canonical definition to state claims against.
-/

/-! ## A114256.P10786335547248522391

`A014285(A114257(1+n))`
-/

namespace A114256.P10786335547248522391
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014285 (A114257 (1 + n)).toNat

end

end A114256.P10786335547248522391

/-! ## A114256.P8894930305421014953

`A306834(A114257(1+n))+A000007(n)`
-/

namespace A114256.P8894930305421014953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306834 (A114257 (1 + n)).toNat + A000007 n

end

end A114256.P8894930305421014953

/-! ## A114256.P15953776888862635710

`A306834(A114257(n+1))+C(A091226(n), n)`
-/

namespace A114256.P15953776888862635710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306834 (A114257 (n + 1)).toNat + (Nat.choose (A091226 n).toNat n : ℤ)

end

end A114256.P15953776888862635710

/-! ## A114256.P16796890871325171150

`A014963(4*n+2)*A306834(A114257(n+1))`
-/

namespace A114256.P16796890871325171150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (4 * n + 2) * A306834 (A114257 (n + 1)).toNat

end

end A114256.P16796890871325171150

/-! ## A114256.P1591260668302387856

`gcd(2, A000040(n+1))*A306834(A114257(n+1))`
-/

namespace A114256.P1591260668302387856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd 2 (A000040 (n + 1)) : ℤ) * A306834 (A114257 (n + 1)).toNat

end

end A114256.P1591260668302387856

/-! ## A114256.P15162587958510549560

`gcd(n, A051077(n+1))*A306834(A114257(n+1))`
-/

namespace A114256.P15162587958510549560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.gcd (n : ℤ) (A051077 (n + 1)) : ℤ) * A306834 (A114257 (n + 1)).toNat

end

end A114256.P15162587958510549560

/-! ## A114256.P8364904233706203521

`A306834(A114257(n+1))+C(A237291(n+1), n)`
-/

namespace A114256.P8364904233706203521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306834 (A114257 (n + 1)).toNat + (Nat.choose (A237291 (n + 1)).toNat n : ℤ)

end

end A114256.P8364904233706203521

/-! ## A114256.P10847232859823854473

`A000032(ceil(n/(n+1)))*A306834(A114257(n+1))`
-/

namespace A114256.P10847232859823854473
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000032 ⌈(n : ℚ) / (n + 1 : ℚ)⌉.toNat * A306834 (A114257 (n + 1)).toNat

end

end A114256.P10847232859823854473

/-!
# A114260: Numbers k such that the 4th power of k contains exactly 4 copies of each digit of k.

The programs for A114260, there is no canonical definition to state claims against.
-/

/-! ## A114260.P83955866069230271

`A365144(1+n)`
-/

namespace A114260.P83955866069230271
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A365144 (1 + n)

end

end A114260.P83955866069230271

/-!
# A114262: p is the smallest prime that is greater than prime(n) such that prime(n)+2*p is a prime.

The programs for A114262, there is no canonical definition to state claims against.
-/

/-! ## A114262.P6313881251659036790

`(A287615(n+2)-A000040(n+2))/2`
-/

namespace A114262.P6313881251659036790
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A287615 (n + 2) - A000040 (n + 2) : ℚ) / 2

end

end A114262.P6313881251659036790

/-! ## A114262.P16126605459218548468

`A065091(A114263(n+2)+1+n)`
-/

namespace A114262.P16126605459218548468
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A114263 (n + 2) + 1 + (n : ℤ)).toNat

end

end A114262.P16126605459218548468

/-! ## A114262.P1492002017505676315

`A000040(A114263(2+n)+2+n)`
-/

namespace A114262.P1492002017505676315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (A114263 (2 + n) + 2 + (n : ℤ)).toNat

end

end A114262.P1492002017505676315

/-! ## A114262.P17177968734449203302

`A008578(A114263(n+2)+n+3)`
-/

namespace A114262.P17177968734449203302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A114263 (n + 2) + (n + 3 : ℤ)).toNat

end

end A114262.P17177968734449203302

/-! ## A114262.P6113288162165427485

`A040976(A114263(n+2)+2+n)+2`
-/

namespace A114262.P6113288162165427485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040976 (A114263 (n + 2) + 2 + (n : ℤ)).toNat + 2

end

end A114262.P6113288162165427485

/-! ## A114262.P3461462953568836234

`A006530(A287615(n+2)-A000040(n+2))`
-/

namespace A114262.P3461462953568836234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A287615 (n + 2) - A000040 (n + 2)).toNat

end

end A114262.P3461462953568836234

/-!
# A114263: Smallest number m such that prime(n) + 2*prime(n+m) is a prime.

The programs for A114263, there is no canonical definition to state claims against.
-/

/-! ## A114263.P15773513047750035497

`A000720(A114262(2+n))-(n+2)`
-/

namespace A114263.P15773513047750035497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A114262 (2 + n)).toNat - (n + 2 : ℤ)

end

end A114263.P15773513047750035497

/-! ## A114263.P2379288962915349505

`A000720(A114262(n+2))%A020725(n+1)`
-/

namespace A114263.P2379288962915349505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000720 (A114262 (n + 2)).toNat) (A020725 (n + 1))

end

end A114263.P2379288962915349505

/-! ## A114263.P12237468873476600011

`A084360(A114262(2+n))-n`
-/

namespace A114263.P12237468873476600011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084360 (A114262 (2 + n)).toNat - (n : ℤ)

end

end A114263.P12237468873476600011

/-! ## A114263.P1853741131022726507

`A058933(A114262(n+2))-A058933(A065091(n+1))`
-/

namespace A114263.P1853741131022726507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A114262 (n + 2)).toNat - A058933 (A065091 (n + 1)).toNat

end

end A114263.P1853741131022726507

/-! ## A114263.P414042050760190705

`A082460(A114262(n+2))+A001478(n+1)`
-/

namespace A114263.P414042050760190705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082460 (A114262 (n + 2)).toNat + A001478 (n + 1)

end

end A114263.P414042050760190705

/-! ## A114263.P15653210351344663038

`A082460(A114262(n+2))-A061395(A100484(n+1))`
-/

namespace A114263.P15653210351344663038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082460 (A114262 (n + 2)).toNat - A061395 (A100484 (n + 1)).toNat

end

end A114263.P15653210351344663038

/-!
# A114264: n(k) is the minimum number that require at least k to make Prime[n]+2*Prime[n+k] a prime.

The programs for A114264, there is no canonical definition to state claims against.
-/

/-! ## A114264.P14343392400987838391

`fo[A114263(n+2)-1]+2`
-/

namespace A114264.P14343392400987838391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114263 (n + 2) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 2

end

end A114264.P14343392400987838391

/-!
# A114265: Smallest prime p greater than prime(n) such that 2*prime(n) + p is a prime.

The programs for A114265, there is no canonical definition to state claims against.
-/

/-! ## A114265.P6157934146544704104

`A065091(A114266(1+n)+n)`
-/

namespace A114265.P6157934146544704104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (A114266 (1 + n) + (n : ℤ)).toNat

end

end A114265.P6157934146544704104

/-! ## A114265.P13729015968903304394

`A000040(1+A114266(n+1)+n)`
-/

namespace A114265.P13729015968903304394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (1 + (A114266 (n + 1) + (n : ℤ))).toNat

end

end A114265.P13729015968903304394

/-! ## A114265.P4636228785102562774

`A006005(A114266(n+1)+1+n)`
-/

namespace A114265.P4636228785102562774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (A114266 (n + 1) + 1 + (n : ℤ)).toNat

end

end A114265.P4636228785102562774

/-! ## A114265.P7882544667468604163

`A008578(A114266(n+1)+2+n)`
-/

namespace A114265.P7882544667468604163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (A114266 (n + 1) + 2 + (n : ℤ)).toNat

end

end A114265.P7882544667468604163

/-! ## A114265.P11104471309642750930

`abs(A073579(A114266(n+1)+n+1))`
-/

namespace A114265.P11104471309642750930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A073579 (A114266 (n + 1) + (n : ℤ) + 1).toNat|

end

end A114265.P11104471309642750930

/-! ## A114265.P37485454825422075

`A088046(n+1)-record[A096014(n+1)]`
-/

namespace A114265.P37485454825422075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096014 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088046 (n + 1) - f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114265.P37485454825422075

/-! ## A114265.P16916130915649406578

`A088046(n+1)-lcm(2, A000040(n+1))`
-/

namespace A114265.P16916130915649406578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088046 (n + 1) - (Int.lcm 2 (A000040 (n + 1)) : ℤ)

end

end A114265.P16916130915649406578

/-!
# A114266: a(n) is the minimal number m that makes 2*prime(n)+prime(n+m) a prime.

The programs for A114266, there is no canonical definition to state claims against.
-/

/-! ## A114266.P8146717139400603431

`A000720(A114265(n+1))-(n+1)`
-/

namespace A114266.P8146717139400603431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A114265 (n + 1)).toNat - (n + 1 : ℤ)

end

end A114266.P8146717139400603431

/-! ## A114266.P16754529168147302442

`A066328(A114265(n-log2(1/2)))-(n+1)`
-/

namespace A114266.P16754529168147302442
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066328 (A114265 (SequenceMachineLib.roundAway ((n : ℝ) - Real.logb 2 ((1 : ℚ) / 2 : ℝ))).toNat).toNat - (n + 1 : ℤ)

end

end A114266.P16754529168147302442

/-! ## A114266.P7433331015318004156

`A058933(A114265(n+1))+A001478(n+1)`
-/

namespace A114266.P7433331015318004156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A114265 (n + 1)).toNat + A001478 (n + 1)

end

end A114266.P7433331015318004156

/-! ## A114266.P6592095359897229481

`A058933(A114265(n+1))-A028310(n+1)`
-/

namespace A114266.P6592095359897229481
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A114265 (n + 1)).toNat - A028310 (n + 1)

end

end A114266.P6592095359897229481

/-! ## A114266.P13496277484490711440

`A058933(A114265(n+1))-A080513(2*n)`
-/

namespace A114266.P13496277484490711440
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A114265 (n + 1)).toNat - A080513 (2 * n)

end

end A114266.P13496277484490711440

/-! ## A114266.P14115530796611715801

`A058933(A114265(n+1))-A038722(A038722(n+1))`
-/

namespace A114266.P14115530796611715801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058933 (A114265 (n + 1)).toNat - A038722 (A038722 (n + 1)).toNat

end

end A114266.P14115530796611715801

/-! ## A114266.P13347631474758184165

`A082460(A114265(n+1))-n`
-/

namespace A114266.P13347631474758184165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082460 (A114265 (n + 1)).toNat - (n : ℤ)

end

end A114266.P13347631474758184165

/-! ## A114266.P3306479220316418418

`A003963(A114265(n+1))-A008619(Δ[n²])`
-/

namespace A114266.P3306479220316418418
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003963 (A114265 (n + 1)).toNat - A008619 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A114266.P3306479220316418418

/-!
# A114267: a(n) = smallest k such that A114266(k) = n.

The programs for A114267, there is no canonical definition to state claims against.
-/

/-! ## A114267.P9165106670959376585

`fo[A114266(n+1)-1]+1`
-/

namespace A114267.P9165106670959376585
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114266 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A114267.P9165106670959376585

/-!
# A114269: Numbers k such that k^2 + 6 is prime.

The programs for A114269, there is no canonical definition to state claims against.
-/

/-! ## A114269.P15408944869459983732

`sqrt(A056909(1+n)-6)`
-/

namespace A114269.P15408944869459983732
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A056909 (1 + n) - 6 : ℝ)

end

end A114269.P15408944869459983732

/-! ## A114269.P4465014208540862783

`(A056909(n+1)-6)^(1/2)`
-/

namespace A114269.P4465014208540862783
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A056909 (n + 1) - 6 : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A114269.P4465014208540862783

/-! ## A114269.P16310121776615903316

`A000265(floor(sqrt(A056909(1+n))))`
-/

namespace A114269.P16310121776615903316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (Int.sqrt (A056909 (1 + n))).toNat

end

end A114269.P16310121776615903316

/-! ## A114269.P3286310846807714548

`A093178(floor(sqrt(A056909(n+1))))`
-/

namespace A114269.P3286310846807714548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093178 (Int.sqrt (A056909 (n + 1))).toNat

end

end A114269.P3286310846807714548

/-! ## A114269.P14475744785920836772

`A026741(floor(sqrt(A056909(n+1))))`
-/

namespace A114269.P14475744785920836772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (Int.sqrt (A056909 (n + 1))).toNat

end

end A114269.P14475744785920836772

/-! ## A114269.P6808656970638921670

`A051724(floor(sqrt(A056909(n+1))))`
-/

namespace A114269.P6808656970638921670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051724 (Int.sqrt (A056909 (n + 1))).toNat

end

end A114269.P6808656970638921670

/-! ## A114269.P7951870655027994139

`A267458(ceil(sqrt(A056909(n+1))))`
-/

namespace A114269.P7951870655027994139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267458 ⌈Real.sqrt (A056909 (n + 1) : ℝ)⌉.toNat

end

end A114269.P7951870655027994139

/-! ## A114269.P3398626595652273596

`sqrt(p?[n²+6]-6)`
-/

namespace A114269.P3398626595652273596
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 6

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 6 : ℝ)

end

end A114269.P3398626595652273596

/-! ## A114269.P15255723941587308062

`sqrt(xor(6, p?[n²+6]))`
-/

namespace A114269.P15255723941587308062
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 6

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (Nat.xor 6 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)) : ℝ)

end

end A114269.P15255723941587308062

/-!
# A114270: Numbers k such that k^2 + 7 is prime.

The programs for A114270, there is no canonical definition to state claims against.
-/

/-! ## A114270.P14138233963814304787

`sqrt(A079138(1+n)-7)`
-/

namespace A114270.P14138233963814304787
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A079138 (1 + n) - 7 : ℝ)

end

end A114270.P14138233963814304787

/-! ## A114270.P10686429829131841197

`sqrt(p?[n²+7]-7)`
-/

namespace A114270.P10686429829131841197
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 7

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 7 : ℝ)

end

end A114270.P10686429829131841197

/-! ## A114270.P14871892903790107705

`lt[∏{e}[n²+7, #+1], 3]`
-/

namespace A114270.P14871892903790107705
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A114270.P14871892903790107705

/-! ## A114270.P3136770170353754793

`(p?[n²+7]-7)^(1/2)`
-/

namespace A114270.P3136770170353754793
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 7

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 7 : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A114270.P3136770170353754793

/-! ## A114270.P654676969392620590

`round(sqrt(p?[n*4*n+7]-7))`
-/

namespace A114270.P654676969392620590
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (4 * n) + 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 7 : ℝ))

end

end A114270.P654676969392620590

/-! ## A114270.P14689576811819747566

`record[A002344(n+1)/A002345(n+1)]`
-/

namespace A114270.P14689576811819747566
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002344 (n + 1) : ℚ) / (A002345 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114270.P14689576811819747566

/-! ## A114270.P661874290048342379

`eq[1, A001222(n²+7)]`
-/

namespace A114270.P661874290048342379
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n ^ 2 + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A114270.P661874290048342379

/-! ## A114270.P5114958467087069622

`eq[2, A000005(n²+7)]`
-/

namespace A114270.P5114958467087069622
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (n ^ 2 + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A114270.P5114958467087069622

/-! ## A114270.P15352252532331434505

`lt[n+1, A020639(n²+7)]`
-/

namespace A114270.P15352252532331434505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n ^ 2 + 7)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A114270.P15352252532331434505

/-! ## A114270.P16996528019248952037

`lt[A001222(n*(abs(1-n)+1)+7), 2]`
-/

namespace A114270.P16996528019248952037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 ((n : ℤ) * (|1 - (n : ℤ)| + 1) + 7).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A114270.P16996528019248952037

/-!
# A114271: Numbers k such that k^2 + 8 is prime.

The programs for A114271, there is no canonical definition to state claims against.
-/

/-! ## A114271.P15156404970926532734

`sqrt(A138338(1+n)-8)`
-/

namespace A114271.P15156404970926532734
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A138338 (1 + n) - 8 : ℝ)

end

end A114271.P15156404970926532734

/-! ## A114271.P8583444285951567848

`A029579(floor(sqrt(A138338(1+n))))`
-/

namespace A114271.P8583444285951567848
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (Int.sqrt (A138338 (1 + n))).toNat

end

end A114271.P8583444285951567848

/-! ## A114271.P6712357109938034368

`A267458(ceil(sqrt(A138338(n+1))))`
-/

namespace A114271.P6712357109938034368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267458 ⌈Real.sqrt (A138338 (n + 1) : ℝ)⌉.toNat

end

end A114271.P6712357109938034368

/-! ## A114271.P14276619207704384250

`sqrt(p?[n²+8]-8)`
-/

namespace A114271.P14276619207704384250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 8

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 8 : ℝ)

end

end A114271.P14276619207704384250

/-! ## A114271.P1127466020212588603

`root(p?[n²+8]-8, 2)`
-/

namespace A114271.P1127466020212588603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 8

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 8 : ℝ) ^ (1 / (2 : ℝ))

end

end A114271.P1127466020212588603

/-! ## A114271.P17822309123150500975

`(p?[n²+8]-8)^(1/2)`
-/

namespace A114271.P17822309123150500975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 8

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 8 : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A114271.P17822309123150500975

/-!
# A114272: Numbers k such that k^2 + 9 is prime.

The programs for A114272, there is no canonical definition to state claims against.
-/

/-! ## A114272.P14406799288235203678

`2*A002970(n+1)`
-/

namespace A114272.P14406799288235203678
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002970 (n + 1)

end

end A114272.P14406799288235203678

/-! ## A114272.P15898648131347874880

`sqrt(A138353(n+1)-9)`
-/

namespace A114272.P15898648131347874880
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A138353 (n + 1) - 9 : ℝ)

end

end A114272.P15898648131347874880

/-! ## A114272.P430692330965380286

`A002970(n+1)+A002970(1+n)`
-/

namespace A114272.P430692330965380286
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002970 (n + 1) + A002970 (1 + n)

end

end A114272.P430692330965380286

/-! ## A114272.P55046730631662879

`A004277(A002970(n+1))`
-/

namespace A114272.P55046730631662879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A002970 (n + 1)).toNat

end

end A114272.P55046730631662879

/-! ## A114272.P11971929824825379319

`A005843(A002970(1+n))`
-/

namespace A114272.P11971929824825379319
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A002970 (1 + n)).toNat

end

end A114272.P11971929824825379319

/-!
# A114273: Numbers k such that k^2 + 10 is prime.

The programs for A114273, there is no canonical definition to state claims against.
-/

/-! ## A114273.P11381922623391968735

`sqrt(A138355(1+n)-10)`
-/

namespace A114273.P11381922623391968735
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A138355 (1 + n) - 10 : ℝ)

end

end A114273.P11381922623391968735

/-! ## A114273.P7986622154451600035

`root(A138355(n+1)-10, 2)`
-/

namespace A114273.P7986622154451600035
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A138355 (n + 1) - 10 : ℝ) ^ (1 / (2 : ℝ))

end

end A114273.P7986622154451600035

/-! ## A114273.P15206716695887539350

`sqrt(p?[n²+10]-10)`
-/

namespace A114273.P15206716695887539350
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 10

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 10 : ℝ)

end

end A114273.P15206716695887539350

/-! ## A114273.P12966661432377643133

`root(p?[n²+10]-10, 2)`
-/

namespace A114273.P12966661432377643133
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 10

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 10 : ℝ) ^ (1 / (2 : ℝ))

end

end A114273.P12966661432377643133

/-!
# A114274: Numbers k such that k^2 + 11 is prime.

The programs for A114274, there is no canonical definition to state claims against.
-/

/-! ## A114274.P3238294557497672765

`sqrt(A138362(n+1)-11)`
-/

namespace A114274.P3238294557497672765
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A138362 (n + 1) - 11 : ℝ)

end

end A114274.P3238294557497672765

/-! ## A114274.P4837847100523006944

`floor(sqrt(A138362(1+n))*A057427(n))`
-/

namespace A114274.P4837847100523006944
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt (A138362 (1 + n) : ℝ) * (A057427 n : ℝ)⌋

end

end A114274.P4837847100523006944

/-! ## A114274.P11734920503737623215

`floor(sqrt(A138362(n+1)))%A005914(n)`
-/

namespace A114274.P11734920503737623215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (Int.sqrt (A138362 (n + 1))) (A005914 n)

end

end A114274.P11734920503737623215

/-! ## A114274.P10251004884890650059

`floor(sqrt(A057428(n)²*A138362(n+1)))`
-/

namespace A114274.P10251004884890650059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A057428 n ^ 2 * A138362 (n + 1))

end

end A114274.P10251004884890650059

/-! ## A114274.P4697460888646856063

`floor(sqrt(A138362(n+1)%A138362(2*n+1)))`
-/

namespace A114274.P4697460888646856063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (Int.tmod (A138362 (n + 1)) (A138362 (2 * n + 1)))

end

end A114274.P4697460888646856063

/-! ## A114274.P4129968266205257305

`A339873(floor(sqrt(A138362(n+1))))`
-/

namespace A114274.P4129968266205257305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A339873 (Int.sqrt (A138362 (n + 1))).toNat

end

end A114274.P4129968266205257305

/-!
# A114275: Numbers k such that k^2 + 12 is prime.

The programs for A114275, there is no canonical definition to state claims against.
-/

/-! ## A114275.P10790457156416753266

`sqrt(A138368(1+n)-12)`
-/

namespace A114275.P10790457156416753266
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A138368 (1 + n) - 12 : ℝ)

end

end A114275.P10790457156416753266

/-! ## A114275.P840721650609279085

`sqrt(p?[n²+12]-12)`
-/

namespace A114275.P840721650609279085
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 12

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 12 : ℝ)

end

end A114275.P840721650609279085

/-! ## A114275.P9503084548742882173

`lt[∑{e}[n²+12, #], 2]`
-/

namespace A114275.P9503084548742882173
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 12

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f3 j) n

end

end A114275.P9503084548742882173

/-! ## A114275.P12528122605169961505

`root(p?[n²+12]-12, 2)`
-/

namespace A114275.P12528122605169961505
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 12

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 12 : ℝ) ^ (1 / (2 : ℝ))

end

end A114275.P12528122605169961505

/-! ## A114275.P17510434818774837834

`(p?[n²+12]-12)^(1/2)`
-/

namespace A114275.P17510434818774837834
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 12

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) - 12 : ℝ) ^ ((1 : ℚ) / 2 : ℝ)

end

end A114275.P17510434818774837834

/-!
# A114276: Triangle read by rows: T(n,k) is the number of Dyck paths of semilength n having length of second ascent equal to k (0<=k<=n-1).

The programs for A114276, there is no canonical definition to state claims against.
-/

/-! ## A114276.P17695507764138610986

`A091491(comp[∑[n]+1])`
-/

namespace A114276.P17695507764138610986
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091491 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n)

end

end A114276.P17695507764138610986

/-! ## A114276.P2535083221314037280

`Δ[A071163(A023758(1+n))]`
-/

namespace A114276.P2535083221314037280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071163 (A023758 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P2535083221314037280

/-! ## A114276.P7237137610754845961

`Δ[A209643(A102363(n)-1)]`
-/

namespace A114276.P7237137610754845961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209643 (A102363 n - 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P7237137610754845961

/-! ## A114276.P7568605612134107489

`A283054(A061579(n)+char[∑[n]])`
-/

namespace A114276.P7568605612134107489
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A283054 (A061579 n + ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)).toNat

end

end A114276.P7568605612134107489

/-! ## A114276.P17563420424461627546

`A096465(A038722(A080036(n)+2))`
-/

namespace A114276.P17563420424461627546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096465 (A038722 (A080036 n + 2).toNat).toNat

end

end A114276.P17563420424461627546

/-! ## A114276.P6848129688068869018

`Δ[record[A057506(A057506(n))]]`
-/

namespace A114276.P6848129688068869018
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057506 (A057506 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P6848129688068869018

/-! ## A114276.P11274697160491845701

`Δ[record[A071662(n)]]`
-/

namespace A114276.P11274697160491845701
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071662 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P11274697160491845701

/-! ## A114276.P15705287185424040256

`Δ[record[A071665(n)]]`
-/

namespace A114276.P15705287185424040256
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071665 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P15705287185424040256

/-! ## A114276.P16138446258184086258

`Δ[record[A085161(n)]]`
-/

namespace A114276.P16138446258184086258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085161 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P16138446258184086258

/-! ## A114276.P12299411593755835698

`Δ[record[A085162(n)]]`
-/

namespace A114276.P12299411593755835698
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085162 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114276.P12299411593755835698

/-!
# A114277: Sum of the lengths of the second ascents in all Dyck paths of semilength n+2.

The programs for A114277, the canonical program `A114277.P12604113063236569068` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114277 has offset 0).

The definition of A114277 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 170 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114277.P12604113063236569068

`∑[A002057(n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A114277

/-- `∑[A002057(n)]` -/
def P12604113063236569068.Spec : Prop :=
  ∀ n, P12604113063236569068.a n = A114277 n

theorem P12604113063236569068.correct : P12604113063236569068.Spec := by
  intro n
  simp only [A114277]

end A114277

/-! ## A114277.P7206165154894369179

`record[abs(A104496(n))]`
-/

namespace A114277.P7206165154894369179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104496 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114277.P7206165154894369179

namespace A114277

/-- `record[abs(A104496(n))]` -/
def P7206165154894369179.Spec : Prop :=
  ∀ n, P7206165154894369179.a n = A114277 n

end A114277

/-! ## A114277.P8410546687861756533

`abs(A104496(3+n))`
-/

namespace A114277.P8410546687861756533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A104496 (3 + n)|

end

end A114277.P8410546687861756533

namespace A114277

/-- `abs(A104496(3+n))` -/
def P8410546687861756533.Spec : Prop :=
  ∀ n, P8410546687861756533.a n = A114277 n

end A114277

/-! ## A114277.P17012671354901149666

`∑[A099376(1+n)]`
-/

namespace A114277.P17012671354901149666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099376 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P17012671354901149666

namespace A114277

/-- `∑[A099376(1+n)]` -/
def P17012671354901149666.Spec : Prop :=
  ∀ n, P17012671354901149666.a n = A114277 n

end A114277

/-! ## A114277.P11568586959545284236

`Δ[A289449(2+n)]`
-/

namespace A114277.P11568586959545284236
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289449 (2 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114277.P11568586959545284236

namespace A114277

/-- `Δ[A289449(2+n)]` -/
def P11568586959545284236.Spec : Prop :=
  ∀ n, P11568586959545284236.a n = A114277 n

end A114277

/-! ## A114277.P4253492847055355684

`∑[record[abs(A115143(n))]]`
-/

namespace A114277.P4253492847055355684
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A115143 n|

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P4253492847055355684

namespace A114277

/-- `∑[record[abs(A115143(n))]]` -/
def P4253492847055355684.Spec : Prop :=
  ∀ n, P4253492847055355684.a n = A114277 n

end A114277

/-! ## A114277.P13234874010094918395

`A279557(n+2)-1`
-/

namespace A114277.P13234874010094918395
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279557 (n + 2) - 1

end

end A114277.P13234874010094918395

namespace A114277

/-- `A279557(n+2)-1` -/
def P13234874010094918395.Spec : Prop :=
  ∀ n, P13234874010094918395.a n = A114277 n

end A114277

/-! ## A114277.P12314678118145845709

`∑[∑[A026016(n+1)]]`
-/

namespace A114277.P12314678118145845709
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026016 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P12314678118145845709

namespace A114277

/-- `∑[∑[A026016(n+1)]]` -/
def P12314678118145845709.Spec : Prop :=
  ∀ n, P12314678118145845709.a n = A114277 n

end A114277

/-! ## A114277.P17067163368578150719

`∑[∑[A071725(n+1)]]`
-/

namespace A114277.P17067163368578150719
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071725 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P17067163368578150719

namespace A114277

/-- `∑[∑[A071725(n+1)]]` -/
def P17067163368578150719.Spec : Prop :=
  ∀ n, P17067163368578150719.a n = A114277 n

end A114277

/-! ## A114277.P12509028912894254945

`∑[∑[A026021(2*n+1)]]`
-/

namespace A114277.P12509028912894254945
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026021 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P12509028912894254945

namespace A114277

/-- `∑[∑[A026021(2*n+1)]]` -/
def P12509028912894254945.Spec : Prop :=
  ∀ n, P12509028912894254945.a n = A114277 n

end A114277

/-! ## A114277.P2571102994302642503

`a(n-1)+(n+1)*record[A000108(n+1)/(2*n+1)]` with `a(0)=1`
-/

namespace A114277.P2571102994302642503
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000108 (n + 1) : ℚ) / (2 * n + 1 : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + (n + 1 : ℚ) * f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A114277.P2571102994302642503

namespace A114277

/-- `a(n-1)+(n+1)*record[A000108(n+1)/(2*n+1)]` -/
def P2571102994302642503.Spec : Prop :=
  ∀ n, P2571102994302642503.a n = (A114277 n : ℚ)

end A114277

/-! ## A114277.P6885565237451012525

`A067324(n)-A014137(n)`
-/

namespace A114277.P6885565237451012525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067324 n - A014137 n

end

end A114277.P6885565237451012525

namespace A114277

/-- `A067324(n)-A014137(n)` -/
def P6885565237451012525.Spec : Prop :=
  ∀ n, P6885565237451012525.a n = A114277 n

end A114277

/-! ## A114277.P14440014011127962690

`A000245(n+2)-A014137(n+1)`
-/

namespace A114277.P14440014011127962690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000245 (n + 2) - A014137 (n + 1)

end

end A114277.P14440014011127962690

namespace A114277

/-- `A000245(n+2)-A014137(n+1)` -/
def P14440014011127962690.Spec : Prop :=
  ∀ n, P14440014011127962690.a n = A114277 n

end A114277

/-! ## A114277.P13282422446812097943

`A071724(n+2)-A014137(n+1)`
-/

namespace A114277.P13282422446812097943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071724 (n + 2) - A014137 (n + 1)

end

end A114277.P13282422446812097943

namespace A114277

/-- `A071724(n+2)-A014137(n+1)` -/
def P13282422446812097943.Spec : Prop :=
  ∀ n, P13282422446812097943.a n = A114277 n

end A114277

/-! ## A114277.P4727496031502139993

`A143955(n+2)+A001453(n+2)`
-/

namespace A114277.P4727496031502139993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143955 (n + 2) + A001453 (n + 2)

end

end A114277.P4727496031502139993

namespace A114277

/-- `A143955(n+2)+A001453(n+2)` -/
def P4727496031502139993.Spec : Prop :=
  ∀ n, P4727496031502139993.a n = A114277 n

end A114277

/-! ## A114277.P17293678504980953934

`A001453(n+3)-A014138(n+2)`
-/

namespace A114277.P17293678504980953934
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001453 (n + 3) - A014138 (n + 2)

end

end A114277.P17293678504980953934

namespace A114277

/-- `A001453(n+3)-A014138(n+2)` -/
def P17293678504980953934.Spec : Prop :=
  ∀ n, P17293678504980953934.a n = A114277 n

end A114277

/-! ## A114277.P5784033928441864147

`∑[A026012(n+1)-A000108(n+1)]`
-/

namespace A114277.P5784033928441864147
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 (n + 1) - A000108 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P5784033928441864147

namespace A114277

/-- `∑[A026012(n+1)-A000108(n+1)]` -/
def P5784033928441864147.Spec : Prop :=
  ∀ n, P5784033928441864147.a n = A114277 n

end A114277

/-! ## A114277.P18186283108976182122

`∑[∑[A026012(n+1)-A000245(n+1)]]`
-/

namespace A114277.P18186283108976182122
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 (n + 1) - A000245 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P18186283108976182122

namespace A114277

/-- `∑[∑[A026012(n+1)-A000245(n+1)]]` -/
def P18186283108976182122.Spec : Prop :=
  ∀ n, P18186283108976182122.a n = A114277 n

end A114277

/-! ## A114277.P2989490760927746711

`∑[∑[A026012(n+1)-A071724(n+1)]]`
-/

namespace A114277.P2989490760927746711
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026012 (n + 1) - A071724 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114277.P2989490760927746711

namespace A114277

/-- `∑[∑[A026012(n+1)-A071724(n+1)]]` -/
def P2989490760927746711.Spec : Prop :=
  ∀ n, P2989490760927746711.a n = A114277 n

end A114277

/-!
# A114278: A triangle generated by a family of Sierpinski-triangle related polynomials.

The programs for A114278, there is no canonical definition to state claims against.
-/

/-! ## A114278.P15916140877679818991

`A047679(2^A114282(n))`
-/

namespace A114278.P15916140877679818991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047679 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A114282 n : ℤ))).toNat

end

end A114278.P15916140877679818991

/-! ## A114278.P13784526447656034691

`A349664(2^A114282(n))`
-/

namespace A114278.P13784526447656034691
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349664 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A114282 n : ℤ))).toNat

end

end A114278.P13784526447656034691

/-! ## A114278.P4105269790761713309

`A110919(A364071(n))`
-/

namespace A114278.P4105269790761713309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110919 (A364071 n).toNat

end

end A114278.P4105269790761713309

/-!
# A114279: Row sums of number triangle A114278.

The programs for A114279, there is no canonical definition to state claims against.
-/

/-! ## A114279.P15062344571778361849

`A247983(or(A017898(n), A218199(n+1)))`
-/

namespace A114279.P15062344571778361849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247983 (Int.lor (A017898 n) (A218199 (n + 1))).toNat

end

end A114279.P15062344571778361849

/-! ## A114279.P3471833411989509727

`∑[A316355(A026641(n))]`
-/

namespace A114279.P3471833411989509727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316355 (A026641 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114279.P3471833411989509727

/-!
# A114282: Number triangle related to A114280.

The programs for A114282, there is no canonical definition to state claims against.
-/

/-! ## A114282.P5262751579841330129

`A034888(A114278(n)%A001153(n+1))`
-/

namespace A114282.P5262751579841330129
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034888 (Int.tmod (A114278 n) (A001153 (n + 1))).toNat

end

end A114282.P5262751579841330129

/-!
# A114283: Sequence array for binomial transform of Jacobsthal numbers A001045(n+1).

The programs for A114283, the canonical program `A114283.P6936201653354141770` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114283 has offset 0).

The definition of A114283 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114283.P6936201653354141770

`C(3, a(n-1))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=2`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114283

/-- `C(3, a(n-1))*T(n-1,k)+T(n-1,k-1)` -/
def P6936201653354141770.Spec : Prop :=
  ∀ n, (P6936201653354141770.a n : ℤ) = A114283 n

theorem P6936201653354141770.correct : P6936201653354141770.Spec := by
  intro n
  simp only [A114283]

end A114283

/-! ## A114283.P1394184876018252662

`ceil(2*3^(row(n)-col(n)-1))`
-/

namespace A114283.P1394184876018252662
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * (3 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) - 1 : ℤ)⌉

end

end A114283.P1394184876018252662

namespace A114283

/-- `ceil(2*3^(row(n)-col(n)-1))` -/
def P1394184876018252662.Spec : Prop :=
  ∀ n, P1394184876018252662.a n = A114283 n

end A114283

/-! ## A114283.P6799565859865243684

`floor(7/(2*a(n-1)))*T(n-1,k)+T(n-1,k-1)` with `a(0)=1, a(1)=2`
-/

namespace A114283.P6799565859865243684
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  ⌊7 / (2 * a (n - 1) : ℚ)⌋ * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A114283.P6799565859865243684

namespace A114283

/-- `floor(7/(2*a(n-1)))*T(n-1,k)+T(n-1,k-1)` -/
def P6799565859865243684.Spec : Prop :=
  ∀ n, P6799565859865243684.a n = A114283 n

end A114283

/-! ## A114283.P8582723022820641770

`floor(2*(3^(C(comp[∑[n]]-n, 2)-(n+1))+1)/3)`
-/

namespace A114283.P8582723022820641770
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊2 * ((3 : ℚ) ^ ((Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 : ℤ) - (n + 1 : ℤ) : ℤ) + 1) / 3⌋

end

end A114283.P8582723022820641770

namespace A114283

/-- `floor(2*(3^(C(comp[∑[n]]-n, 2)-(n+1))+1)/3)` -/
def P8582723022820641770.Spec : Prop :=
  ∀ n, P8582723022820641770.a n = A114283 n

end A114283

/-! ## A114283.P15780780951923267856

`A025192(row(n)-col(n))`
-/

namespace A114283.P15780780951923267856
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025192 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A114283.P15780780951923267856

namespace A114283

/-- `A025192(row(n)-col(n))` -/
def P15780780951923267856.Spec : Prop :=
  ∀ n, P15780780951923267856.a n = A114283 n

end A114283

/-! ## A114283.P4756952088285498936

`ceil(2/3*A140303(n))`
-/

namespace A114283.P4756952088285498936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 : ℚ) / 3 * (A140303 n : ℚ)⌉

end

end A114283.P4756952088285498936

namespace A114283

/-- `ceil(2/3*A140303(n))` -/
def P4756952088285498936.Spec : Prop :=
  ∀ n, P4756952088285498936.a n = A114283 n

end A114283

/-! ## A114283.P12141932835310949268

`A167374(n)+3*T(n-1,k)` with `a(0)=1`
-/

namespace A114283.P12141932835310949268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A167374 n + 3 * SequenceMachineLib.triUp a n

end

end A114283.P12141932835310949268

namespace A114283

/-- `A167374(n)+3*T(n-1,k)` -/
def P12141932835310949268.Spec : Prop :=
  ∀ n, P12141932835310949268.a n = A114283 n

end A114283

/-! ## A114283.P4514072519387499840

`3*T(n-1,k)-Δ[A054925(2*T(n-1,k-1))]` with `a(0)=1`
-/

namespace A114283.P4514072519387499840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A054925 (2 * SequenceMachineLib.triUpLeft f1 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * SequenceMachineLib.triUp a n - (f1 (n + 1) - f1 n)

end

end A114283.P4514072519387499840

namespace A114283

/-- `3*T(n-1,k)-Δ[A054925(2*T(n-1,k-1))]` -/
def P4514072519387499840.Spec : Prop :=
  ∀ n, P4514072519387499840.a n = A114283 n

end A114283

/-! ## A114283.P10524778603090205149

`A182522(A099375(n)-1)`
-/

namespace A114283.P10524778603090205149
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182522 (A099375 n - 1).toNat

end

end A114283.P10524778603090205149

namespace A114283

/-- `A182522(A099375(n)-1)` -/
def P10524778603090205149.Spec : Prop :=
  ∀ n, P10524778603090205149.a n = A114283 n

end A114283

/-! ## A114283.P2464543490293759013

`lcm(A114284(n), A152570(n))`
-/

namespace A114283.P2464543490293759013
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A114284 n) (A152570 n)

end

end A114283.P2464543490293759013

namespace A114283

/-- `lcm(A114284(n), A152570(n))` -/
def P2464543490293759013.Spec : Prop :=
  ∀ n, (P2464543490293759013.a n : ℤ) = A114283 n

end A114283

/-! ## A114283.P11185557844567852767

`A130321(n)/A130452(n+1)*A140303(n)`
-/

namespace A114283.P11185557844567852767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A130321 n : ℚ) / (A130452 (n + 1) : ℚ) * (A140303 n : ℚ)

end

end A114283.P11185557844567852767

namespace A114283

/-- `A130321(n)/A130452(n+1)*A140303(n)` -/
def P11185557844567852767.Spec : Prop :=
  ∀ n, P11185557844567852767.a n = (A114283 n : ℚ)

end A114283

/-! ## A114283.P10422926345811963196

`A003972(2^A025581(n))`
-/

namespace A114283.P10422926345811963196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003972 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A025581 n : ℤ))).toNat

end

end A114283.P10422926345811963196

namespace A114283

/-- `A003972(2^A025581(n))` -/
def P10422926345811963196.Spec : Prop :=
  ∀ n, P10422926345811963196.a n = A114283 n

end A114283

/-! ## A114283.P3342493810067664579

`A003968(A130321(n))`
-/

namespace A114283.P3342493810067664579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003968 (A130321 n).toNat

end

end A114283.P3342493810067664579

namespace A114283

/-- `A003968(A130321(n))` -/
def P3342493810067664579.Spec : Prop :=
  ∀ n, P3342493810067664579.a n = A114283 n

end A114283

/-! ## A114283.P5561743163535894526

`A061898(A130452(n+1))`
-/

namespace A114283.P5561743163535894526
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061898 (A130452 (n + 1)).toNat

end

end A114283.P5561743163535894526

namespace A114283

/-- `A061898(A130452(n+1))` -/
def P5561743163535894526.Spec : Prop :=
  ∀ n, P5561743163535894526.a n = A114283 n

end A114283

/-!
# A114284: Riordan array ((1-3*x)/(1-x), x).

The programs for A114284, the canonical program `A114284.P2344535506956303237` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114284 has offset 0).

The definition of A114284 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A114284.P599115616579179943

`T(n-1,k-1)-(T(n,k-1)+2)` with `a(0)=1`
-/

namespace A114284.P599115616579179943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triLeft a n + 2)

end

end A114284.P599115616579179943

namespace A114284

/-- `T(n-1,k-1)-(T(n,k-1)+2)` -/
def P599115616579179943.Spec : Prop :=
  ∀ n, P599115616579179943.a n = A114284 n

end A114284

/-! ## A114284.P3959420167332327083

`T(n-1,k-1)-T(n,k-1)-2` with `a(0)=1`
-/

namespace A114284.P3959420167332327083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triLeft a n - 2

end

end A114284.P3959420167332327083

namespace A114284

/-- `T(n-1,k-1)-T(n,k-1)-2` -/
def P3959420167332327083.Spec : Prop :=
  ∀ n, P3959420167332327083.a n = A114284 n

end A114284

/-! ## A114284.P5635389877594642132

`a(1-T(n-1,k-1))` with `a(0)=1, a(1)=-2`
-/

namespace A114284.P5635389877594642132
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n a =>
  a (1 - SequenceMachineLib.triUpLeft a n).toNat

end

end A114284.P5635389877594642132

namespace A114284

/-- `a(1-T(n-1,k-1))` -/
def P5635389877594642132.Spec : Prop :=
  ∀ n, P5635389877594642132.a n = A114284 n

end A114284

/-! ## A114284.P18176432703295682647

`Δ[comp[∑[n]]]²-3`
-/

namespace A114284.P18176432703295682647
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) ^ 2 - 3

end

end A114284.P18176432703295682647

namespace A114284

/-- `Δ[comp[∑[n]]]²-3` -/
def P18176432703295682647.Spec : Prop :=
  ∀ n, P18176432703295682647.a n = A114284 n

end A114284

/-! ## A114284.P15179944624380854430

`xor(1, Δ[row(n)]-1)`
-/

namespace A114284.P15179944624380854430
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1)

end

end A114284.P15179944624380854430

namespace A114284

/-- `xor(1, Δ[row(n)]-1)` -/
def P15179944624380854430.Spec : Prop :=
  ∀ n, P15179944624380854430.a n = A114284 n

end A114284

/-! ## A114284.P17711232105533751156

`(-2)^log2(gcd(T(n-1,k-1), 2))` with `a(0)=1`
-/

namespace A114284.P17711232105533751156
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (-2 : ℝ) ^ (Real.logb 2 (Int.gcd (SequenceMachineLib.roundAway (SequenceMachineLib.triUpLeft a n)) 2 : ℝ))

end

end A114284.P17711232105533751156

namespace A114284

/-- `(-2)^log2(gcd(T(n-1,k-1), 2))` -/
def P17711232105533751156.Spec : Prop :=
  ∀ n, P17711232105533751156.a n = (A114284 n : ℝ)

end A114284

/-! ## A114284.P11820684924122129636

`(-2)^(1-Δ[row(n)])`
-/

namespace A114284.P11820684924122129636
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-2 : ℚ) ^ (1 - ((f1 (n + 1) : ℤ) - (f1 n : ℤ)) : ℤ)

end

end A114284.P11820684924122129636

namespace A114284

/-- `(-2)^(1-Δ[row(n)])` -/
def P11820684924122129636.Spec : Prop :=
  ∀ n, P11820684924122129636.a n = (A114284 n : ℚ)

end A114284

/-! ## A114284.P11407212586308075122

`a(Δ[comp[∑[n]]])` with `a(0)=1, a(1)=-2, a(2)=1`
-/

namespace A114284.P11407212586308075122
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2, 1] fun n a =>
  a ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A114284.P11407212586308075122

namespace A114284

/-- `a(Δ[comp[∑[n]]])` -/
def P11407212586308075122.Spec : Prop :=
  ∀ n, P11407212586308075122.a n = A114284 n

end A114284

/-! ## A114284.P966107235979983014

`xor(-char[∑[n-1]], -2)`
-/

namespace A114284.P966107235979983014
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (-((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)) (-2)

end

end A114284.P966107235979983014

namespace A114284

/-- `xor(-char[∑[n-1]], -2)` -/
def P966107235979983014.Spec : Prop :=
  ∀ n, P966107235979983014.a n = A114284 n

end A114284

/-! ## A114284.P11382799980912790862

`(T(n-1,k-1)+2)*T(n-1,k-1)-2` with `a(0)=1`
-/

namespace A114284.P11382799980912790862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUpLeft a n + 2) * SequenceMachineLib.triUpLeft a n - 2

end

end A114284.P11382799980912790862

namespace A114284

/-- `(T(n-1,k-1)+2)*T(n-1,k-1)-2` -/
def P11382799980912790862.Spec : Prop :=
  ∀ n, P11382799980912790862.a n = A114284 n

end A114284

/-! ## A114284.P11875506794637517148

`T(n-1,k-1)*T(n-1,k-1)-2*(1-T(n-1,k-1))` with `a(0)=1`
-/

namespace A114284.P11875506794637517148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n * SequenceMachineLib.triUpLeft a n - 2 * (1 - SequenceMachineLib.triUpLeft a n)

end

end A114284.P11875506794637517148

namespace A114284

/-- `T(n-1,k-1)*T(n-1,k-1)-2*(1-T(n-1,k-1))` -/
def P11875506794637517148.Spec : Prop :=
  ∀ n, P11875506794637517148.a n = A114284 n

end A114284

/-! ## A114284.P2806139415759185741

`T(T(n-1,k+1), T(n-1,k))-(T(n-1,k)+1)*T(n-1,k)` with `a(0)=1`
-/

namespace A114284.P2806139415759185741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - (SequenceMachineLib.triUp a n + 1) * SequenceMachineLib.triUp a n

end

end A114284.P2806139415759185741

namespace A114284

/-- `T(T(n-1,k+1), T(n-1,k))-(T(n-1,k)+1)*T(n-1,k)` -/
def P2806139415759185741.Spec : Prop :=
  ∀ n, P2806139415759185741.a n = A114284 n

end A114284

/-! ## A114284.P12803738449677772689

`T(T(n-1,k+1), T(n-1,k))-(T(T(n-1,k-1), T(n-1,k))+2)` with `a(0)=1`
-/

namespace A114284.P12803738449677772689
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - (SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n) + 2)

end

end A114284.P12803738449677772689

namespace A114284

/-- `T(T(n-1,k+1), T(n-1,k))-(T(T(n-1,k-1), T(n-1,k))+2)` -/
def P12803738449677772689.Spec : Prop :=
  ∀ n, P12803738449677772689.a n = A114284 n

end A114284

/-! ## A114284.P14172831362210510628

`T(n-1,k-1)-(T(col(n), col(n)-1)+2)` with `a(0)=1`
-/

namespace A114284.P14172831362210510628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triAt a (SequenceMachineLib.triCol n : ℤ) ((SequenceMachineLib.triCol n : ℤ) - 1) + 2)

end

end A114284.P14172831362210510628

namespace A114284

/-- `T(n-1,k-1)-(T(col(n), col(n)-1)+2)` -/
def P14172831362210510628.Spec : Prop :=
  ∀ n, P14172831362210510628.a n = A114284 n

end A114284

/-! ## A114284.P13584636158141980560

`(T(n-1,k)+1)*(T(T(n-1,k), 2*T(n-1,k))-T(n-1,k))` with `a(0)=1`
-/

namespace A114284.P13584636158141980560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.triUp a n + 1) * (SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) (2 * SequenceMachineLib.triUp a n) - SequenceMachineLib.triUp a n)

end

end A114284.P13584636158141980560

namespace A114284

/-- `(T(n-1,k)+1)*(T(T(n-1,k), 2*T(n-1,k))-T(n-1,k))` -/
def P13584636158141980560.Spec : Prop :=
  ∀ n, P13584636158141980560.a n = A114284 n

end A114284

/-! ## A114284.P5322562287856003952

`T(T(n-1,k+1), T(n-1,k))-(T(1-T(n-1,k), T(n-1,k))+2)` with `a(0)=1`
-/

namespace A114284.P5322562287856003952
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - (SequenceMachineLib.triAt a (1 - SequenceMachineLib.triUp a n) (SequenceMachineLib.triUp a n) + 2)

end

end A114284.P5322562287856003952

namespace A114284

/-- `T(T(n-1,k+1), T(n-1,k))-(T(1-T(n-1,k), T(n-1,k))+2)` -/
def P5322562287856003952.Spec : Prop :=
  ∀ n, P5322562287856003952.a n = A114284 n

end A114284

/-! ## A114284.P14690160346038781257

`T(T(n-1,k+1), T(n-1,k))-2*(1-T(T(n-1,k+1), T(n-1,k)))` with `a(0)=1`
-/

namespace A114284.P14690160346038781257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n) - 2 * (1 - SequenceMachineLib.triAt a (SequenceMachineLib.triUpRight a n) (SequenceMachineLib.triUp a n))

end

end A114284.P14690160346038781257

namespace A114284

/-- `T(T(n-1,k+1), T(n-1,k))-2*(1-T(T(n-1,k+1), T(n-1,k)))` -/
def P14690160346038781257.Spec : Prop :=
  ∀ n, P14690160346038781257.a n = A114284 n

end A114284

/-! ## A114284.P9810338045664599128

`T(T(n-1,k), T(n-1,k-1)-1)-(T(T(n-1,k-1), T(n-1,k))+2)` with `a(0)=1`
-/

namespace A114284.P9810338045664599128
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triAt a (SequenceMachineLib.triUp a n) (SequenceMachineLib.triUpLeft a n - 1) - (SequenceMachineLib.triAt a (SequenceMachineLib.triUpLeft a n) (SequenceMachineLib.triUp a n) + 2)

end

end A114284.P9810338045664599128

namespace A114284

/-- `T(T(n-1,k), T(n-1,k-1)-1)-(T(T(n-1,k-1), T(n-1,k))+2)` -/
def P9810338045664599128.Spec : Prop :=
  ∀ n, P9810338045664599128.a n = A114284 n

end A114284

/-! ## A114284.P14480449421804076888

`floor(atan(27-20*A004736(n+1)))`
-/

namespace A114284.P14480449421804076888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.arctan (27 - 20 * A004736 (n + 1) : ℝ)⌋

end

end A114284.P14480449421804076888

namespace A114284

/-- `floor(atan(27-20*A004736(n+1)))` -/
def P14480449421804076888.Spec : Prop :=
  ∀ n, P14480449421804076888.a n = A114284 n

end A114284

/-! ## A114284.P2344535506956303237

`A118824(A158747(n))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A114284

/-- `A118824(A158747(n))` -/
def P2344535506956303237.Spec : Prop :=
  ∀ n, P2344535506956303237.a n = A114284 n

theorem P2344535506956303237.correct : P2344535506956303237.Spec := by
  intro n
  simp only [A114284]

end A114284

/-!
# A114285: Expansion of g.f. (1 - 3*x)/((1 - x)*(1 - x^2)).

The programs for A114285, the canonical program `A114285.P11928007161459456242` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114285 has offset 0).

The definition of A114285 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-3x)/(1-x-x^2+x^3))` (program `A114285.P11928007161459456242`, by `A114285.P11928007161459456242.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A114285.P1995872420313915115

`(-1)^n-n`
-/

namespace A114285.P1995872420313915115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n - (n : ℤ)

end

end A114285.P1995872420313915115

namespace A114285

/-- `(-1)^n-n` -/
def P1995872420313915115.Spec : Prop :=
  ∀ n, P1995872420313915115.a n = A114285 n

/-- Found by the tactic `generating_function`. -/
theorem P1995872420313915115.correct : P1995872420313915115.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114285, Nat.add_sub_cancel, A114285.P1995872420313915115.a, A114285.P11928007161459456242.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A114285

/-! ## A114285.P11928007161459456242

`ogf((1-3x)/(1-x-x^2+x^3))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114285

/-- `ogf((1-3x)/(1-x-x^2+x^3))` -/
def P11928007161459456242.Spec : Prop :=
  ∀ n, P11928007161459456242.a n = A114285 n

theorem P11928007161459456242.correct : P11928007161459456242.Spec := by
  intro n
  simp only [A114285]

end A114285

/-! ## A114285.P9735144682119295744

`a(n-1)+a(n-2)-a(n-3)` with `a(0)=1, a(1)=-2, a(2)=-1`
-/

namespace A114285.P9735144682119295744
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2, -1] fun n a =>
  a (n - 1) + a (n - 2) - a (n - 3)

end

end A114285.P9735144682119295744

namespace A114285

/-- `a(n-1)+a(n-2)-a(n-3)` -/
def P9735144682119295744.Spec : Prop :=
  ∀ n, P9735144682119295744.a n = A114285 n

/-- Found by the tactic `generating_function`. -/
theorem P9735144682119295744.correct : P9735144682119295744.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114285, Nat.add_sub_cancel, A114285.P9735144682119295744.a, A114285.P11928007161459456242.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A114285

/-! ## A114285.P348168493810020677

`xor(1, -n)`
-/

namespace A114285.P348168493810020677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-(n : ℤ))

end

end A114285.P348168493810020677

namespace A114285

/-- `xor(1, -n)` -/
def P348168493810020677.Spec : Prop :=
  ∀ n, P348168493810020677.a n = A114285 n

end A114285

/-! ## A114285.P15464074379207751513

`∑[(-3)^(n%2)]`
-/

namespace A114285.P15464074379207751513
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ (n % 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P15464074379207751513

namespace A114285

/-- `∑[(-3)^(n%2)]` -/
def P15464074379207751513.Spec : Prop :=
  ∀ n, P15464074379207751513.a n = A114285 n

/-- Found by the tactic `keepers_merged`. -/
theorem P15464074379207751513.correct : P15464074379207751513.Spec := by
  sequence_tactic Tactics.keepers_merged [A114285] [A114285.P15464074379207751513.f1, A114285.P15464074379207751513.a, A114285.P11928007161459456242.a] []

end A114285

/-! ## A114285.P11870549457606612847

`∑[(-3)^and(1, n)]`
-/

namespace A114285.P11870549457606612847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-3) ^ Nat.land 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P11870549457606612847

namespace A114285

/-- `∑[(-3)^and(1, n)]` -/
def P11870549457606612847.Spec : Prop :=
  ∀ n, P11870549457606612847.a n = A114285 n

end A114285

/-! ## A114285.P346447775175373338

`Δ[n-∑[xor(1, n)]]`
-/

namespace A114285.P346447775175373338
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114285.P346447775175373338

namespace A114285

/-- `Δ[n-∑[xor(1, n)]]` -/
def P346447775175373338.Spec : Prop :=
  ∀ n, P346447775175373338.a n = A114285 n

end A114285

/-! ## A114285.P4381866581024651604

`∑[1-4*and(1, n)]`
-/

namespace A114285.P4381866581024651604
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (4 * Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P4381866581024651604

namespace A114285

/-- `∑[1-4*and(1, n)]` -/
def P4381866581024651604.Spec : Prop :=
  ∀ n, P4381866581024651604.a n = A114285 n

end A114285

/-! ## A114285.P10081817960176799800

`∑[4*gcd(2, n)-7]`
-/

namespace A114285.P10081817960176799800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * Nat.gcd 2 n : ℤ) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P10081817960176799800

namespace A114285

/-- `∑[4*gcd(2, n)-7]` -/
def P10081817960176799800.Spec : Prop :=
  ∀ n, P10081817960176799800.a n = A114285 n

end A114285

/-! ## A114285.P661041930918889134

`Δ[and(1, n)-C(n, 2)]`
-/

namespace A114285.P661041930918889134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.land 1 n : ℤ) - (Nat.choose n 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A114285.P661041930918889134

namespace A114285

/-- `Δ[and(1, n)-C(n, 2)]` -/
def P661041930918889134.Spec : Prop :=
  ∀ n, P661041930918889134.a n = A114285 n

end A114285

/-! ## A114285.P7504528591527813294

`∑[1-Δ[or(1, n)]²]`
-/

namespace A114285.P7504528591527813294
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((f2 (n + 1) : ℤ) - (f2 n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P7504528591527813294

namespace A114285

/-- `∑[1-Δ[or(1, n)]²]` -/
def P7504528591527813294.Spec : Prop :=
  ∀ n, P7504528591527813294.a n = A114285 n

end A114285

/-! ## A114285.P11799993791975625270

`∑[floor(tan(gcd(4, 2*n)))]`
-/

namespace A114285.P11799993791975625270
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.tan (Nat.gcd 4 (2 * n) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P11799993791975625270

namespace A114285

/-- `∑[floor(tan(gcd(4, 2*n)))]` -/
def P11799993791975625270.Spec : Prop :=
  ∀ n, P11799993791975625270.a n = A114285 n

end A114285

/-! ## A114285.P7403676871330701599

`a(n-2)-2` with `a(0)=1, a(1)=-2`
-/

namespace A114285.P7403676871330701599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n a =>
  a (n - 2) - 2

end

end A114285.P7403676871330701599

namespace A114285

/-- `a(n-2)-2` -/
def P7403676871330701599.Spec : Prop :=
  ∀ n, P7403676871330701599.a n = A114285 n

/-- Found by the tactic `generating_function`. -/
theorem P7403676871330701599.correct : P7403676871330701599.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A114285, Nat.add_sub_cancel, A114285.P7403676871330701599.a, A114285.P11928007161459456242.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A114285

/-! ## A114285.P10061086318231086865

`∑[∑[ogf((1-3x)/(1+x))]]`
-/

namespace A114285.P10061086318231086865
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P10061086318231086865

namespace A114285

/-- `∑[∑[ogf((1-3x)/(1+x))]]` -/
def P10061086318231086865.Spec : Prop :=
  ∀ n, P10061086318231086865.a n = A114285 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10061086318231086865.correct : P10061086318231086865.Spec := by
  sequence_tactic Tactics.keepers_merged [A114285] [A114285.P10061086318231086865.f2, A114285.P10061086318231086865.f1, A114285.P10061086318231086865.a, A114285.P11928007161459456242.a] []

end A114285

/-! ## A114285.P13047177862949386919

`xor(3, 1-2*n)/2`
-/

namespace A114285.P13047177862949386919
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.xor 3 (1 - (2 * n : ℤ)) : ℚ) / 2

end

end A114285.P13047177862949386919

namespace A114285

/-- `xor(3, 1-2*n)/2` -/
def P13047177862949386919.Spec : Prop :=
  ∀ n, P13047177862949386919.a n = (A114285 n : ℚ)

end A114285

/-! ## A114285.P16166849224759219822

`∑[1-((2*n)%4)²]`
-/

namespace A114285.P16166849224759219822
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((2 * n % 4) ^ 2 : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P16166849224759219822

namespace A114285

/-- `∑[1-((2*n)%4)²]` -/
def P16166849224759219822.Spec : Prop :=
  ∀ n, P16166849224759219822.a n = A114285 n

end A114285

/-! ## A114285.P13902299601219883515

`∑[1-lcm(2, and(1, n))²]`
-/

namespace A114285.P13902299601219883515
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.lcm 2 (Nat.land 1 n) ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P13902299601219883515

namespace A114285

/-- `∑[1-lcm(2, and(1, n))²]` -/
def P13902299601219883515.Spec : Prop :=
  ∀ n, P13902299601219883515.a n = A114285 n

end A114285

/-! ## A114285.P3000878020065137288

`∑[3/Δ[xor(1, n+1)]]`
-/

namespace A114285.P3000878020065137288
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  3 / ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P3000878020065137288

namespace A114285

/-- `∑[3/Δ[xor(1, n+1)]]` -/
def P3000878020065137288.Spec : Prop :=
  ∀ n, P3000878020065137288.a n = (A114285 n : ℚ)

end A114285

/-! ## A114285.P5264134419956350392

`∑[xor(2, Δ[xor(1, n+1)])]`
-/

namespace A114285.P5264134419956350392
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114285.P5264134419956350392

namespace A114285

/-- `∑[xor(2, Δ[xor(1, n+1)])]` -/
def P5264134419956350392.Spec : Prop :=
  ∀ n, P5264134419956350392.a n = A114285 n

end A114285

/-! ## A114285.P17433898653574493561

`-(Δ[or(1, n)]+n-1)`
-/

namespace A114285.P17433898653574493561
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((f1 (n + 1) : ℤ) - (f1 n : ℤ) + ((n : ℤ) - 1))

end

end A114285.P17433898653574493561

namespace A114285

/-- `-(Δ[or(1, n)]+n-1)` -/
def P17433898653574493561.Spec : Prop :=
  ∀ n, P17433898653574493561.a n = A114285 n

end A114285

/-!
# A114286: Sum of the cubes of the first n cubefree numbers.

The programs for A114286, there is no canonical definition to state claims against.
-/

/-! ## A114286.P12392870746752626840

`∑[eq[1, A294333(n)]^3]`
-/

namespace A114286.P12392870746752626840
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294333 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114286.P12392870746752626840

/-! ## A114286.P11798133921289558635

`∑[eq[1, A294335(n)]^3]`
-/

namespace A114286.P11798133921289558635
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294335 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114286.P11798133921289558635

/-! ## A114286.P3549406543757346688

`∑[comp[A046099(n+1)]^3]`
-/

namespace A114286.P3549406543757346688
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046099 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114286.P3549406543757346688

/-! ## A114286.P6923640848119821022

`∑[comp[A344653(n+1)]^3]`
-/

namespace A114286.P6923640848119821022
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A344653 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114286.P6923640848119821022

/-! ## A114286.P18019831771752753082

`∑[comp[lt[0, A056626(n+1)]+1]^3]`
-/

namespace A114286.P18019831771752753082
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f4 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056626 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f3 j : ℤ) < f4 j) n + 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114286.P18019831771752753082

/-!
# A114287: Sum of the cubes of the first n noncubefree numbers.

The programs for A114287, there is no canonical definition to state claims against.
-/

/-! ## A114287.P18354694271124712846

`∑[comp[A004709(n+1)]^3]`
-/

namespace A114287.P18354694271124712846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114287.P18354694271124712846

/-! ## A114287.P4321108995192178844

`∑[A000578(comp[A004709(n+1)])]`
-/

namespace A114287.P4321108995192178844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004709 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114287.P4321108995192178844

/-! ## A114287.P13139055453093108384

`∑[A000578(comp[A050985(n+1)])]`
-/

namespace A114287.P13139055453093108384
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050985 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114287.P13139055453093108384

/-! ## A114287.P15380753957652670530

`∑[A000578(comp[A360539(n+1)])]`
-/

namespace A114287.P15380753957652670530
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A360539 (n + 1)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114287.P15380753957652670530

/-! ## A114287.P11416912826741876852

`∑[A000578(comp[A180499(n+1)-(n+1)^3])]`
-/

namespace A114287.P11416912826741876852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180499 (n + 1) - ((n + 1) ^ 3 : ℤ)

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000578 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A114287.P11416912826741876852

/-!
# A114288: Lexicographically earliest solution of any 9 X 9 sudoku, read by rows.

The programs for A114288, there is no canonical definition to state claims against.
-/

/-! ## A114288.P16193914041903223776

`10-A112454(n+1)`
-/

namespace A114288.P16193914041903223776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 - A112454 (n + 1)

end

end A114288.P16193914041903223776

/-!
# A114289: Number of combinatorial types of n-dimensional polytopes with n+3 vertices.

The programs for A114289, there is no canonical definition to state claims against.
-/

/-! ## A114289.P9850919956645358827

`(A114291(n+1)+A114290(n+1))/2`
-/

namespace A114289.P9850919956645358827
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A114291 (n + 1) + A114290 (n + 1) : ℚ) / 2

end

end A114289.P9850919956645358827

/-! ## A114289.P11168700213875171026

`A038572(A114291(n+1)+A114290(n+1))`
-/

namespace A114289.P11168700213875171026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A114291 (n + 1) + A114290 (n + 1)).toNat

end

end A114289.P11168700213875171026

/-! ## A114289.P11493365150322479832

`A001281(A114291(n+1)+A114290(n+1))`
-/

namespace A114289.P11493365150322479832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A114291 (n + 1) + A114290 (n + 1)).toNat

end

end A114289.P11493365150322479832

/-! ## A114289.P16690330326830086190

`A004525(A114291(n+1)+A114290(n+1))`
-/

namespace A114289.P16690330326830086190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A114291 (n + 1) + A114290 (n + 1)).toNat

end

end A114289.P16690330326830086190

/-!
# A114290: Number of oriented n-dimensional polytopes with n+3 vertices, meaning that two polytopes are identified if they have the same combinatorial type and there exists an orientation-preserving homeomorphism mapping the first polytope to the second polytope.

The programs for A114290, there is no canonical definition to state claims against.
-/

/-! ## A114290.P3530079545660575828

`2*A114289(n+1)-A114291(n+1)`
-/

namespace A114290.P3530079545660575828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A114289 (n + 1) - A114291 (n + 1)

end

end A114290.P3530079545660575828

/-! ## A114290.P7925760180621691723

`A005843(A114289(n+1))-A114291(n+1)`
-/

namespace A114290.P7925760180621691723
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A114289 (n + 1)).toNat - A114291 (n + 1)

end

end A114290.P7925760180621691723

/-!
# A114291: Number of combinatorial types of achiral n-dimensional polytopes with n+3 vertices, where a polytope is achiral if one of its geometric realizations has a reflection-symmetry.

The programs for A114291, the canonical program `A114291.P15915593551131135002` is in `Seq.B000.C020`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A114291 has offset 1).

The definition of A114291 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A114291.P15915593551131135002

`ogf((x+5x^2+4x^3-14x^4-17x^5+15x^6+23x^7-5x^8-15x^9-2x^10+4x^11+2x^12)/(1-2x-6x^2+14x^3+12x^4-38x^5-8x^6+54x^7-5x^8-44x^9+12x^10+20x^11-8x^12-4x^13+2x^14))`

The canonical program, it is in `Seq.B000.C020`.
-/

namespace A114291

/-- `ogf((x+5x^2+4x^3-14x^4-17x^5+15x^6+23x^7-5x^8-15x^9-2x^10+4x^11+2x^12)/(1-2x-6x^2+14x^3+12x^4-38x^5-8x^6+54x^7-5x^8-44x^9+12x^10+20x^11-8x^12-4x^13+2x^14))` -/
def P15915593551131135002.Spec : Prop :=
  ∀ n, P15915593551131135002.a n = A114291 (n + 1)

theorem P15915593551131135002.correct : P15915593551131135002.Spec := by
  intro n
  simp only [A114291, Nat.add_sub_cancel]

end A114291

/-! ## A114291.P12111089537492479798

`2*A114289(n+1)-A114290(n+1)`
-/

namespace A114291.P12111089537492479798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A114289 (n + 1) - A114290 (n + 1)

end

end A114291.P12111089537492479798

namespace A114291

/-- `2*A114289(n+1)-A114290(n+1)` -/
def P12111089537492479798.Spec : Prop :=
  ∀ n, P12111089537492479798.a n = A114291 (n + 1)

end A114291

/-! ## A114291.P17093903431446023388

`A005843(A114289(n+1))-A114290(n+1)`
-/

namespace A114291.P17093903431446023388
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (A114289 (n + 1)).toNat - A114290 (n + 1)

end

end A114291.P17093903431446023388

namespace A114291

/-- `A005843(A114289(n+1))-A114290(n+1)` -/
def P17093903431446023388.Spec : Prop :=
  ∀ n, P17093903431446023388.a n = A114291 (n + 1)

end A114291

/-!
# A114292: Modified Schroeder numbers for q=3.

The programs for A114292, there is no canonical definition to state claims against.
-/

/-! ## A114292.P14906832792402810900

`A083544(A109316(n))`
-/

namespace A114292.P14906832792402810900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A083544 (A109316 n).toNat

end

end A114292.P14906832792402810900

/-! ## A114292.P4464422058863043686

`A092598(A204851(n))`
-/

namespace A114292.P4464422058863043686
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092598 (A204851 n).toNat

end

end A114292.P4464422058863043686

/-! ## A114292.P692808191243071275

`A112587(A280785(n+1))`
-/

namespace A114292.P692808191243071275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112587 (A280785 (n + 1)).toNat

end

end A114292.P692808191243071275

/-! ## A114292.P2338935888518466273

`A102097(lcm(38, A046757(n)))`
-/

namespace A114292.P2338935888518466273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102097 (Int.lcm 38 (A046757 n))

end

end A114292.P2338935888518466273

/-! ## A114292.P4414626696665523904

`A119485(∏{p}[A204851(n), #])`
-/

namespace A114292.P4414626696665523904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A204851 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119485 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, p)

end

end A114292.P4414626696665523904

/-!
# A114293: Modified Schroeder numbers for q=5.

The programs for A114293, there is no canonical definition to state claims against.
-/

/-! ## A114293.P11267795562695130015

`A084114(lcm(6, A096334(n)))`
-/

namespace A114293.P11267795562695130015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084114 (Int.lcm 6 (A096334 n))

end

end A114293.P11267795562695130015

/-! ## A114293.P5615582643932586845

`A000788(∏{e}[A128210(n)², #])`
-/

namespace A114293.P5615582643932586845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128210 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000788 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A114293.P5615582643932586845

/-! ## A114293.P15507314192179499321

`A004274(∏{e}[A128210(n)², #])`
-/

namespace A114293.P15507314192179499321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128210 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004274 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A114293.P15507314192179499321

/-! ## A114293.P16128396429076632380

`A004280(∏{e}[A128210(n)², #])`
-/

namespace A114293.P16128396429076632380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128210 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p)

end

end A114293.P16128396429076632380

/-! ## A114293.P4322601251920203579

`A000005(∏{d}[A128210(n), A000005(#)])`
-/

namespace A114293.P4322601251920203579
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128210 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (∏ d ∈ Nat.divisors (f1 n).natAbs, A000005 d).toNat

end

end A114293.P4322601251920203579

/-!
# A114294: Modified Schroeder numbers for q=7.

The programs for A114294, there is no canonical definition to state claims against.
-/

/-! ## A114294.P11200394434024035140

`A114295(A346129(n+2))`
-/

namespace A114294.P11200394434024035140
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114295 (A346129 (n + 2)).toNat

end

end A114294.P11200394434024035140

/-! ## A114294.P2822683774470672621

`A114295(A346128(n+1))`
-/

namespace A114294.P2822683774470672621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114295 (A346128 (n + 1)).toNat

end

end A114294.P2822683774470672621

/-! ## A114294.P10936797829098173194

`A114295(A253723(n+1))`
-/

namespace A114294.P10936797829098173194
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114295 (A253723 (n + 1)).toNat

end

end A114294.P10936797829098173194

/-! ## A114294.P2986659217547342562

`A114295(A028749(n+1))`
-/

namespace A114294.P2986659217547342562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114295 (A028749 (n + 1)).toNat

end

end A114294.P2986659217547342562

/-!
# A114296: First row of Modified Schroeder numbers for q=3 (A114292).

The programs for A114296, there is no canonical definition to state claims against.
-/

/-! ## A114296.P10055380205848495865

`A114292(∑[n])`
-/

namespace A114296.P10055380205848495865
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114292 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A114296.P10055380205848495865

/-! ## A114296.P17532946877557845790

`abs(record[A114292(n)-A000038(n)])`
-/

namespace A114296.P17532946877557845790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114292 n - A000038 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)|

end

end A114296.P17532946877557845790

/-! ## A114296.P7951578968668542033

`A106432(A149475(n))`
-/

namespace A114296.P7951578968668542033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106432 (A149475 n).toNat

end

end A114296.P7951578968668542033

/-!
# A114297: First row of Modified Schroeder numbers for q=5 (A114293).

The programs for A114297, there is no canonical definition to state claims against.
-/

/-! ## A114297.P1880606220830541361

`A114293(∑[n])`
-/

namespace A114297.P1880606220830541361
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114293 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A114297.P1880606220830541361

/-! ## A114297.P18232497516240502492

`A026834(A045631(n))`
-/

namespace A114297.P18232497516240502492
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026834 (A045631 n).toNat

end

end A114297.P18232497516240502492

/-! ## A114297.P12455364889540016220

`A347655(A001629(n))`
-/

namespace A114297.P12455364889540016220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347655 (A001629 n).toNat

end

end A114297.P12455364889540016220

/-! ## A114297.P12973971413071824097

`A349523(A005703(n))`
-/

namespace A114297.P12973971413071824097
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349523 (A005703 n).toNat

end

end A114297.P12973971413071824097

/-!
# A114298: First row of Modified Schroeder numbers for q=7 (A114294).

The programs for A114298, there is no canonical definition to state claims against.
-/

/-! ## A114298.P3235180060803740392

`A114294(∑[n])`
-/

namespace A114298.P3235180060803740392
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114294 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A114298.P3235180060803740392

/-! ## A114298.P3555813937387548737

`A106408(A375282(n))`
-/

namespace A114298.P3555813937387548737
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106408 (A375282 n).toNat

end

end A114298.P3555813937387548737

/-! ## A114298.P6137614153856218266

`A302534(A287776(n))`
-/

namespace A114298.P6137614153856218266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302534 (A287776 n).toNat

end

end A114298.P6137614153856218266

/-! ## A114298.P6925843318596580048

`A356137(A200542(n+1))`
-/

namespace A114298.P6925843318596580048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356137 (A200542 (n + 1)).toNat

end

end A114298.P6925843318596580048

/-! ## A114298.P10472905630488299499

`A193921(A392399(n+1))`
-/

namespace A114298.P10472905630488299499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193921 (A392399 (n + 1)).toNat

end

end A114298.P10472905630488299499

/-!
# A114299: First row of Modified Schroeder numbers for q=9 (A114295).

The programs for A114299, there is no canonical definition to state claims against.
-/

/-! ## A114299.P3732874452078033772

`A114295(∑[n])`
-/

namespace A114299.P3732874452078033772
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114295 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A114299.P3732874452078033772

/-! ## A114299.P7401557350487154770

`A152251(A265506(n))`
-/

namespace A114299.P7401557350487154770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152251 (A265506 n).toNat

end

end A114299.P7401557350487154770

/-! ## A114299.P17275510039023767599

`A106408(A375284(n))`
-/

namespace A114299.P17275510039023767599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106408 (A375284 n).toNat

end

end A114299.P17275510039023767599

/-! ## A114299.P17768417589143287868

`A373095(A289603(n))`
-/

namespace A114299.P17768417589143287868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373095 (A289603 n).toNat

end

end A114299.P17768417589143287868

/-! ## A114299.P1711427498400492535

`A177849(A176502(n+1))`
-/

namespace A114299.P1711427498400492535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177849 (A176502 (n + 1)).toNat

end

end A114299.P1711427498400492535

