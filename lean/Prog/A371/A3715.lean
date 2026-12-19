import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C021
import Seq.B000.C023
import Seq.B000.C024
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C040
import Seq.B000.C045
import Seq.B000.C047
import Seq.B000.C048
import Seq.B000.C049
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C007
import Seq.B001.C009
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C003
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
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
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C008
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
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A371500: Decimal expansion of Sum_{k>=0} (-1)^k / (k^2 - k)!.

The programs for A371500, there is no canonical definition to state claims against.
-/

/-! ## A371500.P5461501128688823321

`9-A370012(n)`
-/

namespace A371500.P5461501128688823321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A370012 n

end

end A371500.P5461501128688823321

/-!
# A371502: Decimal expansion of Sum_{k>=0} (-1)^k / (k^2 + k + 1)!.

The programs for A371502, there is no canonical definition to state claims against.
-/

/-! ## A371502.P1741454604162275371

`9-A371504(n)`
-/

namespace A371502.P1741454604162275371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A371504 n

end

end A371502.P1741454604162275371

/-!
# A371504: Decimal expansion of Sum_{k>=0} (-1)^k / (k^2 - k + 1)!.

The programs for A371504, there is no canonical definition to state claims against.
-/

/-! ## A371504.P13283825452969736915

`9-A371502(n)`
-/

namespace A371504.P13283825452969736915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A371502 n

end

end A371504.P13283825452969736915

/-!
# A371509: a(n) is the smallest prime that becomes composite if any single digit of its base-(2n+1) expansion is changed to a different digit (but not to zero).

The programs for A371509, there is no canonical definition to state claims against.
-/

/-! ## A371509.P6429431940021497859

`A323745(2*(n+1)+1)`
-/

namespace A371509.P6429431940021497859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323745 (2 * (n + 1) + 1)

end

end A371509.P6429431940021497859

/-!
# A371513: a(n) is the smallest number m with n divisors d such that d^m mod m = d.

The programs for A371513, there is no canonical definition to state claims against.
-/

/-! ## A371513.P15014253545860513272

`A007947(A000312(n)*A071864(n+1))`
-/

namespace A371513.P15014253545860513272
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007947 (A000312 n * A071864 (n + 1)).toNat

end

end A371513.P15014253545860513272

/-! ## A371513.P13501576283824078868

`A296703(A002110(n))%A106525(n+1)`
-/

namespace A371513.P13501576283824078868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A296703 (A002110 n).toNat) (A106525 (n + 1))

end

end A371513.P13501576283824078868

/-!
# A371515: Centered truncated octahedral numbers: the number of integer triples (x,y,z) such that max(|x|,|y|,|z|) <= 2n and |x|+|y|+|z| <= 3n.

The programs for A371515, the canonical program `A371515.P14566401465883106100` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371515 has offset 0).

The definition of A371515 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371515.P5563866100175713180

`ogf((1+53x+119x^2+19x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A371515.P5563866100175713180
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 53, 119, 19] [1, -4, 6, -4, 1] n

end

end A371515.P5563866100175713180

namespace A371515

/-- `ogf((1+53x+119x^2+19x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P5563866100175713180.Spec : Prop :=
  ∀ n, P5563866100175713180.a n = A371515 n

/-- Found by the tactic `generating_function`. -/
theorem P5563866100175713180.correct : P5563866100175713180.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371515, Nat.add_sub_cancel, A371515.P5563866100175713180.a, A371515.P14566401465883106100.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371515

/-! ## A371515.P14566401465883106100

`n*(n*(32*n+18)+6)+1`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371515

/-- `n*(n*(32*n+18)+6)+1` -/
def P14566401465883106100.Spec : Prop :=
  ∀ n, (P14566401465883106100.a n : ℤ) = A371515 n

theorem P14566401465883106100.correct : P14566401465883106100.Spec := by
  intro n
  simp only [A371515]

end A371515

/-! ## A371515.P8164026084165277301

`A016813((2*n+1)^3-A220083(n))`
-/

namespace A371515.P8164026084165277301
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016813 (((2 * n + 1) ^ 3 : ℤ) - A220083 n).toNat

end

end A371515.P8164026084165277301

namespace A371515

/-- `A016813((2*n+1)^3-A220083(n))` -/
def P8164026084165277301.Spec : Prop :=
  ∀ n, P8164026084165277301.a n = A371515 n

end A371515

/-! ## A371515.P7814222413260890426

`A005408(A033431(2*n)+A002378(3*n))`
-/

namespace A371515.P7814222413260890426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A033431 (2 * n) + A002378 (3 * n)).toNat

end

end A371515.P7814222413260890426

namespace A371515

/-- `A005408(A033431(2*n)+A002378(3*n))` -/
def P7814222413260890426.Spec : Prop :=
  ∀ n, P7814222413260890426.a n = A371515 n

end A371515

/-!
# A371516: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1-x))^3.

The programs for A371516, the canonical program `A371516.P6230533101897372256` is in `Seq.B003.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371516 has offset 0).

The definition of A371516 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 116 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371516.P5632610499839981589

`C(2, n+2)+Δ[A307678(n)]`
-/

namespace A371516.P5632610499839981589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307678 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.choose 2 (n + 2) : ℤ) + (f1 (n + 1) - f1 n)

end

end A371516.P5632610499839981589

namespace A371516

/-- `C(2, n+2)+Δ[A307678(n)]` -/
def P5632610499839981589.Spec : Prop :=
  ∀ n, P5632610499839981589.a n = A371516 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P5632610499839981589.correct : P5632610499839981589.Spec := by
  sequence_tactic Tactics.offset_window_closers [A371516] [A371516.P5632610499839981589.f1, A371516.P5632610499839981589.a, A371516.P6230533101897372256.f1, A371516.P6230533101897372256.a] []

end A371516

/-! ## A371516.P6230533101897372256

`A000007(n)+Δ[A307678(n)]`

The canonical program, it is in `Seq.B003.C005`.
-/

namespace A371516

/-- `A000007(n)+Δ[A307678(n)]` -/
def P6230533101897372256.Spec : Prop :=
  ∀ n, P6230533101897372256.a n = A371516 n

theorem P6230533101897372256.correct : P6230533101897372256.Spec := by
  intro n
  simp only [A371516]

end A371516

/-! ## A371516.P14556187203804149827

`Δ[A307678(n)+A040000(n)]`
-/

namespace A371516.P14556187203804149827
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307678 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371516.P14556187203804149827

namespace A371516

/-- `Δ[A307678(n)+A040000(n)]` -/
def P14556187203804149827.Spec : Prop :=
  ∀ n, P14556187203804149827.a n = A371516 n

end A371516

/-! ## A371516.P1704743363050092726

`Δ[A307678(n)+A057427(n)]`
-/

namespace A371516.P1704743363050092726
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307678 n + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371516.P1704743363050092726

namespace A371516

/-- `Δ[A307678(n)+A057427(n)]` -/
def P1704743363050092726.Spec : Prop :=
  ∀ n, P1704743363050092726.a n = A371516 n

end A371516

/-! ## A371516.P3889590066287053597

`Δ[A307678(n)-A057428(n)]`
-/

namespace A371516.P3889590066287053597
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307678 n - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371516.P3889590066287053597

namespace A371516

/-- `Δ[A307678(n)-A057428(n)]` -/
def P3889590066287053597.Spec : Prop :=
  ∀ n, P3889590066287053597.a n = A371516 n

end A371516

/-!
# A371517: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1-x))^4.

The programs for A371517, the canonical program `A371517.P14177925640413317660` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371517 has offset 0).

The definition of A371517 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 101 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371517.P14177925640413317660

`A000007(n)+Δ[A349331(n)]`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371517

/-- `A000007(n)+Δ[A349331(n)]` -/
def P14177925640413317660.Spec : Prop :=
  ∀ n, P14177925640413317660.a n = A371517 n

theorem P14177925640413317660.correct : P14177925640413317660.Spec := by
  intro n
  simp only [A371517]

end A371517

/-! ## A371517.P2343175624242029830

`Δ[A349331(n)+A040000(n)]`
-/

namespace A371517.P2343175624242029830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349331 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371517.P2343175624242029830

namespace A371517

/-- `Δ[A349331(n)+A040000(n)]` -/
def P2343175624242029830.Spec : Prop :=
  ∀ n, P2343175624242029830.a n = A371517 n

end A371517

/-! ## A371517.P14262233798936698760

`Δ[A349331(n)+A057427(n)]`
-/

namespace A371517.P14262233798936698760
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349331 n + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371517.P14262233798936698760

namespace A371517

/-- `Δ[A349331(n)+A057427(n)]` -/
def P14262233798936698760.Spec : Prop :=
  ∀ n, P14262233798936698760.a n = A371517 n

end A371517

/-! ## A371517.P7713465059243173893

`Δ[A349331(n)-A054977(n)]`
-/

namespace A371517.P7713465059243173893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349331 n - A054977 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371517.P7713465059243173893

namespace A371517

/-- `Δ[A349331(n)-A054977(n)]` -/
def P7713465059243173893.Spec : Prop :=
  ∀ n, P7713465059243173893.a n = A371517 n

end A371517

/-! ## A371517.P4842843107400504805

`-Δ[A057428(n)*A349331(n)]`
-/

namespace A371517.P4842843107400504805
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n * A349331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(f1 (n + 1) - f1 n)

end

end A371517.P4842843107400504805

namespace A371517

/-- `-Δ[A057428(n)*A349331(n)]` -/
def P4842843107400504805.Spec : Prop :=
  ∀ n, P4842843107400504805.a n = A371517 n

end A371517

/-! ## A371517.P1122506674085022879

`A010051(3*(n+1))+Δ[A349331(n)]`
-/

namespace A371517.P1122506674085022879
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349331 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (3 * (n + 1)) + (f1 (n + 1) - f1 n)

end

end A371517.P1122506674085022879

namespace A371517

/-- `A010051(3*(n+1))+Δ[A349331(n)]` -/
def P1122506674085022879.Spec : Prop :=
  ∀ n, P1122506674085022879.a n = A371517 n

end A371517

/-! ## A371517.P6212103935378487337

`Δ[A349331(n)%A060531(n)]`
-/

namespace A371517.P6212103935378487337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349331 n) (A060531 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371517.P6212103935378487337

namespace A371517

/-- `Δ[A349331(n)%A060531(n)]` -/
def P6212103935378487337.Spec : Prop :=
  ∀ n, P6212103935378487337.a n = A371517 n

end A371517

/-!
# A371518: G.f. A(x) satisfies A(x) = (1 + x*A(x)^2 / (1-x))^2.

The programs for A371518, there is no canonical definition to state claims against.
-/

/-! ## A371518.P10720062264074645244

`A217438(∑[A378686(n)])`
-/

namespace A371518.P10720062264074645244
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378686 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A217438 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A371518.P10720062264074645244

/-!
# A371519: G.f. A(x) satisfies A(x) = 1 / (1 - x*A(x) / (1-x))^5.

The programs for A371519, there is no canonical definition to state claims against.
-/

/-! ## A371519.P13939687482994031900

`A047309(A002866(n)*A312680(n))`
-/

namespace A371519.P13939687482994031900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047309 (A002866 n * A312680 n).toNat

end

end A371519.P13939687482994031900

/-!
# A371520: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1-x))^5.

The programs for A371520, there is no canonical definition to state claims against.
-/

/-! ## A371520.P3805587123930254433

`A000007(n)+Δ[A349332(n)]`
-/

namespace A371520.P3805587123930254433
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349332 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A371520.P3805587123930254433

/-! ## A371520.P12079130966702992468

`Δ[A349332(n)+A040000(n)]`
-/

namespace A371520.P12079130966702992468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349332 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371520.P12079130966702992468

/-! ## A371520.P4956868011462260659

`Δ[A349332(n)+A057427(n)]`
-/

namespace A371520.P4956868011462260659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349332 n + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371520.P4956868011462260659

/-! ## A371520.P10434902782207645019

`Δ[A349332(n)+A178334(n)]`
-/

namespace A371520.P10434902782207645019
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349332 n + A178334 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371520.P10434902782207645019

/-! ## A371520.P13633997587022388027

`Δ[A349332(n)-A057428(n)]`
-/

namespace A371520.P13633997587022388027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349332 n - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371520.P13633997587022388027

/-! ## A371520.P1435029993929542536

`Δ[A349332(n)%A346650(n)]`
-/

namespace A371520.P1435029993929542536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349332 n) (A346650 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371520.P1435029993929542536

/-!
# A371521: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1-x))^6.

The programs for A371521, there is no canonical definition to state claims against.
-/

/-! ## A371521.P2569314332244811175

`A000007(n)+Δ[A349333(n)]`
-/

namespace A371521.P2569314332244811175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349333 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (f1 (n + 1) - f1 n)

end

end A371521.P2569314332244811175

/-! ## A371521.P9834749929482880505

`Δ[A349333(n)+A040000(n)]`
-/

namespace A371521.P9834749929482880505
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349333 n + A040000 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371521.P9834749929482880505

/-! ## A371521.P6850687055593989851

`Δ[A349333(n)+A057427(n)]`
-/

namespace A371521.P6850687055593989851
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349333 n + A057427 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371521.P6850687055593989851

/-! ## A371521.P12386373664328632125

`Δ[A349333(n)-A057428(n)]`
-/

namespace A371521.P12386373664328632125
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349333 n - A057428 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371521.P12386373664328632125

/-! ## A371521.P9666090302923528461

`Δ[A349333(n)%A120588(2*n+1)]`
-/

namespace A371521.P9666090302923528461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349333 n) (A120588 (2 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371521.P9666090302923528461

/-! ## A371521.P5342239630316507049

`Δ[A349333(n)%A371522(n)]`
-/

namespace A371521.P5342239630316507049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A349333 n) (A371522 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371521.P5342239630316507049

/-!
# A371522: G.f. A(x) satisfies A(x) = (1 + x*A(x)^2 / (1-x))^3.

The programs for A371522, there is no canonical definition to state claims against.
-/

/-! ## A371522.P10135316141438284114

`A052382(A291819(n+1)-A056239(n+1))`
-/

namespace A371522.P10135316141438284114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052382 (A291819 (n + 1) - A056239 (n + 1)).toNat

end

end A371522.P10135316141438284114

/-!
# A371523: G.f. A(x) satisfies A(x) = (1 + x*A(x)^3 / (1-x))^2.

The programs for A371523, there is no canonical definition to state claims against.
-/

/-! ## A371523.P1068656936621137179

`A042965(A343261(n))-n`
-/

namespace A371523.P1068656936621137179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042965 (A343261 n).toNat - (n : ℤ)

end

end A371523.P1068656936621137179

/-!
# A371524: E.g.f. A(x) satisfies A(x) = exp( 2 * x * (1 + A(x)^(1/4)) ).

The programs for A371524, there is no canonical definition to state claims against.
-/

/-! ## A371524.P13549614048356705421

`A218302(n)/A011782(n)`
-/

namespace A371524.P13549614048356705421
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218302 n : ℚ) / (A011782 n : ℚ)

end

end A371524.P13549614048356705421

/-! ## A371524.P10671649914758364769

`A218302(n)/A000010(2^n)`
-/

namespace A371524.P10671649914758364769
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218302 n : ℚ) / (A000010 (2 ^ n) : ℚ)

end

end A371524.P10671649914758364769

/-! ## A371524.P155958812300315922

`A218302(n)/sqrt(A127473(2^n))`
-/

namespace A371524.P155958812300315922
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A218302 n : ℝ) / Real.sqrt (A127473 (2 ^ n) : ℝ)

end

end A371524.P155958812300315922

/-! ## A371524.P5264730861850774409

`A218302(n)/A057979(2^n+1)`
-/

namespace A371524.P5264730861850774409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218302 n : ℚ) / (A057979 (2 ^ n + 1) : ℚ)

end

end A371524.P5264730861850774409

/-! ## A371524.P15151485409348742460

`A218302(n)/A004001(A000079(n))`
-/

namespace A371524.P15151485409348742460
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A218302 n : ℚ) / (A004001 (A000079 n).toNat : ℚ)

end

end A371524.P15151485409348742460

/-!
# A371531: a(n) is the multiplicative order of A053669(n) modulo n.

The programs for A371531, there is no canonical definition to state claims against.
-/

/-! ## A371531.P421743303494756216

`A216327(A225531(n))`
-/

namespace A371531.P421743303494756216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216327 (A225531 n).toNat

end

end A371531.P421743303494756216

/-! ## A371531.P12721345456307748846

`A002322(n+1)/A347437(A320056(3*n+4))`
-/

namespace A371531.P12721345456307748846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002322 (n + 1) : ℚ) / (A347437 (A320056 (3 * n + 4)).toNat : ℚ)

end

end A371531.P12721345456307748846

/-! ## A371531.P2013281375932504716

`A002322(n+1)/A033630(A000055(n))`
-/

namespace A371531.P2013281375932504716
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002322 (n + 1) : ℚ) / (A033630 (A000055 n).toNat : ℚ)

end

end A371531.P2013281375932504716

/-! ## A371531.P11016179881615938771

`A002322(n+1)/A003989(A225118(n))`
-/

namespace A371531.P11016179881615938771
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002322 (n + 1) : ℚ) / (A003989 (A225118 n).toNat : ℚ)

end

end A371531.P11016179881615938771

/-! ## A371531.P2900807910072048484

`A086327(A204990(n+1))`
-/

namespace A371531.P2900807910072048484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086327 (A204990 (n + 1)).toNat

end

end A371531.P2900807910072048484

/-!
# A371532: Centered cuboctahedral numbers: the number of integer triples (x,y,z) such that max(|x|,|y|,|z|) <= n and |x|+|y|+|z| <= 2n.

The programs for A371532, the canonical program `A371532.P1408315877249718398` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371532 has offset 0).

The definition of A371532 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371532.P7845122380112326045

`ogf((1+15x+23x^2+x^3)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A371532.P7845122380112326045
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 15, 23, 1] [1, -4, 6, -4, 1] n

end

end A371532.P7845122380112326045

namespace A371532

/-- `ogf((1+15x+23x^2+x^3)/(1-4x+6x^2-4x^3+x^4))` -/
def P7845122380112326045.Spec : Prop :=
  ∀ n, P7845122380112326045.a n = A371532 n

/-- Found by the tactic `generating_function`. -/
theorem P7845122380112326045.correct : P7845122380112326045.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371532, Nat.add_sub_cancel, A371532.P7845122380112326045.a, A371532.P1408315877249718398.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A371532

/-! ## A371532.P17408046310215500097

`(20*n^3+24*n²+10*n+3)/3`
-/

namespace A371532.P17408046310215500097
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (20 * n ^ 3 + 24 * n ^ 2 + 10 * n + 3 : ℚ) / 3

end

end A371532.P17408046310215500097

namespace A371532

/-- `(20*n^3+24*n²+10*n+3)/3` -/
def P17408046310215500097.Spec : Prop :=
  ∀ n, P17408046310215500097.a n = (A371532 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P17408046310215500097.correct : P17408046310215500097.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A371532, Nat.add_sub_cancel, A371532.P17408046310215500097.a, A371532.P1408315877249718398.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A371532, Nat.add_sub_cancel, A371532.P17408046310215500097.a, A371532.P1408315877249718398.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A371532

/-! ## A371532.P1408315877249718398

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=1, a(1)=19, a(2)=93, a(3)=263`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371532

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P1408315877249718398.Spec : Prop :=
  ∀ n, P1408315877249718398.a n = A371532 n

theorem P1408315877249718398.correct : P1408315877249718398.Spec := by
  intro n
  simp only [A371532]

end A371532

/-! ## A371532.P13020027925005115854

`∑[A022145(n)]`
-/

namespace A371532.P13020027925005115854
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022145 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371532.P13020027925005115854

namespace A371532

/-- `∑[A022145(n)]` -/
def P13020027925005115854.Spec : Prop :=
  ∀ n, P13020027925005115854.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13020027925005115854.correct : P13020027925005115854.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P13020027925005115854.f1, A371532.P13020027925005115854.a, A371532.P1408315877249718398.a] [A022145, A022145.P2919200708106353379.a]

end A371532

/-! ## A371532.P8834159189118215986

`∑[A010010(n)-4*n]`
-/

namespace A371532.P8834159189118215986
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010010 n - (4 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371532.P8834159189118215986

namespace A371532

/-- `∑[A010010(n)-4*n]` -/
def P8834159189118215986.Spec : Prop :=
  ∀ n, P8834159189118215986.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8834159189118215986.correct : P8834159189118215986.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P8834159189118215986.f1, A371532.P8834159189118215986.a, A371532.P1408315877249718398.a] [A010010, A010010.P5897698355536724790.a]

end A371532

/-! ## A371532.P9165760691957328612

`A139757(n)+A063523(n)`
-/

namespace A371532.P9165760691957328612
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139757 n + A063523 n

end

end A371532.P9165760691957328612

namespace A371532

/-- `A139757(n)+A063523(n)` -/
def P9165760691957328612.Spec : Prop :=
  ∀ n, P9165760691957328612.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9165760691957328612.correct : P9165760691957328612.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P9165760691957328612.a, A371532.P1408315877249718398.a] [A063523, A063523.P8074895751634320080.a, A139757, A139757.P12680836282204562874.a]

end A371532

/-! ## A371532.P7267492771907969818

`A300758(n)+A168574(n)`
-/

namespace A371532.P7267492771907969818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A300758 n + A168574 n

end

end A371532.P7267492771907969818

namespace A371532

/-- `A300758(n)+A168574(n)` -/
def P7267492771907969818.Spec : Prop :=
  ∀ n, P7267492771907969818.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7267492771907969818.correct : P7267492771907969818.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P7267492771907969818.a, A371532.P1408315877249718398.a] [A168574, A168574.P6229937044706170804.a, A300758, A300758.P12177003143173864216.a]

end A371532

/-! ## A371532.P15495558301252532974

`A188050(n)-A056220(n)`
-/

namespace A371532.P15495558301252532974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188050 n - A056220 n

end

end A371532.P15495558301252532974

namespace A371532

/-- `A188050(n)-A056220(n)` -/
def P15495558301252532974.Spec : Prop :=
  ∀ n, P15495558301252532974.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15495558301252532974.correct : P15495558301252532974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P15495558301252532974.a, A371532.P1408315877249718398.a] [A056220, A056220.P5045014962229294692.a, A188050, A188050.P2437867071037647755.a, A001845, A001845.P9018449198624787926.a, A016755, A016755.P5941101717872313811.a]

end A371532

/-! ## A371532.P1205714681498676750

`A063495(n+1)+A007587(n)`
-/

namespace A371532.P1205714681498676750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063495 (n + 1) + A007587 n

end

end A371532.P1205714681498676750

namespace A371532

/-- `A063495(n+1)+A007587(n)` -/
def P1205714681498676750.Spec : Prop :=
  ∀ n, P1205714681498676750.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1205714681498676750.correct : P1205714681498676750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P1205714681498676750.a, A371532.P1408315877249718398.a] [A007587, A007587.P15660605891021761356.a, A063495, A063495.P9934370336374609921.a]

end A371532

/-! ## A371532.P5799008997771085418

`A100179(n+1)+A045950(n)`
-/

namespace A371532.P5799008997771085418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100179 (n + 1) + A045950 n

end

end A371532.P5799008997771085418

namespace A371532

/-- `A100179(n+1)+A045950(n)` -/
def P5799008997771085418.Spec : Prop :=
  ∀ n, P5799008997771085418.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5799008997771085418.correct : P5799008997771085418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P5799008997771085418.a, A371532.P1408315877249718398.a] [A045950, A045950.P7300917371701113432.a, A100179, A100179.P14615233005988607207.a]

end A371532

/-! ## A371532.P16988174739166977303

`A100187(n+1)+A063521(n)`
-/

namespace A371532.P16988174739166977303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100187 (n + 1) + A063521 n

end

end A371532.P16988174739166977303

namespace A371532

/-- `A100187(n+1)+A063521(n)` -/
def P16988174739166977303.Spec : Prop :=
  ∀ n, P16988174739166977303.a n = A371532 n

end A371532

/-! ## A371532.P16981476859619489550

`A258582(n)+A050492(n+1)`
-/

namespace A371532.P16981476859619489550
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258582 n + A050492 (n + 1)

end

end A371532.P16981476859619489550

namespace A371532

/-- `A258582(n)+A050492(n+1)` -/
def P16981476859619489550.Spec : Prop :=
  ∀ n, P16981476859619489550.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16981476859619489550.correct : P16981476859619489550.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P16981476859619489550.a, A371532.P1408315877249718398.a] [A050492, A050492.P6544951122689102902.a, A258582, A258582.P5851407346329275631.a]

end A371532

/-! ## A371532.P14350482871567785698

`A169711(n+1)+A146298(n)`
-/

namespace A371532.P14350482871567785698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A169711 (n + 1) + A146298 n

end

end A371532.P14350482871567785698

namespace A371532

/-- `A169711(n+1)+A146298(n)` -/
def P14350482871567785698.Spec : Prop :=
  ∀ n, P14350482871567785698.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14350482871567785698.correct : P14350482871567785698.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P14350482871567785698.a, A371532.P1408315877249718398.a] [A146298, A146298.P11485159301145568755.a, A169711, A169711.P3852952923090487921.a, A000292, A000292.P18322089543142633594.a, A000578, A000578.P12162961755414704816.a]

end A371532

/-! ## A371532.P6976153983089591308

`A336288(n+1)+A084367(n)`
-/

namespace A371532.P6976153983089591308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336288 (n + 1) + A084367 n

end

end A371532.P6976153983089591308

namespace A371532

/-- `A336288(n+1)+A084367(n)` -/
def P6976153983089591308.Spec : Prop :=
  ∀ n, P6976153983089591308.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6976153983089591308.correct : P6976153983089591308.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P6976153983089591308.a, A371532.P1408315877249718398.a] [A084367, A084367.P17760541641912809913.a, A336288, A336288.P12097761459921669886.a]

end A371532

/-! ## A371532.P3060965928271897571

`A095265(n+1)-A014105(n)`
-/

namespace A371532.P3060965928271897571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095265 (n + 1) - A014105 n

end

end A371532.P3060965928271897571

namespace A371532

/-- `A095265(n+1)-A014105(n)` -/
def P3060965928271897571.Spec : Prop :=
  ∀ n, P3060965928271897571.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3060965928271897571.correct : P3060965928271897571.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P3060965928271897571.a, A371532.P1408315877249718398.a] [A014105, A014105.P182524374866796289.a, A095265, A095265.P4213372364129457285.a]

end A371532

/-! ## A371532.P14541361018713312962

`A100161(n+1)-A033954(n)`
-/

namespace A371532.P14541361018713312962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100161 (n + 1) - A033954 n

end

end A371532.P14541361018713312962

namespace A371532

/-- `A100161(n+1)-A033954(n)` -/
def P14541361018713312962.Spec : Prop :=
  ∀ n, P14541361018713312962.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14541361018713312962.correct : P14541361018713312962.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P14541361018713312962.a, A371532.P1408315877249718398.a] [A033954, A033954.P6740312584908585872.a, A100161, A100161.P13804008779520357214.a]

end A371532

/-! ## A371532.P15873699859094083139

`A193228(n+1)-A200431(n+1)`
-/

namespace A371532.P15873699859094083139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193228 (n + 1) - A200431 (n + 1)

end

end A371532.P15873699859094083139

namespace A371532

/-- `A193228(n+1)-A200431(n+1)` -/
def P15873699859094083139.Spec : Prop :=
  ∀ n, P15873699859094083139.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15873699859094083139.correct : P15873699859094083139.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P15873699859094083139.a, A371532.P1408315877249718398.a] [A193228, A193228.P3355603474307553126.a, A200431, A200431.P14270568669769682680.a]

end A371532

/-! ## A371532.P9086337495462054636

`A095265(n+1)+n-A046092(n)`
-/

namespace A371532.P9086337495462054636
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A095265 (n + 1) + ((n : ℤ) - A046092 n)

end

end A371532.P9086337495462054636

namespace A371532

/-- `A095265(n+1)+n-A046092(n)` -/
def P9086337495462054636.Spec : Prop :=
  ∀ n, P9086337495462054636.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9086337495462054636.correct : P9086337495462054636.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P9086337495462054636.a, A371532.P1408315877249718398.a] [A046092, A046092.P16411658895297056450.a, A095265, A095265.P4213372364129457285.a]

end A371532

/-! ## A371532.P12198464065847461396

`A193218(n+1)+A006331(n)-A046092(n)`
-/

namespace A371532.P12198464065847461396
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193218 (n + 1) + (A006331 n - A046092 n)

end

end A371532.P12198464065847461396

namespace A371532

/-- `A193218(n+1)+A006331(n)-A046092(n)` -/
def P12198464065847461396.Spec : Prop :=
  ∀ n, P12198464065847461396.a n = A371532 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12198464065847461396.correct : P12198464065847461396.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371532] [A371532.P12198464065847461396.a, A371532.P1408315877249718398.a] [A006331, A006331.P17861476964948562924.a, A046092, A046092.P16411658895297056450.a, A193218, A193218.P10662141217646071315.a]

end A371532

/-! ## A371532.P4058132866054886939

`A203552(Δ[n²])-n`
-/

namespace A371532.P4058132866054886939
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203552 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat - (n : ℤ)

end

end A371532.P4058132866054886939

namespace A371532

/-- `A203552(Δ[n²])-n` -/
def P4058132866054886939.Spec : Prop :=
  ∀ n, P4058132866054886939.a n = A371532 n

end A371532

/-!
# A371533: Numbers k such that A001227(2*k) = A001222(2*k).

The programs for A371533, the canonical program `A371533.P15110129469889322330` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371533 has offset 1).

The definition of A371533 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2397 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371533.P15110129469889322330

`eq[A001227(n+1), A073093(n+1)]+1`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371533

/-- `eq[A001227(n+1), A073093(n+1)]+1` -/
def P15110129469889322330.Spec : Prop :=
  ∀ n, (P15110129469889322330.a n : ℤ) = A371533 (n + 1)

theorem P15110129469889322330.correct : P15110129469889322330.Spec := by
  intro n
  simp only [A371533, Nat.add_sub_cancel]

end A371533

/-! ## A371533.P12703216538662847800

`eq[A001222(n+1)+1, A001227(n+1)]+1`
-/

namespace A371533.P12703216538662847800
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1) + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A371533.P12703216538662847800

namespace A371533

/-- `eq[A001222(n+1)+1, A001227(n+1)]+1` -/
def P12703216538662847800.Spec : Prop :=
  ∀ n, (P12703216538662847800.a n : ℤ) = A371533 (n + 1)

end A371533

/-! ## A371533.P15835565374019507027

`A003602(eq[A001222(n+1), A001227(n+1)])`
-/

namespace A371533.P15835565374019507027
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003602 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A371533.P15835565374019507027

namespace A371533

/-- `A003602(eq[A001222(n+1), A001227(n+1)])` -/
def P15835565374019507027.Spec : Prop :=
  ∀ n, P15835565374019507027.a n = A371533 (n + 1)

end A371533

/-! ## A371533.P12613831342560617932

`A008619(eq[A001222(n+1), A001227(n+1)])`
-/

namespace A371533.P12613831342560617932
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A371533.P12613831342560617932

namespace A371533

/-- `A008619(eq[A001222(n+1), A001227(n+1)])` -/
def P12613831342560617932.Spec : Prop :=
  ∀ n, P12613831342560617932.a n = A371533 (n + 1)

end A371533

/-! ## A371533.P15272410302334791714

`A220466(eq[A001222(n+1), A001227(n+1)])`
-/

namespace A371533.P15272410302334791714
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001227 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220466 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A371533.P15272410302334791714

namespace A371533

/-- `A220466(eq[A001222(n+1), A001227(n+1)])` -/
def P15272410302334791714.Spec : Prop :=
  ∀ n, P15272410302334791714.a n = A371533 (n + 1)

end A371533

/-!
# A371536: a(n) is the number of unobscured pentagons remaining after completing step n.

The programs for A371536, there is no canonical definition to state claims against.
-/

/-! ## A371536.P11814698356838997132

`∑[(n-1)²*n²]+col(n)+1`
-/

namespace A371536.P11814698356838997132
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) ^ 2 * (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A371536.P11814698356838997132

/-!
# A371537: G.f. A(x) satisfies A(x) = (1 + x*A(x)^3 / (1+x))^2.

The programs for A371537, there is no canonical definition to state claims against.
-/

/-! ## A371537.P17024114917762399086

`A130823(A371585(n))+n`
-/

namespace A371537.P17024114917762399086
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130823 (A371585 n).toNat + (n : ℤ)

end

end A371537.P17024114917762399086

/-!
# A371538: G.f. A(x) satisfies A(x) = (1 + x*A(x)^2 / (1+x))^3.

The programs for A371538, there is no canonical definition to state claims against.
-/

/-! ## A371538.P14831615732959247768

`∑[A026741(A340895(n+1))]`
-/

namespace A371538.P14831615732959247768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A340895 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371538.P14831615732959247768

/-!
# A371539: G.f. A(x) satisfies A(x) = (1 + x*A(x)^(3/2) / (1+x))^4.

The programs for A371539, there is no canonical definition to state claims against.
-/

/-! ## A371539.P7384225743829086645

`A376514(A135884(n))+A135884(n)`
-/

namespace A371539.P7384225743829086645
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376514 (A135884 n).toNat + A135884 n

end

end A371539.P7384225743829086645

/-!
# A371542: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1+x))^3.

The programs for A371542, there is no canonical definition to state claims against.
-/

/-! ## A371542.P12221400980519308295

`A127897(1+n)+A127897(n)`
-/

namespace A371542.P12221400980519308295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127897 (1 + n) + A127897 n

end

end A371542.P12221400980519308295

/-! ## A371542.P12933445517132281252

`A048865(A362338(n)+A318745(3*(n+1)))`
-/

namespace A371542.P12933445517132281252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048865 (A362338 n + A318745 (3 * (n + 1))).toNat

end

end A371542.P12933445517132281252

/-!
# A371543: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1+x))^4.

The programs for A371543, there is no canonical definition to state claims against.
-/

/-! ## A371543.P2837173679967796598

`∑{#}[n, A371545(#)*A371545(n-#)]`
-/

namespace A371543.P2837173679967796598
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A371545 k * A371545 (n - k)

end

end A371543.P2837173679967796598

/-!
# A371544: G.f. A(x) satisfies A(x) = (1 + x*A(x) / (1+x))^5.

The programs for A371544, there is no canonical definition to state claims against.
-/

/-! ## A371544.P1110973402532322288

`A261776(∑[A190877(n)]²)`
-/

namespace A371544.P1110973402532322288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190877 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261776 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A371544.P1110973402532322288

/-!
# A371545: G.f. A(x) satisfies A(x) = (1 + x*A(x)^2 / (1+x))^2.

The programs for A371545, there is no canonical definition to state claims against.
-/

/-! ## A371545.P16978553912700945899

`A008619(A386793(n))-n`
-/

namespace A371545.P16978553912700945899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A386793 n).toNat - (n : ℤ)

end

end A371545.P16978553912700945899

/-! ## A371545.P18093924985721630888

`A034887(A081085(n)+A000110(n))`
-/

namespace A371545.P18093924985721630888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034887 (A081085 n + A000110 n).toNat

end

end A371545.P18093924985721630888

/-!
# A371546: Expansion of e.g.f. Product_{k>=1} 1 / (1 - 2*x^k/k!).

The programs for A371546, there is no canonical definition to state claims against.
-/

/-! ## A371546.P6744093853427065989

`A341270(A229183(n))`
-/

namespace A371546.P6744093853427065989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A341270 (A229183 n).toNat

end

end A371546.P6744093853427065989

/-!
# A371547: Expansion of e.g.f. Product_{k>=1} 1 / (1 - 2*x^k/k).

The programs for A371547, there is no canonical definition to state claims against.
-/

/-! ## A371547.P13339157460366160249

`A115392(A047863(n))`
-/

namespace A371547.P13339157460366160249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115392 (A047863 n).toNat

end

end A371547.P13339157460366160249

/-!
# A371548: Expansion of e.g.f. Product_{k>=1} (1 + 2*x^k/k).

The programs for A371548, there is no canonical definition to state claims against.
-/

/-! ## A371548.P13948602465807718106

`∏{e}[A280607(n), #+1]*A004251(n)`
-/

namespace A371548.P13948602465807718106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A280607 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1) : ℕ) : ℤ) * A004251 n

end

end A371548.P13948602465807718106

/-! ## A371548.P13528555650956398363

`A014420(A007840(n+1))*A056323(n)`
-/

namespace A371548.P13528555650956398363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014420 (A007840 (n + 1)).toNat * A056323 n

end

end A371548.P13528555650956398363

/-!
# A371549: Expansion of e.g.f. Product_{k>=1} 1 / (1 - mu(k)^2*x^k/k!).

The programs for A371549, there is no canonical definition to state claims against.
-/

/-! ## A371549.P4425729332748968901

`floor((A325160(A005651(n)+1)+1)/2)`
-/

namespace A371549.P4425729332748968901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A325160 (A005651 n + 1).toNat + 1 : ℚ) / 2⌋

end

end A371549.P4425729332748968901

/-! ## A371549.P6066417642141276846

`ceil(sqrt(∑{#}[A367062(n), #]))`
-/

namespace A371549.P6066417642141276846
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367062 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt ((∑ k ∈ Finset.range (f1 n + 1).toNat, k : ℕ) : ℝ)⌉

end

end A371549.P6066417642141276846

/-!
# A371553: Consider primitive pairs of integers (b, c) with b > 0 such that x^5 + b*x + c = 0 is irreducible and solvable by radicals: sequence gives values of b.

The programs for A371553, there is no canonical definition to state claims against.
-/

/-! ## A371553.P17831926478617076173

`A036787(A010096(2*n+3)+A005806(n))`
-/

namespace A371553.P17831926478617076173
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036787 (A010096 (2 * n + 3) + A005806 n).toNat

end

end A371553.P17831926478617076173

/-!
# A371555: Smallest position m such that A005350(m)=n.

The programs for A371555, the canonical program `A371555.P5987069403971246968` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371555 has offset 1).

The definition of A371555 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3997 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A371555.P5987069403971246968

`fp[A005350(n+1)]+1`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A371555

/-- `fp[A005350(n+1)]+1` -/
def P5987069403971246968.Spec : Prop :=
  ∀ n, (P5987069403971246968.a n : ℤ) = A371555 (n + 1)

theorem P5987069403971246968.correct : P5987069403971246968.Spec := by
  intro n
  simp only [A371555, Nat.add_sub_cancel]

end A371555

/-! ## A371555.P9349149909519898163

`A028260(n+1)+A011684(A026383(n))`
-/

namespace A371555.P9349149909519898163
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028260 (n + 1) + A011684 (A026383 n).toNat

end

end A371555.P9349149909519898163

namespace A371555

/-- `A028260(n+1)+A011684(A026383(n))` -/
def P9349149909519898163.Spec : Prop :=
  ∀ n, P9349149909519898163.a n = A371555 (n + 1)

end A371555

/-! ## A371555.P17676891458412768537

`A377191(A000045(n))+A028260(n+1)`
-/

namespace A371555.P17676891458412768537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377191 (A000045 n).toNat + A028260 (n + 1)

end

end A371555.P17676891458412768537

namespace A371555

/-- `A377191(A000045(n))+A028260(n+1)` -/
def P17676891458412768537.Spec : Prop :=
  ∀ n, P17676891458412768537.a n = A371555 (n + 1)

end A371555

/-! ## A371555.P9463273802438054026

`A388974(A095579(n))+A028260(n+1)`
-/

namespace A371555.P9463273802438054026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A388974 (A095579 n).toNat + A028260 (n + 1)

end

end A371555.P9463273802438054026

namespace A371555

/-- `A388974(A095579(n))+A028260(n+1)` -/
def P9463273802438054026.Spec : Prop :=
  ∀ n, P9463273802438054026.a n = A371555 (n + 1)

end A371555

/-! ## A371555.P15273555257586357012

`A143731(A292623(n+1))+A028260(n+1)`
-/

namespace A371555.P15273555257586357012
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143731 (A292623 (n + 1)).toNat + A028260 (n + 1)

end

end A371555.P15273555257586357012

namespace A371555

/-- `A143731(A292623(n+1))+A028260(n+1)` -/
def P15273555257586357012.Spec : Prop :=
  ∀ n, P15273555257586357012.a n = A371555 (n + 1)

end A371555

/-!
# A371556: Table read by rows: row n is the unique primitive Pythagorean quadruple (a,b,c,d) such that (a + b + c - d)/2 = 2^n - 1 and a = b = 2^n.

The programs for A371556, the canonical program `A371556.P3183427777939550428` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371556 has offset 2).

The definition of A371556 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371556.P3183427777939550428

`ogf((4+8x+15x^2+24x^3+4x^4-16x^5-34x^6-64x^7-48x^8-32x^9-24x^10)/(1+x+x^2+x^3-6x^4-6x^5-6x^6-6x^7+8x^8+8x^9+8x^10+8x^11))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371556

/-- `ogf((4+8x+15x^2+24x^3+4x^4-16x^5-34x^6-64x^7-48x^8-32x^9-24x^10)/(1+x+x^2+x^3-6x^4-6x^5-6x^6-6x^7+8x^8+8x^9+8x^10+8x^11))` -/
def P3183427777939550428.Spec : Prop :=
  ∀ n, P3183427777939550428.a n = A371556 (n + 2)

theorem P3183427777939550428.correct : P3183427777939550428.Spec := by
  intro n
  simp only [A371556, Nat.add_sub_cancel]

end A371556

/-!
# A371559: Table read by rows: row n is the unique primitive Pythagorean quadruple (a,b,c,d) such that (a + b + c - d)/2 = n and b - a = d - c = 1.

The programs for A371559, the canonical program `A371559.P3485523917215046762` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371559 has offset 1).

The definition of A371559 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371559.P3485523917215046762

`ogf((1+x+x^2+2x^3-3x^4-2x^7+2x^8-x^9+x^10)/(1-x+x^2-x^3-2x^4+2x^5-2x^6+2x^7+x^8-x^9+x^10-x^11))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371559

/-- `ogf((1+x+x^2+2x^3-3x^4-2x^7+2x^8-x^9+x^10)/(1-x+x^2-x^3-2x^4+2x^5-2x^6+2x^7+x^8-x^9+x^10-x^11))` -/
def P3485523917215046762.Spec : Prop :=
  ∀ n, P3485523917215046762.a n = A371559 (n + 1)

theorem P3485523917215046762.correct : P3485523917215046762.Spec := by
  intro n
  simp only [A371559, Nat.add_sub_cancel]

end A371559

/-!
# A371560: a(n) = n!*(n+1)!^3.

The programs for A371560, the canonical program `A371560.P15193168940123636728` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371560 has offset 0).

The definition of A371560 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n!*(n+1)!^3` (program `A371560.P15193168940123636728`, by `A371560.P15193168940123636728.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A371560.P15193168940123636728

`n!*(n+1)!^3`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371560

/-- `n!*(n+1)!^3` -/
def P15193168940123636728.Spec : Prop :=
  ∀ n, (P15193168940123636728.a n : ℤ) = A371560 n

theorem P15193168940123636728.correct : P15193168940123636728.Spec := by
  intro n
  simp only [A371560]

end A371560

/-! ## A371560.P1645518651489982443

`(n+1)*((n+1)*n!²)²`
-/

namespace A371560.P1645518651489982443
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * ((n + 1) * Nat.factorial n ^ 2) ^ 2

end

end A371560.P1645518651489982443

namespace A371560

/-- `(n+1)*((n+1)*n!²)²` -/
def P1645518651489982443.Spec : Prop :=
  ∀ n, (P1645518651489982443.a n : ℤ) = A371560 n

/-- Found by the tactic `unfold_norm_num`. -/
theorem P1645518651489982443.correct : P1645518651489982443.Spec := by
  intro n
  simp only [A371560, Nat.add_sub_cancel, A371560.P1645518651489982443.a, A371560.P15193168940123636728.a, SequenceMachineLib.memo_apply]
  try norm_num [Nat.choose_two_right, Nat.factorial]
  try ring_nf

end A371560

/-! ## A371560.P3656640246102446157

`n*a(n-1)*Δ[∑[n]²]` with `a(0)=1`
-/

namespace A371560.P3656640246102446157
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) * (a (n - 1) * ((f1 (n + 1) : ℤ) - (f1 n : ℤ)))

end

end A371560.P3656640246102446157

namespace A371560

/-- `n*a(n-1)*Δ[∑[n]²]` -/
def P3656640246102446157.Spec : Prop :=
  ∀ n, P3656640246102446157.a n = A371560 n

end A371560

/-! ## A371560.P8974357649268553269

`n*(1+n)^3*a(n-1)` with `a(0)=1`
-/

namespace A371560.P8974357649268553269
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  n * (1 + n) ^ 3 * a (n - 1)

end

end A371560.P8974357649268553269

namespace A371560

/-- `n*(1+n)^3*a(n-1)` -/
def P8974357649268553269.Spec : Prop :=
  ∀ n, (P8974357649268553269.a n : ℤ) = A371560 n

end A371560

/-! ## A371560.P5855917012877164221

`2*(n+1)²*a(n-1)*∑[n]` with `a(0)=1`
-/

namespace A371560.P5855917012877164221
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  2 * (n + 1) ^ 2 * a (n - 1) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A371560.P5855917012877164221

namespace A371560

/-- `2*(n+1)²*a(n-1)*∑[n]` -/
def P5855917012877164221.Spec : Prop :=
  ∀ n, (P5855917012877164221.a n : ℤ) = A371560 n

end A371560

/-!
# A371561: Numbers with multiplicative digital root of 5 that are free of 1s and have their digits in ascending order.

The programs for A371561, there is no canonical definition to state claims against.
-/

/-! ## A371561.P7470354035286561099

`∩[A034052(n+1), A318276(n+1)]`
-/

namespace A371561.P7470354035286561099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034052 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371561.P7470354035286561099

/-! ## A371561.P8865997767047914954

`∩[A051807(n+1), A318276(n+1)]`
-/

namespace A371561.P8865997767047914954
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051807 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371561.P8865997767047914954

/-! ## A371561.P6734743367948787384

`∩[A318276(n+1), A092454(n)]`
-/

namespace A371561.P6734743367948787384
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318276 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092454 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371561.P6734743367948787384

/-! ## A371561.P7187764010537765011

`∩[A092454(n), A333955(n+1)]`
-/

namespace A371561.P7187764010537765011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092454 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333955 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371561.P7187764010537765011

/-! ## A371561.P3786149728169330789

`∩[A011535(n+1), A318276(n+1)]`
-/

namespace A371561.P3786149728169330789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011535 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318276 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371561.P3786149728169330789

/-!
# A371562: G.f. A(x) satisfies A(x) = 1 + x/A(x)^3 * (1 + A(x)^5).

The programs for A371562, there is no canonical definition to state claims against.
-/

/-! ## A371562.P13457813108782238603

`A319997(or(n, A108800(n)))`
-/

namespace A371562.P13457813108782238603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A319997 (Int.lor (n : ℤ) (A108800 n)).toNat

end

end A371562.P13457813108782238603

/-!
# A371564: Number of binary strings of length n which have more 01 than 00 substrings.

The programs for A371564, there is no canonical definition to state claims against.
-/

/-! ## A371564.P1865084422272725750

`2*a(n-1)-A163493(n)+A163493(n-1)+A163493(n-2)+A370048(n-2)` with `a(0)=0, a(1)=0`
-/

namespace A371564.P1865084422272725750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0] fun n a =>
  2 * a (n - 1) - A163493 n + A163493 (n - 1) + A163493 (n - 2) + A370048 (n - 2)

end

end A371564.P1865084422272725750

/-! ## A371564.P7265708225503415170

`2^n-A163493(n)-A371358(n)`
-/

namespace A371564.P7265708225503415170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ n : ℤ) - A163493 n - A371358 n

end

end A371564.P7265708225503415170

/-! ## A371564.P17776160447732256735

`A000079(n)-(A371358(n)+A163493(n))`
-/

namespace A371564.P17776160447732256735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n - (A371358 n + A163493 n)

end

end A371564.P17776160447732256735

/-! ## A371564.P7112016494123417613

`record[A048767(n+1)]-(A371358(n)+A163493(n))`
-/

namespace A371564.P7112016494123417613
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048767 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (A371358 n + A163493 n)

end

end A371564.P7112016494123417613

/-! ## A371564.P12944285529894531517

`record[A076736(n+1)]-(A371358(n)+A163493(n))`
-/

namespace A371564.P12944285529894531517
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076736 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) - (A371358 n + A163493 n)

end

end A371564.P12944285529894531517

/-!
# A371566: Primes p such that x^5 - x^4 - x^3 - x^2 - x - 1 is irreducible (mod p).

The programs for A371566, there is no canonical definition to state claims against.
-/

/-! ## A371566.P10952508246544575671

`∩[A106284(n+1), A106309(n+1)]`
-/

namespace A371566.P10952508246544575671
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106284 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106309 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371566.P10952508246544575671

/-!
# A371568: Array read by ascending antidiagonals: A(n, k) is the number of paths of length k in Z^n from the origin to points such that x1+x2+...+xn = k with x1,...,xn > 0.

The programs for A371568, there is no canonical definition to state claims against.
-/

/-! ## A371568.P17617554742031377753

`(A328192(T(n-1,k))+1)*(T(n-2,k-1)+T(n-1,k-1))` with `a(0)=1`
-/

namespace A371568.P17617554742031377753
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (A328192 (SequenceMachineLib.triUp a n).toNat + 1) * (SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n)

end

end A371568.P17617554742031377753

/-! ## A371568.P1955827993374022228

`A050724(A105868(n)+1)`
-/

namespace A371568.P1955827993374022228
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050724 (A105868 n + 1).toNat

end

end A371568.P1955827993374022228

/-! ## A371568.P4463026187119943739

`A028930(A399142(n+2))`
-/

namespace A371568.P4463026187119943739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028930 (A399142 (n + 2)).toNat

end

end A371568.P4463026187119943739

/-! ## A371568.P16852405358919124524

`A105868(n)+A010893(A024462(n))`
-/

namespace A371568.P16852405358919124524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105868 n + A010893 ((A024462 n).toNat + 13)

end

end A371568.P16852405358919124524

/-! ## A371568.P2399060527410917670

`or(A089233(A060455(n)), A105868(n))`
-/

namespace A371568.P2399060527410917670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A089233 (A060455 n).toNat) (A105868 n)

end

end A371568.P2399060527410917670

/-!
# A371571: Irregular triangle read by rows: row n lists the 1-based positions (starting from the left) of zeros in the binary expansion of n, or 0 if the binary expansion of n contains only ones.

The programs for A371571, there is no canonical definition to state claims against.
-/

/-! ## A371571.P5012338724663023050

`A105783(A153918(n))`
-/

namespace A371571.P5012338724663023050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105783 (A153918 n).toNat

end

end A371571.P5012338724663023050

/-! ## A371571.P5498071842357806240

`A333628(A244052(n+1)+2)`
-/

namespace A371571.P5498071842357806240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333628 (A244052 (n + 1) + 2).toNat

end

end A371571.P5498071842357806240

/-!
# A371572: Irregular triangle read by rows: row n lists the 1-based positions (starting from the left) of ones in the binary expansion of n, with row 0 = 0.

The programs for A371572, there is no canonical definition to state claims against.
-/

/-! ## A371572.P12229204852325568637

`A371883(Δ[A374631(n+2)])`
-/

namespace A371572.P12229204852325568637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A374631 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371883 (f1 (n + 1) - f1 n).toNat

end

end A371572.P12229204852325568637

/-! ## A371572.P10459241408975693305

`A357180((n+3)*A163352(n))`
-/

namespace A371572.P10459241408975693305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357180 ((n + 3 : ℤ) * A163352 n).toNat

end

end A371572.P10459241408975693305

/-! ## A371572.P1807837302510984794

`A384212(A187829(n+1)+A007094(n))`
-/

namespace A371572.P1807837302510984794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A384212 (A187829 (n + 1) + A007094 n).toNat

end

end A371572.P1807837302510984794

/-! ## A371572.P577958457745390104

`A257990(A301554(n)+A163077(n+1))`
-/

namespace A371572.P577958457745390104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257990 (A301554 n + A163077 (n + 1)).toNat

end

end A371572.P577958457745390104

/-! ## A371572.P11794661320040076566

`A357137(A029931(n)*A295935(n+1))`
-/

namespace A371572.P11794661320040076566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A357137 (A029931 n * A295935 (n + 1)).toNat

end

end A371572.P11794661320040076566

/-!
# A371573: a(n) = lcm(A020639(n), A032742(n)).

The programs for A371573, the canonical program `A371573.P10360208169358874223` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371573 has offset 1).

The definition of A371573 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371573.P10360208169358874223

`lcm(A020639(n+1), A032742(n+1))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A371573

/-- `lcm(A020639(n+1), A032742(n+1))` -/
def P10360208169358874223.Spec : Prop :=
  ∀ n, (P10360208169358874223.a n : ℤ) = A371573 (n + 1)

theorem P10360208169358874223.correct : P10360208169358874223.Spec := by
  intro n
  simp only [A371573, Nat.add_sub_cancel]

end A371573

/-! ## A371573.P9872035655047437277

`lcm(∏{p}[n+1, #], A032742(n+1))`
-/

namespace A371573.P9872035655047437277
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℤ) (A032742 (n + 1))

end

end A371573.P9872035655047437277

namespace A371573

/-- `lcm(∏{p}[n+1, #], A032742(n+1))` -/
def P9872035655047437277.Spec : Prop :=
  ∀ n, (P9872035655047437277.a n : ℤ) = A371573 (n + 1)

end A371573

/-! ## A371573.P9436650177485846646

`A032742(n+1)*A126773(n+1)`
-/

namespace A371573.P9436650177485846646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (n + 1) * A126773 (n + 1)

end

end A371573.P9436650177485846646

namespace A371573

/-- `A032742(n+1)*A126773(n+1)` -/
def P9436650177485846646.Spec : Prop :=
  ∀ n, P9436650177485846646.a n = A371573 (n + 1)

end A371573

/-! ## A371573.P11685455056786009904

`(n+1)/A087039(A028233(n+1))`
-/

namespace A371573.P11685455056786009904
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A087039 (A028233 (n + 1)).toNat : ℚ)

end

end A371573.P11685455056786009904

namespace A371573

/-- `(n+1)/A087039(A028233(n+1))` -/
def P11685455056786009904.Spec : Prop :=
  ∀ n, P11685455056786009904.a n = (A371573 (n + 1) : ℚ)

end A371573

/-! ## A371573.P16140209343277563591

`(n+1)/A014673(A323130(n+1))`
-/

namespace A371573.P16140209343277563591
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (A014673 (A323130 (n + 1)).toNat : ℚ)

end

end A371573.P16140209343277563591

namespace A371573

/-- `(n+1)/A014673(A323130(n+1))` -/
def P16140209343277563591.Spec : Prop :=
  ∀ n, P16140209343277563591.a n = (A371573 (n + 1) : ℚ)

end A371573

/-! ## A371573.P7130643535667498829

`lcm(A007913(n+1), A032742(n+1))`
-/

namespace A371573.P7130643535667498829
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007913 (n + 1)) (A032742 (n + 1))

end

end A371573.P7130643535667498829

namespace A371573

/-- `lcm(A007913(n+1), A032742(n+1))` -/
def P7130643535667498829.Spec : Prop :=
  ∀ n, (P7130643535667498829.a n : ℤ) = A371573 (n + 1)

end A371573

/-! ## A371573.P15044538758352061276

`lcm(A007947(n+1), A063928(n+1))`
-/

namespace A371573.P15044538758352061276
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007947 (n + 1)) (A063928 (n + 1))

end

end A371573.P15044538758352061276

namespace A371573

/-- `lcm(A007947(n+1), A063928(n+1))` -/
def P15044538758352061276.Spec : Prop :=
  ∀ n, (P15044538758352061276.a n : ℤ) = A371573 (n + 1)

end A371573

/-! ## A371573.P12934995622139964649

`lcm(A015052(n+1), A117818(n+1))`
-/

namespace A371573.P12934995622139964649
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A015052 (n + 1)) (A117818 (n + 1))

end

end A371573.P12934995622139964649

namespace A371573

/-- `lcm(A015052(n+1), A117818(n+1))` -/
def P12934995622139964649.Spec : Prop :=
  ∀ n, (P12934995622139964649.a n : ℤ) = A371573 (n + 1)

end A371573

/-! ## A371573.P5594430687064204651

`A322982((n+1)*A126773(n+1))`
-/

namespace A371573.P5594430687064204651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322982 ((n + 1 : ℤ) * A126773 (n + 1)).toNat

end

end A371573.P5594430687064204651

namespace A371573

/-- `A322982((n+1)*A126773(n+1))` -/
def P5594430687064204651.Spec : Prop :=
  ∀ n, P5594430687064204651.a n = A371573 (n + 1)

end A371573

/-! ## A371573.P12385745304856805796

`A032742((n+1)*A126773(n+1))`
-/

namespace A371573.P12385745304856805796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 ((n + 1 : ℤ) * A126773 (n + 1)).toNat

end

end A371573.P12385745304856805796

namespace A371573

/-- `A032742((n+1)*A126773(n+1))` -/
def P12385745304856805796.Spec : Prop :=
  ∀ n, P12385745304856805796.a n = A371573 (n + 1)

end A371573

/-!
# A371574: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) * (1 + x*A(x)) )^2.

The programs for A371574, there is no canonical definition to state claims against.
-/

/-! ## A371574.P17655912091740562961

`A004526(2*A371586(n))`
-/

namespace A371574.P17655912091740562961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (2 * A371586 n).toNat

end

end A371574.P17655912091740562961

/-!
# A371575: G.f. satisfies A(x) = ( 1 + x*A(x)^3 * (1 + x*A(x)) )^2.

The programs for A371575, there is no canonical definition to state claims against.
-/

/-! ## A371575.P11071672694982846884

`A379721(A007556(n))+n`
-/

namespace A371575.P11071672694982846884
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379721 (A007556 n).toNat + (n : ℤ)

end

end A371575.P11071672694982846884

/-!
# A371576: G.f. satisfies A(x) = ( 1 + x*A(x)^(3/2) * (1 + x) )^2.

The programs for A371576, the canonical program `A371576.P9903618348396099888` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371576 has offset 0).

The definition of A371576 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371576.P9903618348396099888

`2*∑{#}[n, C(3*#+2, #)*C(#, n-#)/(3*#+2)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371576

/-- `2*∑{#}[n, C(3*#+2, #)*C(#, n-#)/(3*#+2)]` -/
def P9903618348396099888.Spec : Prop :=
  ∀ n, P9903618348396099888.a n = (A371576 n : ℚ)

end A371576

/-! ## A371576.P9963150617257315975

`A378323(∑[n+3])`
-/

namespace A371576.P9963150617257315975
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378323 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A371576.P9963150617257315975

namespace A371576

/-- `A378323(∑[n+3])` -/
def P9963150617257315975.Spec : Prop :=
  ∀ n, P9963150617257315975.a n = A371576 n

end A371576

/-! ## A371576.P17472775965098701307

`A379173(n)-a(n-1)` with `a(0)=1`
-/

namespace A371576.P17472775965098701307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A379173 n - a (n - 1)

end

end A371576.P17472775965098701307

namespace A371576

/-- `A379173(n)-a(n-1)` -/
def P17472775965098701307.Spec : Prop :=
  ∀ n, P17472775965098701307.a n = A371576 n

end A371576

/-! ## A371576.P15721313567336397603

`record[A243148(n+2)*A378323(n)]`
-/

namespace A371576.P15721313567336397603
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243148 (n + 2) * A378323 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371576.P15721313567336397603

namespace A371576

/-- `record[A243148(n+2)*A378323(n)]` -/
def P15721313567336397603.Spec : Prop :=
  ∀ n, P15721313567336397603.a n = A371576 n

end A371576

/-! ## A371576.P10296333912124809140

`record[A378323(n)/A080247(n+2)]`
-/

namespace A371576.P10296333912124809140
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A378323 n : ℚ) / (A080247 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371576.P10296333912124809140

namespace A371576

/-- `record[A378323(n)/A080247(n+2)]` -/
def P10296333912124809140.Spec : Prop :=
  ∀ n, P10296333912124809140.a n = (A371576 n : ℚ)

end A371576

/-! ## A371576.P2165204531172344566

`∑{#}[n, A364475(#)*A364475(n-#)]`
-/

namespace A371576.P2165204531172344566
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A364475 k * A364475 (n - k)

end

end A371576.P2165204531172344566

namespace A371576

/-- `∑{#}[n, A364475(#)*A364475(n-#)]` -/
def P2165204531172344566.Spec : Prop :=
  ∀ n, P2165204531172344566.a n = A371576 n

end A371576

/-!
# A371577: G.f. satisfies A(x) = ( 1 + x*A(x)^2 * (1 + x) )^2.

The programs for A371577, the canonical program `A371577.P13258983095203193719` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371577 has offset 0).

The definition of A371577 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371577.P13258983095203193719

`∑{#}[n, C(4*#+2, #)*C(#, n-#)/(2*#+1)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371577

/-- `∑{#}[n, C(4*#+2, #)*C(#, n-#)/(2*#+1)]` -/
def P13258983095203193719.Spec : Prop :=
  ∀ n, P13258983095203193719.a n = (A371577 n : ℚ)

end A371577

/-!
# A371578: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) * (1 + x) )^2.

The programs for A371578, the canonical program `A371578.P15348479334002910476` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371578 has offset 0).

The definition of A371578 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371578.P15348479334002910476

`2*∑{#}[n, C(5*#+2, #)*C(#, n-#)/(5*#+2)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371578

/-- `2*∑{#}[n, C(5*#+2, #)*C(#, n-#)/(5*#+2)]` -/
def P15348479334002910476.Spec : Prop :=
  ∀ n, P15348479334002910476.a n = (A371578 n : ℚ)

end A371578

/-!
# A371579: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) * (1 + x*A(x))^2 )^2.

The programs for A371579, there is no canonical definition to state claims against.
-/

/-! ## A371579.P6996457608591034123

`A048103(A303203(n))`
-/

namespace A371579.P6996457608591034123
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048103 (A303203 n).toNat

end

end A371579.P6996457608591034123

/-!
# A371580: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) * (1 + x)^2 )^2.

The programs for A371580, the canonical program `A371580.P11981800318908504997` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371580 has offset 0).

The definition of A371580 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371580.P11981800318908504997

`2*∑{#}[n, C(5*#+2, #)*C(2*#, n-#)/(5*#+2)]`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371580

/-- `2*∑{#}[n, C(5*#+2, #)*C(2*#, n-#)/(5*#+2)]` -/
def P11981800318908504997.Spec : Prop :=
  ∀ n, P11981800318908504997.a n = (A371580 n : ℚ)

end A371580

/-!
# A371581: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) / (1 - x*A(x)) )^2.

The programs for A371581, there is no canonical definition to state claims against.
-/

/-! ## A371581.P15337729468403878108

`A194963(A143363(2*n+1)-n)`
-/

namespace A371581.P15337729468403878108
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A194963 (A143363 (2 * n + 1) - (n : ℤ)).toNat

end

end A371581.P15337729468403878108

/-!
# A371582: G.f. satisfies A(x) = ( 1 + x*A(x)^3 / (1 - x*A(x)) )^2.

The programs for A371582, there is no canonical definition to state claims against.
-/

/-! ## A371582.P464713002949057961

`A000015(A333331(n+1))-n`
-/

namespace A371582.P464713002949057961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A333331 (n + 1)).toNat - (n : ℤ)

end

end A371582.P464713002949057961

/-!
# A371583: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) / (1 - x) )^2.

The programs for A371583, there is no canonical definition to state claims against.
-/

/-! ## A371583.P17869986732572636404

`A187186(A120996(n)+2)`
-/

namespace A371583.P17869986732572636404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187186 (A120996 n + 2).toNat

end

end A371583.P17869986732572636404

/-!
# A371584: G.f. satisfies A(x) = ( 1 + x*A(x)^(5/2) / (1 - x*A(x))^2 )^2.

The programs for A371584, there is no canonical definition to state claims against.
-/

/-! ## A371584.P13685308558557750312

`A179983(A399972(n+1))-n`
-/

namespace A371584.P13685308558557750312
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (A399972 (n + 1)).toNat - (n : ℤ)

end

end A371584.P13685308558557750312

/-!
# A371586: G.f. satisfies A(x) = ( 1 + x*A(x)^2 * (1 + x*A(x)^2)^2 )^2.

The programs for A371586, there is no canonical definition to state claims against.
-/

/-! ## A371586.P8121371381372810876

`A371574(n)-A152669(A092866(n+4))`
-/

namespace A371586.P8121371381372810876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371574 n - A152669 (A092866 (n + 4)).toNat

end

end A371586.P8121371381372810876

/-!
# A371587: a(n) is the number of integers m from 1 to n inclusive such that m^m is a cube.

The programs for A371587, the canonical program `A371587.P7299556252905610883` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371587 has offset 1).

The definition of A371587 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371587.P7299556252905610883

`floor((n+1)/3)+floor((n+1)^(1/3))-floor((n+1)^(1/3)/3)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371587

/-- `floor((n+1)/3)+floor((n+1)^(1/3))-floor((n+1)^(1/3)/3)` -/
def P7299556252905610883.Spec : Prop :=
  ∀ n, P7299556252905610883.a n = A371587 (n + 1)

theorem P7299556252905610883.correct : P7299556252905610883.Spec := by
  intro n
  simp only [A371587, Nat.add_sub_cancel]

end A371587

/-! ## A371587.P16709124902621308048

`∑[char[A376279(1+n)-1]]`
-/

namespace A371587.P16709124902621308048
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A376279 (1 + n) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371587.P16709124902621308048

namespace A371587

/-- `∑[char[A376279(1+n)-1]]` -/
def P16709124902621308048.Spec : Prop :=
  ∀ n, (P16709124902621308048.a n : ℤ) = A371587 (n + 1)

end A371587

/-! ## A371587.P8957480788073013820

`∑[char[3+a(A317686(n+3)-2)]]` with `a(0)=0, a(1)=-1, a(2)=7, a(3)=2`
-/

namespace A371587.P8957480788073013820
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0, -1, 7, 2] fun n f2 =>
  3 + f2 (A317686 (n + 3) - 2).toNat

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371587.P8957480788073013820

namespace A371587

/-- `∑[char[3+a(A317686(n+3)-2)]]` -/
def P8957480788073013820.Spec : Prop :=
  ∀ n, (P8957480788073013820.a n : ℤ) = A371587 (n + 1)

end A371587

/-! ## A371587.P15518888081001298552

`∑[A324053(A000041(n))+A173857(n+1)]`
-/

namespace A371587.P15518888081001298552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324053 (A000041 n).toNat + A173857 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371587.P15518888081001298552

namespace A371587

/-- `∑[A324053(A000041(n))+A173857(n+1)]` -/
def P15518888081001298552.Spec : Prop :=
  ∀ n, P15518888081001298552.a n = A371587 (n + 1)

end A371587

/-! ## A371587.P2619960927751238271

`∑[C(A122698(n+1), A343866(2*n+3))]`
-/

namespace A371587.P2619960927751238271
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A122698 (n + 1)).toNat (A343866 (2 * n + 3)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371587.P2619960927751238271

namespace A371587

/-- `∑[C(A122698(n+1), A343866(2*n+3))]` -/
def P2619960927751238271.Spec : Prop :=
  ∀ n, (P2619960927751238271.a n : ℤ) = A371587 (n + 1)

end A371587

/-!
# A371590: Irregular table T(n, k), n >= 0, k = 1..max(2, 2^n), read by rows; the n-th row lists the nonnegative numbers whose Zeckendorf-binary representation has n nonleading zeros.

The programs for A371590, there is no canonical definition to state claims against.
-/

/-! ## A371590.P6939596103359775417

`A048680(A187769(n))`
-/

namespace A371590.P6939596103359775417
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048680 (A187769 n).toNat

end

end A371590.P6939596103359775417

/-! ## A371590.P289314487855690024

`fo[A371591(n)]`
-/

namespace A371590.P289314487855690024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371591 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A371590.P289314487855690024

/-!
# A371591: Inverse permutation to A371590.

The programs for A371591, there is no canonical definition to state claims against.
-/

/-! ## A371591.P15487145913770075045

`fo[A371590(n)]`
-/

namespace A371591.P15487145913770075045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371590 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A371591.P15487145913770075045

/-!
# A371592: Irregular table T(n, k), n >= 0, k = 1..2^n, read by rows; the n-th row lists the nonnegative integers whose dual Zeckendorf-binary representation has n ones.

The programs for A371592, there is no canonical definition to state claims against.
-/

/-! ## A371592.P13286535261942427910

`fo[A371593(n)]`
-/

namespace A371592.P13286535261942427910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371593 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A371592.P13286535261942427910

/-!
# A371593: Inverse permutation to A371592.

The programs for A371593, there is no canonical definition to state claims against.
-/

/-! ## A371593.P6563979599857994133

`fo[A371592(n)]`
-/

namespace A371593.P6563979599857994133
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371592 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0

end

end A371593.P6563979599857994133

/-!
# A371594: Starting positions of runs in the paperfolding sequence A014707.

The programs for A371594, there is no canonical definition to state claims against.
-/

/-! ## A371594.P15372492116989388423

`eq[1, a(floor(n/2))/a(n-2)]` with `a(0)=-1, a(1)=1`
-/

namespace A371594.P15372492116989388423
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℚ := SequenceMachineLib.rec [-1, 1] fun n f2 =>
  f2 ⌊(n : ℚ) / 2⌋.toNat / f2 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℚ) = f2 j) n

end

end A371594.P15372492116989388423

/-! ## A371594.P7322522963754908700

`eq[2, runs[floor(n/2^val(n+1, 2))%4]]+1`
-/

namespace A371594.P7322522963754908700
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ⌊(n : ℚ) / (2 ^ SequenceMachineLib.valuation (n + 1) 2 : ℚ)⌋ 4

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f3 j ≠ f3 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n + 1

end

end A371594.P7322522963754908700

/-! ## A371594.P11401894646604350062

`1-(char[xor(n, Δ[xor(n, 2*n)])]-3*n)-n`
-/

namespace A371594.P11401894646604350062
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor n (2 * n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) ((f2 (n + 1) : ℤ) - (f2 n : ℤ))

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) - (3 * n : ℤ)) - (n : ℤ)

end

end A371594.P11401894646604350062

/-! ## A371594.P5312880882154046142

`∑[runs[A089013(n)]]`
-/

namespace A371594.P5312880882154046142
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089013 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371594.P5312880882154046142

/-! ## A371594.P2018253956376286331

`∑[runs[A112347(n)]]`
-/

namespace A371594.P2018253956376286331
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112347 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A371594.P2018253956376286331

/-! ## A371594.P13018704447190956944

`record[xor(n, A090678(n))]`
-/

namespace A371594.P13018704447190956944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (A090678 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A371594.P13018704447190956944

/-! ## A371594.P16715798173574751487

`eq[4, A007400(n+1)]`
-/

namespace A371594.P16715798173574751487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007400 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A371594.P16715798173574751487

/-! ## A371594.P2333134943493678777

`eq[4, A007400(n)]-1`
-/

namespace A371594.P2333134943493678777
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007400 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n : ℤ) - 1

end

end A371594.P2333134943493678777

/-! ## A371594.P2377987716872590347

`eq[2, and(2, A004200(n))]`
-/

namespace A371594.P2377987716872590347
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 2 (A004200 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A371594.P2377987716872590347

/-! ## A371594.P7566364754871714801

`A317538(n+1)-n`
-/

namespace A371594.P7566364754871714801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317538 (n + 1) - (n : ℤ)

end

end A371594.P7566364754871714801

/-!
# A371595: a(n) is the least period of the 5-step recurrence x(k) = (x(k-1) + x(k-2) + x(k-3) + x(k-4) + x(k-5)) mod prime(n) for initial conditions (x(0),x(1),x(2),x(3),x(4)) other than (0,0,0,0,0) in [0..prime(n)-1]^5.

The programs for A371595, there is no canonical definition to state claims against.
-/

/-! ## A371595.P6031096201825891955

`A000203(A030514(n+1))%A098406(3*n)`
-/

namespace A371595.P6031096201825891955
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000203 (A030514 (n + 1)).toNat) (A098406 (3 * n))

end

end A371595.P6031096201825891955

/-! ## A371595.P9089406362246772076

`A106298(n+1)%A000567(A001405(2*(n+1)))`
-/

namespace A371595.P9089406362246772076
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A106298 (n + 1)) (A000567 (A001405 (2 * (n + 1))).toNat)

end

end A371595.P9089406362246772076

/-!
# A371596: The number of unilevel points (unique points at their height) on Delannoy paths ending when x = n.

The programs for A371596, the canonical program `A371596.P15969821183237881701` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A371596 has offset 0).

The definition of A371596 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A371596.P15969821183237881701

`ogf((1+2x-x^2)/(1-2x-x^2))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A371596

/-- `ogf((1+2x-x^2)/(1-2x-x^2))` -/
def P15969821183237881701.Spec : Prop :=
  ∀ n, P15969821183237881701.a n = A371596 n

theorem P15969821183237881701.correct : P15969821183237881701.Spec := by
  intro n
  simp only [A371596]

end A371596

/-! ## A371596.P6475309989599802734

`2*a(n-1)+a(n-2)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A371596.P6475309989599802734
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  2 * a (n - 1) + a (n - 2)

end

end A371596.P6475309989599802734

namespace A371596

/-- `2*a(n-1)+a(n-2)` -/
def P6475309989599802734.Spec : Prop :=
  ∀ n, (P6475309989599802734.a n : ℤ) = A371596 n

/-- Found by the tactic `generating_function`. -/
theorem P6475309989599802734.correct : P6475309989599802734.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P6475309989599802734.a, A371596.P15969821183237881701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371596

/-! ## A371596.P10037979708491742535

`a(n-1)+a(n-1)+a(n-2)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A371596.P10037979708491742535
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  a (n - 1) + (a (n - 1) + a (n - 2))

end

end A371596.P10037979708491742535

namespace A371596

/-- `a(n-1)+a(n-1)+a(n-2)` -/
def P10037979708491742535.Spec : Prop :=
  ∀ n, (P10037979708491742535.a n : ℤ) = A371596 n

/-- Found by the tactic `generating_function`. -/
theorem P10037979708491742535.correct : P10037979708491742535.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P10037979708491742535.a, A371596.P15969821183237881701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371596

/-! ## A371596.P576102327243871229

`a(n-2)-a(n-1)/(1/2-1)` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A371596.P576102327243871229
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  a (n - 2) - a (n - 1) / ((1 : ℚ) / 2 - 1)

end

end A371596.P576102327243871229

namespace A371596

/-- `a(n-2)-a(n-1)/(1/2-1)` -/
def P576102327243871229.Spec : Prop :=
  ∀ n, P576102327243871229.a n = (A371596 n : ℚ)

/-- Found by the tactic `generating_function`. -/
theorem P576102327243871229.correct : P576102327243871229.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P576102327243871229.a, A371596.P15969821183237881701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371596

/-! ## A371596.P18153770686343498561

`3*a(n-1)-(a(n-1)-a(n-2))` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A371596.P18153770686343498561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 8] fun n a =>
  3 * a (n - 1) - (a (n - 1) - a (n - 2))

end

end A371596.P18153770686343498561

namespace A371596

/-- `3*a(n-1)-(a(n-1)-a(n-2))` -/
def P18153770686343498561.Spec : Prop :=
  ∀ n, P18153770686343498561.a n = A371596 n

/-- Found by the tactic `generating_function`. -/
theorem P18153770686343498561.correct : P18153770686343498561.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P18153770686343498561.a, A371596.P15969821183237881701.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A371596

/-! ## A371596.P4941264503445463393

`Δ[A099425(n)]`
-/

namespace A371596.P4941264503445463393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099425 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371596.P4941264503445463393

namespace A371596

/-- `Δ[A099425(n)]` -/
def P4941264503445463393.Spec : Prop :=
  ∀ n, P4941264503445463393.a n = A371596 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4941264503445463393.correct : P4941264503445463393.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P4941264503445463393.f1, A371596.P4941264503445463393.a, A371596.P15969821183237881701.a, A099425, A099425.P6176128933877223829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, -1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A371596

/-! ## A371596.P16261890649832798677

`A040000(n)*A052542(n)`
-/

namespace A371596.P16261890649832798677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A052542 n

end

end A371596.P16261890649832798677

namespace A371596

/-- `A040000(n)*A052542(n)` -/
def P16261890649832798677.Spec : Prop :=
  ∀ n, P16261890649832798677.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16261890649832798677.correct : P16261890649832798677.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P16261890649832798677.a, A371596.P15969821183237881701.a] [A040000, A040000.P13981935369101830614.a, A052542, A052542.P15719751164566101536.a]

end A371596

/-! ## A371596.P15954670101888685050

`A123932(n)*A215928(n)`
-/

namespace A371596.P15954670101888685050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123932 n * A215928 n

end

end A371596.P15954670101888685050

namespace A371596

/-- `A123932(n)*A215928(n)` -/
def P15954670101888685050.Spec : Prop :=
  ∀ n, P15954670101888685050.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15954670101888685050.correct : P15954670101888685050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P15954670101888685050.a, A371596.P15969821183237881701.a] [A123932, A123932.P13081665394005273002.a, A215928, A215928.P9292469542158918024.a]

end A371596

/-! ## A371596.P8364967657252671276

`A040000(n)²*A215928(n)`
-/

namespace A371596.P8364967657252671276
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n ^ 2 * A215928 n

end

end A371596.P8364967657252671276

namespace A371596

/-- `A040000(n)²*A215928(n)` -/
def P8364967657252671276.Spec : Prop :=
  ∀ n, P8364967657252671276.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8364967657252671276.correct : P8364967657252671276.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P8364967657252671276.a, A371596.P15969821183237881701.a] [A040000, A040000.P13981935369101830614.a, A215928, A215928.P9292469542158918024.a]

end A371596

/-! ## A371596.P6114798820320088016

`A163271(n+1)+A052542(n)`
-/

namespace A371596.P6114798820320088016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163271 (n + 1) + A052542 n

end

end A371596.P6114798820320088016

namespace A371596

/-- `A163271(n+1)+A052542(n)` -/
def P6114798820320088016.Spec : Prop :=
  ∀ n, P6114798820320088016.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6114798820320088016.correct : P6114798820320088016.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P6114798820320088016.a, A371596.P15969821183237881701.a] [A052542, A052542.P15719751164566101536.a, A163271, A163271.P2867311970684229473.a]

end A371596

/-! ## A371596.P1406577548220530061

`A002203(n+1)-A099425(n)`
-/

namespace A371596.P1406577548220530061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002203 (n + 1) - A099425 n

end

end A371596.P1406577548220530061

namespace A371596

/-- `A002203(n+1)-A099425(n)` -/
def P1406577548220530061.Spec : Prop :=
  ∀ n, P1406577548220530061.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1406577548220530061.correct : P1406577548220530061.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P1406577548220530061.a, A371596.P15969821183237881701.a] [A002203, A002203.P17775519618444720850.a, A099425, A099425.P6176128933877223829.a]

end A371596

/-! ## A371596.P3310794669049675399

`A099425(n+1)-A099425(n)`
-/

namespace A371596.P3310794669049675399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099425 (n + 1) - A099425 n

end

end A371596.P3310794669049675399

namespace A371596

/-- `A099425(n+1)-A099425(n)` -/
def P3310794669049675399.Spec : Prop :=
  ∀ n, P3310794669049675399.a n = A371596 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3310794669049675399.correct : P3310794669049675399.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P3310794669049675399.a, A371596.P15969821183237881701.a, A099425, A099425.P6176128933877223829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, -1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A371596

/-! ## A371596.P5180468105772012502

`A036453(n+1)*A052542(n)`
-/

namespace A371596.P5180468105772012502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A052542 n

end

end A371596.P5180468105772012502

namespace A371596

/-- `A036453(n+1)*A052542(n)` -/
def P5180468105772012502.Spec : Prop :=
  ∀ n, P5180468105772012502.a n = A371596 n

end A371596

/-! ## A371596.P10331873578012539775

`A052542(n)+2*A000129(n)`
-/

namespace A371596.P10331873578012539775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052542 n + 2 * A000129 n

end

end A371596.P10331873578012539775

namespace A371596

/-- `A052542(n)+2*A000129(n)` -/
def P10331873578012539775.Spec : Prop :=
  ∀ n, P10331873578012539775.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10331873578012539775.correct : P10331873578012539775.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P10331873578012539775.a, A371596.P15969821183237881701.a] [A000129, A000129.P3563729298025900801.a, A052542, A052542.P15719751164566101536.a]

end A371596

/-! ## A371596.P16680374246437240621

`(2-A000007(n))*A052542(n)`
-/

namespace A371596.P16680374246437240621
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A052542 n

end

end A371596.P16680374246437240621

namespace A371596

/-- `(2-A000007(n))*A052542(n)` -/
def P16680374246437240621.Spec : Prop :=
  ∀ n, P16680374246437240621.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16680374246437240621.correct : P16680374246437240621.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P16680374246437240621.a, A371596.P15969821183237881701.a] [A000007, A000007.P6599383543502402472.a, A052542, A052542.P15719751164566101536.a]

end A371596

/-! ## A371596.P5714771175257911279

`2*A078057(n)-A099425(n)`
-/

namespace A371596.P5714771175257911279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A078057 n - A099425 n

end

end A371596.P5714771175257911279

namespace A371596

/-- `2*A078057(n)-A099425(n)` -/
def P5714771175257911279.Spec : Prop :=
  ∀ n, P5714771175257911279.a n = A371596 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5714771175257911279.correct : P5714771175257911279.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A371596, Nat.add_sub_cancel, A371596.P5714771175257911279.a, A371596.P15969821183237881701.a, A078057, A078057.P11711622473166393026.a, A099425, A099425.P6176128933877223829.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 2, -1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 1] [1, -2, -1] [1] [1, -2, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A371596

/-! ## A371596.P16621792393114077860

`Δ[A001333(n)+Δ[A215928(n)]]`
-/

namespace A371596.P16621792393114077860
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A215928 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n + (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A371596.P16621792393114077860

namespace A371596

/-- `Δ[A001333(n)+Δ[A215928(n)]]` -/
def P16621792393114077860.Spec : Prop :=
  ∀ n, P16621792393114077860.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16621792393114077860.correct : P16621792393114077860.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P16621792393114077860.f2, A371596.P16621792393114077860.f1, A371596.P16621792393114077860.a, A371596.P15969821183237881701.a] [A001333, A001333.P7655660048620087713.a, A215928, A215928.P9292469542158918024.a]

end A371596

/-! ## A371596.P18282893603077741093

`A119016(2*n+1)+A052542(n)`
-/

namespace A371596.P18282893603077741093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (2 * n + 1) + A052542 n

end

end A371596.P18282893603077741093

namespace A371596

/-- `A119016(2*n+1)+A052542(n)` -/
def P18282893603077741093.Spec : Prop :=
  ∀ n, P18282893603077741093.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18282893603077741093.correct : P18282893603077741093.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P18282893603077741093.a, A371596.P15969821183237881701.a] [A052542, A052542.P15719751164566101536.a, A119016, A119016.P1320719277521536636.a]

end A371596

/-! ## A371596.P8555874673707268979

`A040000(n)*A082766(2*n+1)`
-/

namespace A371596.P8555874673707268979
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A082766 (2 * n + 1)

end

end A371596.P8555874673707268979

namespace A371596

/-- `A040000(n)*A082766(2*n+1)` -/
def P8555874673707268979.Spec : Prop :=
  ∀ n, P8555874673707268979.a n = A371596 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8555874673707268979.correct : P8555874673707268979.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A371596] [A371596.P8555874673707268979.a, A371596.P15969821183237881701.a] [A040000, A040000.P13981935369101830614.a, A082766, A082766.P396328281695764804.a]

end A371596

/-! ## A371596.P10126364986085967212

`A119016(2*n+1)+A082766(2*n+1)`
-/

namespace A371596.P10126364986085967212
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A119016 (2 * n + 1) + A082766 (2 * n + 1)

end

end A371596.P10126364986085967212

namespace A371596

/-- `A119016(2*n+1)+A082766(2*n+1)` -/
def P10126364986085967212.Spec : Prop :=
  ∀ n, P10126364986085967212.a n = A371596 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P10126364986085967212.correct : P10126364986085967212.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A371596] [A371596.P10126364986085967212.a, A371596.P15969821183237881701.a] [A082766, A082766.P396328281695764804.a, A119016, A119016.P1320719277521536636.a]

end A371596

/-!
# A371598: a(n) = (Product_{i=1..n} Fibonacci(i)) mod Fibonacci(n + 1).

The programs for A371598, there is no canonical definition to state claims against.
-/

/-! ## A371598.P2484719805012191237

`A003266(n+1)%A000045(n+2)`
-/

namespace A371598.P2484719805012191237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003266 (n + 1)) (A000045 (n + 2))

end

end A371598.P2484719805012191237

/-!
# A371599: Numbers of least prime signature (A025487) whose prime factorization has equal number of even and odd exponents.

The programs for A371599, there is no canonical definition to state claims against.
-/

/-! ## A371599.P15369674749524167534

`∩[A025487(n+1), A187039(n+1)]`
-/

namespace A371599.P15369674749524167534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025487 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187039 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371599.P15369674749524167534

/-! ## A371599.P11815344683627664481

`∩[A187039(n+1), A333964(n+1)]`
-/

namespace A371599.P11815344683627664481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333964 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371599.P11815344683627664481

/-! ## A371599.P10434045129935622688

`filter[A187039(n+1), A322585(#)]`
-/

namespace A371599.P10434045129935622688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187039 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322585 (f1 j).toNat = 1) n)

end

end A371599.P10434045129935622688

/-! ## A371599.P15699829239230152864

`∩[A187039(n+1), A358526(n+1)]`
-/

namespace A371599.P15699829239230152864
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A358526 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371599.P15699829239230152864

/-! ## A371599.P2634945550188428675

`∩[A187039(n+1), A330972(n+1)]`
-/

namespace A371599.P2634945550188428675
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187039 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330972 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A371599.P2634945550188428675

