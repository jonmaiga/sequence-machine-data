import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C007
import Seq.B000.C008
import Seq.B000.C009
import Seq.B000.C012
import Seq.B000.C014
import Seq.B000.C026
import Seq.B000.C028
import Seq.B000.C029
import Seq.B001.C002
import Seq.B001.C007
import Seq.B001.C012
import Seq.B002.C000
import Seq.B003.C000
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B007.C000
import Seq.B010.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C004
import Seq.Opaque.C005
import Seq.Opaque.C006
import Seq.Opaque.C007
import Seq.Opaque.C009
import Seq.Opaque.C012
import Seq.Opaque.C013
import Seq.Opaque.C014
import Seq.Opaque.C016
import Seq.Opaque.C018
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C024
import Tactics.keepers_merged_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A042805: Denominators of continued fraction convergents to sqrt(933).

The programs for A042805, there is no canonical definition to state claims against.
-/

/-! ## A042805.P2165753162775938543

`A057436(A041291(n))`
-/

namespace A042805.P2165753162775938543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057436 (A041291 n).toNat

end

end A042805.P2165753162775938543

/-! ## A042805.P10644525750666942872

`A007092(A041291(n)^A340035(2*n+1))`
-/

namespace A042805.P10644525750666942872
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007092 (SequenceMachineLib.roundAway ((A041291 n : ℚ) ^ (A340035 (2 * n + 1) : ℤ))).toNat

end

end A042805.P10644525750666942872

/-!
# A042811: Denominators of continued fraction convergents to sqrt(936).

The programs for A042811, there is no canonical definition to state claims against.
-/

/-! ## A042811.P14419658842501725474

`A321126(lcm(A036661(n), A212066(n)))`
-/

namespace A042811.P14419658842501725474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321126 (Int.lcm (A036661 n) (A212066 n))

end

end A042811.P14419658842501725474

/-!
# A042813: Denominators of continued fraction convergents to sqrt(937).

The programs for A042813, there is no canonical definition to state claims against.
-/

/-! ## A042813.P11848471168516146932

`a(n-2)+a(n-1)*A165073(A000583(n))` with `a(0)=1, a(1)=1`
-/

namespace A042813.P11848471168516146932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A165073 (A000583 n).toNat

end

end A042813.P11848471168516146932

/-!
# A042815: Denominators of continued fraction convergents to sqrt(938).

The programs for A042815, there is no canonical definition to state claims against.
-/

/-! ## A042815.P9746306698028056994

`A261104(floor(A119392(n)/A060693(n)))`
-/

namespace A042815.P9746306698028056994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A261104 ⌊(A119392 n : ℚ) / (A060693 n : ℚ)⌋.toNat

end

end A042815.P9746306698028056994

/-! ## A042815.P17989346439831304389

`A088445(A037201(n+1)+A005668(n))`
-/

namespace A042815.P17989346439831304389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088445 (A037201 (n + 1) + A005668 n).toNat

end

end A042815.P17989346439831304389

/-!
# A042817: Denominators of continued fraction convergents to sqrt(939).

The programs for A042817, there is no canonical definition to state claims against.
-/

/-! ## A042817.P17989731202482151165

`A124495(A041731(n))`
-/

namespace A042817.P17989731202482151165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124495 (A041731 n).toNat

end

end A042817.P17989731202482151165

/-!
# A042819: Denominators of continued fraction convergents to sqrt(940).

The programs for A042819, there is no canonical definition to state claims against.
-/

/-! ## A042819.P1357675204910931117

`a(n-2)+a(n-1)*A040909(n)` with `a(0)=1, a(1)=1`
-/

namespace A042819.P1357675204910931117
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  a (n - 2) + a (n - 1) * A040909 n

end

end A042819.P1357675204910931117

/-!
# A042823: Denominators of continued fraction convergents to sqrt(942).

The programs for A042823, there is no canonical definition to state claims against.
-/

/-! ## A042823.P6362821117559271608

`A156552(lcm(2, A159666(n)))`
-/

namespace A042823.P6362821117559271608
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156552 (Int.lcm 2 (A159666 n))

end

end A042823.P6362821117559271608

/-!
# A042825: Denominators of continued fraction convergents to sqrt(943).

The programs for A042825, there is no canonical definition to state claims against.
-/

/-! ## A042825.P542040091066050901

`A041663(n)+A173711(A042832(n)*A173711(n))`
-/

namespace A042825.P542040091066050901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041663 n + A173711 (A042832 n * A173711 n).toNat

end

end A042825.P542040091066050901

/-!
# A042826: Numerators of continued fraction convergents to sqrt(944).

The programs for A042826, there is no canonical definition to state claims against.
-/

/-! ## A042826.P14666680120985230156

`A248233(A041900(n))`
-/

namespace A042826.P14666680120985230156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248233 (A041900 n).toNat

end

end A042826.P14666680120985230156

/-!
# A042829: Denominators of continued fraction convergents to sqrt(945).

The programs for A042829, there is no canonical definition to state claims against.
-/

/-! ## A042829.P14777790071027249654

`A396538(n)-(A093087(n+1)-(2*n+1))`
-/

namespace A042829.P14777790071027249654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396538 n - (A093087 (n + 1) - (2 * n + 1 : ℤ))

end

end A042829.P14777790071027249654

/-!
# A042835: Denominators of continued fraction convergents to sqrt(948).

The programs for A042835, there is no canonical definition to state claims against.
-/

/-! ## A042835.P11019748232867101659

`A352186(A121392(n)%A058077(n+1))`
-/

namespace A042835.P11019748232867101659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352186 (Int.tmod (A121392 n) (A058077 (n + 1))).toNat

end

end A042835.P11019748232867101659

/-!
# A042841: Denominators of continued fraction convergents to sqrt(951).

The programs for A042841, there is no canonical definition to state claims against.
-/

/-! ## A042841.P4019616366874728813

`A156549(A078469(n))+A000975(n)`
-/

namespace A042841.P4019616366874728813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156549 (A078469 n).toNat + A000975 n

end

end A042841.P4019616366874728813

/-!
# A042845: Denominators of continued fraction convergents to sqrt(953).

The programs for A042845, there is no canonical definition to state claims against.
-/

/-! ## A042845.P9043947821971863951

`A127441(A000041(n))^floor(atan(n))`
-/

namespace A042845.P9043947821971863951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A127441 (A000041 n).toNat : ℚ) ^ (⌊Real.arctan (n : ℝ)⌋ : ℤ)

end

end A042845.P9043947821971863951

/-! ## A042845.P10957770665289934028

`gcd(A127441(A000041(n)), A280456(n))`
-/

namespace A042845.P10957770665289934028
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A127441 (A000041 n).toNat) (A280456 n)

end

end A042845.P10957770665289934028

/-!
# A042847: Denominators of continued fraction convergents to sqrt(954).

The programs for A042847, there is no canonical definition to state claims against.
-/

/-! ## A042847.P3656829243481258929

`A333222(A000108(n))+A281896(n)`
-/

namespace A042847.P3656829243481258929
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333222 (A000108 n).toNat + A281896 n

end

end A042847.P3656829243481258929

/-!
# A042857: Denominators of continued fraction convergents to sqrt(959).

The programs for A042857, there is no canonical definition to state claims against.
-/

/-! ## A042857.P834480549138281436

`A140106(A042859(n))+1`
-/

namespace A042857.P834480549138281436
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A042859 n).toNat + 1

end

end A042857.P834480549138281436

/-!
# A042858: Numerators of continued fraction convergents to sqrt(960).

The programs for A042858, the canonical program `A042858.P5496096389713341536` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042858 has offset 0).

The definition of A042858 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042858.P5496096389713341536

`ogf((30+31x+30x^2-x^3)/(1-62x^2+x^4))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042858

/-- `ogf((30+31x+30x^2-x^3)/(1-62x^2+x^4))` -/
def P5496096389713341536.Spec : Prop :=
  ∀ n, P5496096389713341536.a n = A042858 n

theorem P5496096389713341536.correct : P5496096389713341536.Spec := by
  intro n
  simp only [A042858]

end A042858

/-! ## A042858.P15374581543771199310

`Δ[A007494(n)]*A041448(n)`
-/

namespace A042858.P15374581543771199310
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007494 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041448 n

end

end A042858.P15374581543771199310

namespace A042858

/-- `Δ[A007494(n)]*A041448(n)` -/
def P15374581543771199310.Spec : Prop :=
  ∀ n, P15374581543771199310.a n = A042858 n

end A042858

/-! ## A042858.P9084488734515242625

`A000034(1+n)*A041448(n)`
-/

namespace A042858.P9084488734515242625
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000034 (1 + n) * A041448 n

end

end A042858.P9084488734515242625

namespace A042858

/-- `A000034(1+n)*A041448(n)` -/
def P9084488734515242625.Spec : Prop :=
  ∀ n, P9084488734515242625.a n = A042858 n

end A042858

/-! ## A042858.P8634022609784307033

`A040001(n+2)*A041448(n)`
-/

namespace A042858.P8634022609784307033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040001 (n + 2) * A041448 n

end

end A042858.P8634022609784307033

namespace A042858

/-- `A040001(n+2)*A041448(n)` -/
def P8634022609784307033.Spec : Prop :=
  ∀ n, P8634022609784307033.a n = A042858 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8634022609784307033.correct : P8634022609784307033.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042858] [A042858.P8634022609784307033.a, A042858.P5496096389713341536.a] [A040001, A040001.P3736219326973752799.a, A041448, A041448.P15061804610161447109.a]

end A042858

/-! ## A042858.P3692851654476845410

`2/A000034(n)*A041448(n)`
-/

namespace A042858.P3692851654476845410
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (A000034 n : ℚ) * (A041448 n : ℚ)

end

end A042858.P3692851654476845410

namespace A042858

/-- `2/A000034(n)*A041448(n)` -/
def P3692851654476845410.Spec : Prop :=
  ∀ n, P3692851654476845410.a n = (A042858 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3692851654476845410.correct : P3692851654476845410.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A042858] [A042858.P3692851654476845410.a, A042858.P5496096389713341536.a] [A000034, A000034.P10773112074177680709.a, A041448, A041448.P15061804610161447109.a]

end A042858

/-! ## A042858.P16033386171208483807

`A010124(n²+1)*A041448(n)`
-/

namespace A042858.P16033386171208483807
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010124 (n ^ 2 + 1) * A041448 n

end

end A042858.P16033386171208483807

namespace A042858

/-- `A010124(n²+1)*A041448(n)` -/
def P16033386171208483807.Spec : Prop :=
  ∀ n, P16033386171208483807.a n = A042858 n

end A042858

/-! ## A042858.P4476032083414073843

`Δ[A032766(n+1)]*A041448(n)`
-/

namespace A042858.P4476032083414073843
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A041448 n

end

end A042858.P4476032083414073843

namespace A042858

/-- `Δ[A032766(n+1)]*A041448(n)` -/
def P4476032083414073843.Spec : Prop :=
  ∀ n, P4476032083414073843.a n = A042858 n

end A042858

/-! ## A042858.P2440256704330921792

`2/Δ[A032766(n)]*A041448(n)`
-/

namespace A042858.P2440256704330921792
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 / (f1 (n + 1) - f1 n : ℚ) * (A041448 n : ℚ)

end

end A042858.P2440256704330921792

namespace A042858

/-- `2/Δ[A032766(n)]*A041448(n)` -/
def P2440256704330921792.Spec : Prop :=
  ∀ n, P2440256704330921792.a n = (A042858 n : ℚ)

end A042858

/-! ## A042858.P11211902505736436913

`A006519(A006519(n+1)+1)*A041448(n)`
-/

namespace A042858.P11211902505736436913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (A006519 (n + 1) + 1).toNat * A041448 n

end

end A042858.P11211902505736436913

namespace A042858

/-- `A006519(A006519(n+1)+1)*A041448(n)` -/
def P11211902505736436913.Spec : Prop :=
  ∀ n, P11211902505736436913.a n = A042858 n

end A042858

/-! ## A042858.P8927490507888173602

`A006519(n²+2)*A041448(n)`
-/

namespace A042858.P8927490507888173602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006519 (n ^ 2 + 2) * A041448 n

end

end A042858.P8927490507888173602

namespace A042858

/-- `A006519(n²+2)*A041448(n)` -/
def P8927490507888173602.Spec : Prop :=
  ∀ n, P8927490507888173602.a n = A042858 n

end A042858

/-!
# A042859: Denominators of continued fraction convergents to sqrt(960).

The programs for A042859, the canonical program `A042859.P17928880354735713203` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042859 has offset 0).

The definition of A042859 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042859.P13263614095868768394

`ogf((1+x-x^2)/(1-62x^2+x^4))`
-/

namespace A042859.P13263614095868768394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1] [1, 0, -62, 0, 1] n

end

end A042859.P13263614095868768394

namespace A042859

/-- `ogf((1+x-x^2)/(1-62x^2+x^4))` -/
def P13263614095868768394.Spec : Prop :=
  ∀ n, P13263614095868768394.a n = A042859 n

/-- Found by the tactic `generating_function`. -/
theorem P13263614095868768394.correct : P13263614095868768394.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042859, Nat.add_sub_cancel, A042859.P13263614095868768394.a, A042859.P17928880354735713203.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042859

/-! ## A042859.P17928880354735713203

`62*a(n-2)-a(n-4)` with `a(0)=1, a(1)=1, a(2)=61, a(3)=62`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042859

/-- `62*a(n-2)-a(n-4)` -/
def P17928880354735713203.Spec : Prop :=
  ∀ n, P17928880354735713203.a n = A042859 n

theorem P17928880354735713203.correct : P17928880354735713203.Spec := by
  intro n
  simp only [A042859]

end A042859

/-! ## A042859.P9716776467008137552

`A041449(n)/A000034(n)`
-/

namespace A042859.P9716776467008137552
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041449 n : ℚ) / (A000034 n : ℚ)

end

end A042859.P9716776467008137552

namespace A042859

/-- `A041449(n)/A000034(n)` -/
def P9716776467008137552.Spec : Prop :=
  ∀ n, P9716776467008137552.a n = (A042859 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P9716776467008137552.correct : P9716776467008137552.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042859] [A042859.P9716776467008137552.a, A042859.P17928880354735713203.a] [A000034, A000034.P10773112074177680709.a, A041449, A041449.P12210422637638911024.a]

end A042859

/-! ## A042859.P6190610028524309793

`A041449(n)/A010673(n)!`
-/

namespace A042859.P6190610028524309793
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041449 n : ℚ) / (Nat.factorial (A010673 n).toNat : ℚ)

end

end A042859.P6190610028524309793

namespace A042859

/-- `A041449(n)/A010673(n)!` -/
def P6190610028524309793.Spec : Prop :=
  ∀ n, P6190610028524309793.a n = (A042859 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6190610028524309793.correct : P6190610028524309793.Spec := by
  sequence_tactic Tactics.window7_closers_references [A042859] [A042859.P6190610028524309793.a, A042859.P17928880354735713203.a] [A010673, A010673.P315411129155871031.a, A041449, A041449.P12210422637638911024.a]

end A042859

/-! ## A042859.P7413340112524802085

`A041449(n)/Δ[A032766(n)]`
-/

namespace A042859.P7413340112524802085
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032766 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041449 n : ℚ) / (f1 (n + 1) - f1 n : ℚ)

end

end A042859.P7413340112524802085

namespace A042859

/-- `A041449(n)/Δ[A032766(n)]` -/
def P7413340112524802085.Spec : Prop :=
  ∀ n, P7413340112524802085.a n = (A042859 n : ℚ)

end A042859

/-! ## A042859.P6045764522119676732

`A041449(n)/A014709(2*n)`
-/

namespace A042859.P6045764522119676732
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041449 n : ℚ) / (A014709 (2 * n) : ℚ)

end

end A042859.P6045764522119676732

namespace A042859

/-- `A041449(n)/A014709(2*n)` -/
def P6045764522119676732.Spec : Prop :=
  ∀ n, P6045764522119676732.a n = (A042859 n : ℚ)

end A042859

/-! ## A042859.P6735778428502374901

`A041449(n)/A006519(A002522(n))`
-/

namespace A042859.P6735778428502374901
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041449 n : ℚ) / (A006519 (A002522 n).toNat : ℚ)

end

end A042859.P6735778428502374901

namespace A042859

/-- `A041449(n)/A006519(A002522(n))` -/
def P6735778428502374901.Spec : Prop :=
  ∀ n, P6735778428502374901.a n = (A042859 n : ℚ)

end A042859

/-!
# A042860: Numerators of continued fraction convergents to sqrt(962).

The programs for A042860, the canonical program `A042860.P11787416017301334771` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042860 has offset 0).

The definition of A042860 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042860.P11787416017301334771

`ogf((31+x)/(1-62x-x^2))`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042860

/-- `ogf((31+x)/(1-62x-x^2))` -/
def P11787416017301334771.Spec : Prop :=
  ∀ n, P11787416017301334771.a n = A042860 n

theorem P11787416017301334771.correct : P11787416017301334771.Spec := by
  intro n
  simp only [A042860]

end A042860

/-!
# A042861: Denominators of continued fraction convergents to sqrt(962).

The programs for A042861, the canonical program `A042861.P1691232867620787353` is in `Seq.B000.C009`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A042861 has offset 0).

The definition of A042861 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A042861.P4517149173177258846

`ogf(1/(1-62x-x^2))`
-/

namespace A042861.P4517149173177258846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -62, -1] n

end

end A042861.P4517149173177258846

namespace A042861

/-- `ogf(1/(1-62x-x^2))` -/
def P4517149173177258846.Spec : Prop :=
  ∀ n, P4517149173177258846.a n = A042861 n

/-- Found by the tactic `generating_function`. -/
theorem P4517149173177258846.correct : P4517149173177258846.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A042861, Nat.add_sub_cancel, A042861.P4517149173177258846.a, A042861.P1691232867620787353.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A042861

/-! ## A042861.P1691232867620787353

`62*a(n-1)+a(n-2)` with `a(0)=1, a(1)=62`

The canonical program, it is in `Seq.B000.C009`.
-/

namespace A042861

/-- `62*a(n-1)+a(n-2)` -/
def P1691232867620787353.Spec : Prop :=
  ∀ n, (P1691232867620787353.a n : ℤ) = A042861 n

theorem P1691232867620787353.correct : P1691232867620787353.Spec := by
  intro n
  simp only [A042861]

end A042861

/-! ## A042861.P15045967580102863547

`xor(1, a(n-1)²)/a(n-2)` with `a(0)=1, a(1)=62`
-/

namespace A042861.P15045967580102863547
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 62] fun n a =>
  (Int.xor 1 (SequenceMachineLib.roundAway (a (n - 1) ^ 2)) : ℚ) / a (n - 2)

end

end A042861.P15045967580102863547

namespace A042861

/-- `xor(1, a(n-1)²)/a(n-2)` -/
def P15045967580102863547.Spec : Prop :=
  ∀ n, P15045967580102863547.a n = (A042861 n : ℚ)

end A042861

/-! ## A042861.P8448547930170237956

`floor((a(n-1)²+1)/a(n-2))` with `a(0)=1, a(1)=62`
-/

namespace A042861.P8448547930170237956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 62] fun n a =>
  ⌊(a (n - 1) ^ 2 + 1 : ℚ) / (a (n - 2) : ℚ)⌋

end

end A042861.P8448547930170237956

namespace A042861

/-- `floor((a(n-1)²+1)/a(n-2))` -/
def P8448547930170237956.Spec : Prop :=
  ∀ n, P8448547930170237956.a n = A042861 n

end A042861

/-!
# A042862: Numerators of continued fraction convergents to sqrt(963).

The programs for A042862, there is no canonical definition to state claims against.
-/

/-! ## A042862.P1397897730614091500

`A041192(3*n+2)`
-/

namespace A042862.P1397897730614091500
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A041192 (3 * n + 2)

end

end A042862.P1397897730614091500

/-!
# A042863: Denominators of continued fraction convergents to sqrt(963).

The programs for A042863, there is no canonical definition to state claims against.
-/

/-! ## A042863.P7126541768036325367

`A041193(3*n+2)/3`
-/

namespace A042863.P7126541768036325367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A041193 (3 * n + 2) : ℚ) / 3

end

end A042863.P7126541768036325367

/-!
# A042881: Denominators of continued fraction convergents to sqrt(972).

The programs for A042881, there is no canonical definition to state claims against.
-/

/-! ## A042881.P14134676751403694888

`A318504(10+A163047(a(n-3)))` with `a(0)=1, a(1)=5, a(2)=6, a(3)=11, a(4)=17`
-/

namespace A042881.P14134676751403694888
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 6, 11, 17] fun n a =>
  A318504 (10 + A163047 (a (n - 3)).toNat).toNat

end

end A042881.P14134676751403694888

/-!
# A042889: Denominators of continued fraction convergents to sqrt(976).

The programs for A042889, there is no canonical definition to state claims against.
-/

/-! ## A042889.P2389857191267168287

`a(n-2)+a(n-1)*A005136(a(n-2))` with `a(0)=1, a(1)=4, a(2)=25`
-/

namespace A042889.P2389857191267168287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 25] fun n a =>
  a (n - 2) + a (n - 1) * A005136 (a (n - 2)).toNat

end

end A042889.P2389857191267168287

/-!
# A042891: Denominators of continued fraction convergents to sqrt(977).

The programs for A042891, there is no canonical definition to state claims against.
-/

/-! ## A042891.P1525111178727736915

`A226460(A154638(n))+A042353(n)`
-/

namespace A042891.P1525111178727736915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A226460 (A154638 n).toNat + A042353 n

end

end A042891.P1525111178727736915

/-!
# A042893: Denominators of continued fraction convergents to sqrt(978).

The programs for A042893, there is no canonical definition to state claims against.
-/

/-! ## A042893.P2506580611753554497

`A292380(A029494(3*n+1))+A000204(n+1)`
-/

namespace A042893.P2506580611753554497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292380 (A029494 (3 * n + 1)).toNat + A000204 (n + 1)

end

end A042893.P2506580611753554497

/-!
# A042895: Denominators of continued fraction convergents to sqrt(979).

The programs for A042895, there is no canonical definition to state claims against.
-/

/-! ## A042895.P17411469964484190198

`∑[A302528(A302784(2*(n+2)))+n]+1`
-/

namespace A042895.P17411469964484190198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302528 (A302784 (2 * (n + 2))).toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A042895.P17411469964484190198

