import SequenceMachineLib
import Mathlib.Tactic
import Seq.B000.C000
import Seq.B000.C001
import Seq.B000.C002
import Seq.B000.C003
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
import Seq.B000.C024
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C029
import Seq.B000.C031
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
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
import Seq.B001.C009
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C001
import Seq.B002.C002
import Seq.B002.C005
import Seq.B002.C007
import Seq.B002.C008
import Seq.B003.C000
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C003
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
import Seq.B008.C000
import Seq.B009.C000
import Seq.B010.C000
import Seq.B011.C000
import Seq.Opaque.C000
import Seq.Opaque.C001
import Seq.Opaque.C002
import Seq.Opaque.C003
import Seq.Opaque.C004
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
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A370302: Least number of vertices of a graph that contains an induced cycle of length k_i + 3 for i = 1, 2, ..., where n = 2^k_1 + 2^k_2 + ... is the binary expansion of n.

The programs for A370302, there is no canonical definition to state claims against.
-/

/-! ## A370302.P6681756094368171427

`A123119(∑[A260749(n+1)-A246674(n)²])`
-/

namespace A370302.P6681756094368171427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A260749 (n + 1) - A246674 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123119 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A370302.P6681756094368171427

/-! ## A370302.P11579820625614833259

`A070939(A007916(n+1)*A358372(2*n+3))`
-/

namespace A370302.P11579820625614833259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A007916 (n + 1) * A358372 (2 * n + 3)).toNat

end

end A370302.P11579820625614833259

/-! ## A370302.P3236645560358296161

`A073458(A121944(n+1))`
-/

namespace A370302.P3236645560358296161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073458 (A121944 (n + 1)).toNat

end

end A370302.P3236645560358296161

/-! ## A370302.P13593821682244337641

`A029837(A246301(n+1)+A213356(n+1))`
-/

namespace A370302.P13593821682244337641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A246301 (n + 1) + A213356 (n + 1)).toNat

end

end A370302.P13593821682244337641

/-!
# A370303: a(n) = A370302(n)-A000523(n)-3.

The programs for A370303, there is no canonical definition to state claims against.
-/

/-! ## A370303.P6363462606374862422

`A370302(n+1)-A000523(n+1)-3`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A370303.P6363462606374862422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370302 (n + 1) - A000523 (n + 1) - 3

end

end A370303.P6363462606374862422

/-! ## A370303.P12150522115068641991

`A370302(n+1)-A370302(A053644(n+1))`
-/

namespace A370303.P12150522115068641991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370302 (n + 1) - A370302 (A053644 (n + 1)).toNat

end

end A370303.P12150522115068641991

/-! ## A370303.P2034465517097651288

`A238350(or(A000120(2*(n+1)), A345197(2*(n+2))))`
-/

namespace A370303.P2034465517097651288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238350 (Int.lor (A000120 (2 * (n + 1))) (A345197 (2 * (n + 2)))).toNat

end

end A370303.P2034465517097651288

/-! ## A370303.P6427082125717618035

`A001221(round(sqrt(A151691(2*n))))`
-/

namespace A370303.P6427082125717618035
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.roundAway (Real.sqrt (A151691 (2 * n) : ℝ))).toNat

end

end A370303.P6427082125717618035

/-! ## A370303.P2480624988641386420

`A032244(A072055(3*n+2)%A335458(2*(n+1)))`
-/

namespace A370303.P2480624988641386420
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032244 (Int.tmod (A072055 (3 * n + 2)) (A335458 (2 * (n + 1)))).toNat

end

end A370303.P2480624988641386420

/-!
# A370304: Number of multiplex juggling cards with n balls and capacity 2.

The programs for A370304, the canonical program `A370304.P13303169769460697403` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370304 has offset 0).

The definition of A370304 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370304.P13303169769460697403

`ogf((1-x+x^2+x^3)/(1-3x+5x^3-3x^5-x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370304

/-- `ogf((1-x+x^2+x^3)/(1-3x+5x^3-3x^5-x^6))` -/
def P13303169769460697403.Spec : Prop :=
  ∀ n, P13303169769460697403.a n = A370304 n

theorem P13303169769460697403.correct : P13303169769460697403.Spec := by
  intro n
  simp only [A370304]

end A370304

/-! ## A370304.P8445468617132036536

`A129707(n)+A055243(n)`
-/

namespace A370304.P8445468617132036536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129707 n + A055243 n

end

end A370304.P8445468617132036536

namespace A370304

/-- `A129707(n)+A055243(n)` -/
def P8445468617132036536.Spec : Prop :=
  ∀ n, P8445468617132036536.a n = A370304 n

end A370304

/-! ## A370304.P5939208178100717989

`A036681(n)-A023610(n)`
-/

namespace A370304.P5939208178100717989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036681 n - A023610 n

end

end A370304.P5939208178100717989

namespace A370304

/-- `A036681(n)-A023610(n)` -/
def P5939208178100717989.Spec : Prop :=
  ∀ n, P5939208178100717989.a n = A370304 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5939208178100717989.correct : P5939208178100717989.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370304] [A370304.P5939208178100717989.a, A370304.P13303169769460697403.a] [A023610, A023610.P5614618559082529944.a, A036681, A036681.P12356628500338823272.a, A001629, A001629.P5625967319348901745.a]

end A370304

/-! ## A370304.P11446842220205666779

`A001628(n)-∑[A010049(n)]`
-/

namespace A370304.P11446842220205666779
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001628 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370304.P11446842220205666779

namespace A370304

/-- `A001628(n)-∑[A010049(n)]` -/
def P11446842220205666779.Spec : Prop :=
  ∀ n, P11446842220205666779.a n = A370304 n

end A370304

/-! ## A370304.P12718828186784774237

`∑[A055243(n)-A010049(n)]`
-/

namespace A370304.P12718828186784774237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055243 n - A010049 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370304.P12718828186784774237

namespace A370304

/-- `∑[A055243(n)-A010049(n)]` -/
def P12718828186784774237.Spec : Prop :=
  ∀ n, P12718828186784774237.a n = A370304 n

end A370304

/-! ## A370304.P15954115548680017630

`A001628(n)-A001629(n+1)`
-/

namespace A370304.P15954115548680017630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001628 n - A001629 (n + 1)

end

end A370304.P15954115548680017630

namespace A370304

/-- `A001628(n)-A001629(n+1)` -/
def P15954115548680017630.Spec : Prop :=
  ∀ n, P15954115548680017630.a n = A370304 n

/-- Found by the tactic `common_recurrence`. -/
theorem P15954115548680017630.correct : P15954115548680017630.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370304, Nat.add_sub_cancel, A370304.P15954115548680017630.a, A370304.P13303169769460697403.a, A001628, A001628.P17722873821089182928.a, A001629, A001629.P5625967319348901745.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 1, 1] [1, -3, 0, 5, 0, -3, -1] [1] [1, -3, 0, 5, 0, -3, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 7 - 4 = m + 3 by omega, show m + 3 < m + 7 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370304

/-! ## A370304.P5971160673260380308

`A129707(n+1)+A010049(n+1)`
-/

namespace A370304.P5971160673260380308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129707 (n + 1) + A010049 (n + 1)

end

end A370304.P5971160673260380308

namespace A370304

/-- `A129707(n+1)+A010049(n+1)` -/
def P5971160673260380308.Spec : Prop :=
  ∀ n, P5971160673260380308.a n = A370304 n

end A370304

/-! ## A370304.P11466165890976110299

`A212338(n+3)-A261055(n)`
-/

namespace A370304.P11466165890976110299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212338 (n + 3) - A261055 n

end

end A370304.P11466165890976110299

namespace A370304

/-- `A212338(n+3)-A261055(n)` -/
def P11466165890976110299.Spec : Prop :=
  ∀ n, P11466165890976110299.a n = A370304 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11466165890976110299.correct : P11466165890976110299.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370304] [A370304.P11466165890976110299.a, A370304.P13303169769460697403.a] [A212338, A212338.P2339282621296650043.a, A261055, A261055.P3485312381800775943.a, A067331, A067331.P2883430465799452445.a]

end A370304

/-! ## A370304.P6770317554414734518

`A209755(∑[n+1]+n)`
-/

namespace A370304.P6770317554414734518
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A209755 (∑ j ∈ Finset.range (n + 1), f1 j + n)

end

end A370304.P6770317554414734518

namespace A370304

/-- `A209755(∑[n+1]+n)` -/
def P6770317554414734518.Spec : Prop :=
  ∀ n, P6770317554414734518.a n = A370304 n

end A370304

/-! ## A370304.P9494735927172143159

`A091562(A340266(n+1))`
-/

namespace A370304.P9494735927172143159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091562 (A340266 (n + 1)).toNat

end

end A370304.P9494735927172143159

namespace A370304

/-- `A091562(A340266(n+1))` -/
def P9494735927172143159.Spec : Prop :=
  ∀ n, P9494735927172143159.a n = A370304 n

end A370304

/-! ## A370304.P12598174336316154701

`A091562(∑[n+3])`
-/

namespace A370304.P12598174336316154701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091562 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370304.P12598174336316154701

namespace A370304

/-- `A091562(∑[n+3])` -/
def P12598174336316154701.Spec : Prop :=
  ∀ n, P12598174336316154701.a n = A370304 n

end A370304

/-!
# A370306: Number of multiplex juggling cards with n balls and capacity 3.

The programs for A370306, the canonical program `A370306.P7346072401432804037` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370306 has offset 0).

The definition of A370306 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370306.P7346072401432804037

`ogf((1-2x+x^2+4x^3+3x^4-3x^6-2x^7-x^8)/(1-4x+2x^2+4x^3+7x^4-8x^5-12x^6-8x^7+7x^8+12x^9+10x^10+4x^11+x^12))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370306

/-- `ogf((1-2x+x^2+4x^3+3x^4-3x^6-2x^7-x^8)/(1-4x+2x^2+4x^3+7x^4-8x^5-12x^6-8x^7+7x^8+12x^9+10x^10+4x^11+x^12))` -/
def P7346072401432804037.Spec : Prop :=
  ∀ n, P7346072401432804037.a n = A370306 n

theorem P7346072401432804037.correct : P7346072401432804037.Spec := by
  intro n
  simp only [A370306]

end A370306

/-! ## A370306.P15534495416269492791

`A262194(2*(n+1))+A091237(A007852(n+1))`
-/

namespace A370306.P15534495416269492791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262194 (2 * (n + 1)) + A091237 (A007852 (n + 1)).toNat

end

end A370306.P15534495416269492791

namespace A370306

/-- `A262194(2*(n+1))+A091237(A007852(n+1))` -/
def P15534495416269492791.Spec : Prop :=
  ∀ n, P15534495416269492791.a n = A370306 n

end A370306

/-!
# A370307: a(n) = A002623(n) + n.

The programs for A370307, the canonical program `A370307.P1617785029507731027` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370307 has offset 0).

The definition of A370307 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A002623(n)+n` (program `A370307.P1617785029507731027`, by `A370307.P1617785029507731027.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370307.P5313147877732271748

`ogf((1+x-x^2-x^3+x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))`
-/

namespace A370307.P5313147877732271748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, -1, -1, 1] [1, -3, 2, 2, -3, 1] n

end

end A370307.P5313147877732271748

namespace A370307

/-- `ogf((1+x-x^2-x^3+x^4)/(1-3x+2x^2+2x^3-3x^4+x^5))` -/
def P5313147877732271748.Spec : Prop :=
  ∀ n, P5313147877732271748.a n = A370307 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5313147877732271748.correct : P5313147877732271748.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370307, Nat.add_sub_cancel, A370307.P5313147877732271748.a, A370307.P1617785029507731027.a, A002623, A002623.P17999444602388370272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, -1, -1, 1] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -3, 2, 2, -3, 1] [1] [1, -3, 2, 2, -3, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370307

/-! ## A370307.P3061861349565329416

`(2*n^3+15*n²+58*n+45/2+3/2*(-1)^n)/24`
-/

namespace A370307.P3061861349565329416
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((2 * n ^ 3 + 15 * n ^ 2 + 58 * n : ℚ) + (45 : ℚ) / 2 + (3 : ℚ) / 2 * ((-1) ^ n : ℚ)) / 24

end

end A370307.P3061861349565329416

namespace A370307

/-- `(2*n^3+15*n²+58*n+45/2+3/2*(-1)^n)/24` -/
def P3061861349565329416.Spec : Prop :=
  ∀ n, P3061861349565329416.a n = (A370307 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3061861349565329416.correct : P3061861349565329416.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370307] [A370307.P3061861349565329416.a, A370307.P1617785029507731027.a] [A002623, A002623.P17999444602388370272.a]

end A370307

/-! ## A370307.P6962509920396411624

`3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` with `a(0)=1, a(1)=4, a(2)=9, a(3)=16, a(4)=26`
-/

namespace A370307.P6962509920396411624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4, 9, 16, 26] fun n a =>
  3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4) - a (n - 5)

end

end A370307.P6962509920396411624

namespace A370307

/-- `3*a(n-1)-2*a(n-2)-2*a(n-3)+3*a(n-4)-a(n-5)` -/
def P6962509920396411624.Spec : Prop :=
  ∀ n, P6962509920396411624.a n = A370307 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6962509920396411624.correct : P6962509920396411624.Spec := by
  sequence_tactic Tactics.window7_closers_references [A370307] [A370307.P6962509920396411624.a, A370307.P1617785029507731027.a] [A002623, A002623.P17999444602388370272.a]

end A370307

/-! ## A370307.P1617785029507731027

`A002623(n)+n`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370307

/-- `A002623(n)+n` -/
def P1617785029507731027.Spec : Prop :=
  ∀ n, P1617785029507731027.a n = A370307 n

theorem P1617785029507731027.correct : P1617785029507731027.Spec := by
  intro n
  simp only [A370307]

end A370307

/-! ## A370307.P7669198020401510509

`∑[∑[round(cosh(log(n+ϕ)))]]`
-/

namespace A370307.P7669198020401510509
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cosh (Real.log ((n : ℝ) + Real.goldenRatio)))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370307.P7669198020401510509

namespace A370307

/-- `∑[∑[round(cosh(log(n+ϕ)))]]` -/
def P7669198020401510509.Spec : Prop :=
  ∀ n, P7669198020401510509.a n = A370307 n

end A370307

/-! ## A370307.P8579908058907016415

`∑[∑[∑[log2(gcd(2, n))]]]+n`
-/

namespace A370307.P8579908058907016415
noncomputable section

def f3 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 2 n : ℝ)

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℝ)

end

end A370307.P8579908058907016415

namespace A370307

/-- `∑[∑[∑[log2(gcd(2, n))]]]+n` -/
def P8579908058907016415.Spec : Prop :=
  ∀ n, P8579908058907016415.a n = (A370307 n : ℝ)

end A370307

/-! ## A370307.P6890774653308351667

`∑[∑[a(n-2)+1]]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=2`
-/

namespace A370307.P6890774653308351667
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 2, 2] fun n f2 =>
  f2 (n - 2) + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370307.P6890774653308351667

namespace A370307

/-- `∑[∑[a(n-2)+1]]` -/
def P6890774653308351667.Spec : Prop :=
  ∀ n, (P6890774653308351667.a n : ℤ) = A370307 n

end A370307

/-! ## A370307.P5798250040785923347

`∑[∑[fp[2*n-2/(n+1)]]]`
-/

namespace A370307.P5798250040785923347
noncomputable section

def f3 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 * n : ℚ) - 2 / (n + 1 : ℚ)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℚ) < f3 j) 0

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370307.P5798250040785923347

namespace A370307

/-- `∑[∑[fp[2*n-2/(n+1)]]]` -/
def P5798250040785923347.Spec : Prop :=
  ∀ n, (P5798250040785923347.a n : ℤ) = A370307 n

end A370307

/-! ## A370307.P1883628152702306065

`∑[∑[n-a(n-3)]]` with `a(0)=1, a(1)=2, a(2)=2, a(3)=2, a(4)=3`
-/

namespace A370307.P1883628152702306065
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 2, 2, 3] fun n f2 =>
  (n : ℤ) - f2 (n - 3)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370307.P1883628152702306065

namespace A370307

/-- `∑[∑[n-a(n-3)]]` -/
def P1883628152702306065.Spec : Prop :=
  ∀ n, P1883628152702306065.a n = A370307 n

end A370307

/-! ## A370307.P8475466546239908077

`Δ[C(n+3, n-1)-a(n-1)]+n` with `a(0)=0`
-/

namespace A370307.P8475466546239908077
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (Nat.choose (n + 3) ((n : ℤ) - 1).toNat : ℤ) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n + (n : ℤ)

end

end A370307.P8475466546239908077

namespace A370307

/-- `Δ[C(n+3, n-1)-a(n-1)]+n` -/
def P8475466546239908077.Spec : Prop :=
  ∀ n, P8475466546239908077.a n = A370307 n

end A370307

/-! ## A370307.P17257931376673003268

`∑[∑[A263997(n+1)]]`
-/

namespace A370307.P17257931376673003268
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A263997 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370307.P17257931376673003268

namespace A370307

/-- `∑[∑[A263997(n+1)]]` -/
def P17257931376673003268.Spec : Prop :=
  ∀ n, P17257931376673003268.a n = A370307 n

end A370307

/-! ## A370307.P9165238786217281702

`A005744(n)+Δ[n²]`
-/

namespace A370307.P9165238786217281702
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005744 n + ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A370307.P9165238786217281702

namespace A370307

/-- `A005744(n)+Δ[n²]` -/
def P9165238786217281702.Spec : Prop :=
  ∀ n, P9165238786217281702.a n = A370307 n

end A370307

/-! ## A370307.P17047815222045557693

`∑[∑[A168050(n)+n]]`
-/

namespace A370307.P17047815222045557693
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168050 n + (n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370307.P17047815222045557693

namespace A370307

/-- `∑[∑[A168050(n)+n]]` -/
def P17047815222045557693.Spec : Prop :=
  ∀ n, P17047815222045557693.a n = A370307 n

end A370307

/-! ## A370307.P15869286693276531349

`∑[A087811(n+1)]+n`
-/

namespace A370307.P15869286693276531349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087811 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n : ℤ)

end

end A370307.P15869286693276531349

namespace A370307

/-- `∑[A087811(n+1)]+n` -/
def P15869286693276531349.Spec : Prop :=
  ∀ n, P15869286693276531349.a n = A370307 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15869286693276531349.correct : P15869286693276531349.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370307] [A370307.P15869286693276531349.f1, A370307.P15869286693276531349.a, A370307.P1617785029507731027.a] [A002623, A002623.P17999444602388370272.a, A087811, A087811.P8717670463538044569.a, A024206, A024206.P13826433172157804129.a]

end A370307

/-! ## A370307.P11658956444341049061

`A240001(n)-a(n-1)` with `a(0)=1`
-/

namespace A370307.P11658956444341049061
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A240001 n - a (n - 1)

end

end A370307.P11658956444341049061

namespace A370307

/-- `A240001(n)-a(n-1)` -/
def P11658956444341049061.Spec : Prop :=
  ∀ n, P11658956444341049061.a n = A370307 n

end A370307

/-! ## A370307.P11320350456928913921

`A266464(n)+A000096(n)`
-/

namespace A370307.P11320350456928913921
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266464 n + A000096 n

end

end A370307.P11320350456928913921

namespace A370307

/-- `A266464(n)+A000096(n)` -/
def P11320350456928913921.Spec : Prop :=
  ∀ n, P11320350456928913921.a n = A370307 n

end A370307

/-! ## A370307.P1112932567749489887

`A391995(n)+A213398(n)`
-/

namespace A370307.P1112932567749489887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391995 n + A213398 n

end

end A370307.P1112932567749489887

namespace A370307

/-- `A391995(n)+A213398(n)` -/
def P1112932567749489887.Spec : Prop :=
  ∀ n, P1112932567749489887.a n = A370307 n

end A370307

/-! ## A370307.P11185367077771290519

`A212983(n)-A084990(n)`
-/

namespace A370307.P11185367077771290519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212983 n - A084990 n

end

end A370307.P11185367077771290519

namespace A370307

/-- `A212983(n)-A084990(n)` -/
def P11185367077771290519.Spec : Prop :=
  ∀ n, P11185367077771290519.a n = A370307 n

end A370307

/-! ## A370307.P1815575864540724336

`A173154(n)-A173196(n)`
-/

namespace A370307.P1815575864540724336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173154 n - A173196 n

end

end A370307.P1815575864540724336

namespace A370307

/-- `A173154(n)-A173196(n)` -/
def P1815575864540724336.Spec : Prop :=
  ∀ n, P1815575864540724336.a n = A370307 n

end A370307

/-! ## A370307.P10206153120814094740

`A173196(n)+A034856(n+1)`
-/

namespace A370307.P10206153120814094740
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173196 n + A034856 (n + 1)

end

end A370307.P10206153120814094740

namespace A370307

/-- `A173196(n)+A034856(n+1)` -/
def P10206153120814094740.Spec : Prop :=
  ∀ n, P10206153120814094740.a n = A370307 n

end A370307

/-!
# A370315: Number of unlabeled simple graphs with n possibly isolated vertices and up to n edges.

The programs for A370315, there is no canonical definition to state claims against.
-/

/-! ## A370315.P267394489160153582

`A112325(A161006(n))`
-/

namespace A370315.P267394489160153582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112325 (A161006 n).toNat

end

end A370315.P267394489160153582

/-! ## A370315.P5663772667885416702

`A318759(A255126(n+1))`
-/

namespace A370315.P5663772667885416702
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318759 (A255126 (n + 1)).toNat

end

end A370315.P5663772667885416702

/-! ## A370315.P9981405716094948886

`A373227(A245898(n+1))`
-/

namespace A370315.P9981405716094948886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373227 (A245898 (n + 1)).toNat

end

end A370315.P9981405716094948886

/-! ## A370315.P14139078461476141882

`ceil(sqrt(A032892(A379628(n+1)+1)))`
-/

namespace A370315.P14139078461476141882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A032892 (A379628 (n + 1) + 1).toNat : ℝ)⌉

end

end A370315.P14139078461476141882

/-!
# A370317: Number of labeled graphs with n vertices (allowing isolated vertices) and n edges, such that the edge set is connected.

The programs for A370317, there is no canonical definition to state claims against.
-/

/-! ## A370317.P16681036672177069410

`A116508(A259389(n+1))%A100747(n+1)`
-/

namespace A370317.P16681036672177069410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A116508 (A259389 (n + 1)).toNat) (A100747 (n + 1))

end

end A370317.P16681036672177069410

/-!
# A370318: Number of labeled simple graphs with n vertices and the same number of edges as covered vertices, such that the edge set is connected.

The programs for A370318, there is no canonical definition to state claims against.
-/

/-! ## A370318.P17041079725740341387

`A322058(C(n+3, 5))-1`
-/

namespace A370318.P17041079725740341387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322058 (Nat.choose (n + 3) 5) - 1

end

end A370318.P17041079725740341387

/-! ## A370318.P17897401496451334962

`A327440(4^floor(n²/5))`
-/

namespace A370318.P17897401496451334962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327440 (SequenceMachineLib.roundAway ((4 : ℚ) ^ (⌊(n ^ 2 : ℚ) / 5⌋ : ℤ))).toNat

end

end A370318.P17897401496451334962

/-!
# A370319: Triangle read by rows where T(n,k) is the number of labeled graphs with n vertices and k non-isolated vertices.

The programs for A370319, the canonical program `A370319.P13479079670302678973` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370319 has offset 0).

The definition of A370319 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370319.P13479079670302678973

`C(row(n), col(n))*A006129(col(n))`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370319

/-- `C(row(n), col(n))*A006129(col(n))` -/
def P13479079670302678973.Spec : Prop :=
  ∀ n, P13479079670302678973.a n = A370319 n

theorem P13479079670302678973.correct : P13479079670302678973.Spec := by
  intro n
  simp only [A370319]

end A370319

/-! ## A370319.P5482093572579594656

`A198261(C(row(n)+1, 2)+row(n)-col(n))`
-/

namespace A370319.P5482093572579594656
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A198261 ((Nat.choose (SequenceMachineLib.triRow n + 1) 2 : ℤ) + ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))).toNat

end

end A370319.P5482093572579594656

namespace A370319

/-- `A198261(C(row(n)+1, 2)+row(n)-col(n))` -/
def P5482093572579594656.Spec : Prop :=
  ∀ n, P5482093572579594656.a n = A370319 n

end A370319

/-! ## A370319.P17635768974818237957

`A006129(col(n))*A007318(n)`
-/

namespace A370319.P17635768974818237957
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006129 (SequenceMachineLib.triCol n) * A007318 n

end

end A370319.P17635768974818237957

namespace A370319

/-- `A006129(col(n))*A007318(n)` -/
def P17635768974818237957.Spec : Prop :=
  ∀ n, P17635768974818237957.a n = A370319 n

/-- Found by the tactic `unfold_references`. -/
theorem P17635768974818237957.correct : P17635768974818237957.Spec := by
  intro n
  simp only [A370319, Nat.add_sub_cancel, A370319.P17635768974818237957.a, A370319.P13479079670302678973.a, A006129, A006129.P3728825303310155801.f1, A006129.P3728825303310155801.a, A007318, A007318.P11755526479805562006.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A370319

/-! ## A370319.P7536196334270276741

`A006129(A002262(n))*A007318(n)`
-/

namespace A370319.P7536196334270276741
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006129 (A002262 n).toNat * A007318 n

end

end A370319.P7536196334270276741

namespace A370319

/-- `A006129(A002262(n))*A007318(n)` -/
def P7536196334270276741.Spec : Prop :=
  ∀ n, P7536196334270276741.a n = A370319 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7536196334270276741.correct : P7536196334270276741.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A370319] [A370319.P7536196334270276741.a, A370319.P13479079670302678973.a] [A002262, A002262.P17823619022233514403.a, A006129, A006129.P3728825303310155801.f1, A006129.P3728825303310155801.a, A007318, A007318.P11755526479805562006.a]

end A370319

/-! ## A370319.P12296970435270427647

`A379672(A291716(n+1))`
-/

namespace A370319.P12296970435270427647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379672 (A291716 (n + 1)).toNat

end

end A370319.P12296970435270427647

namespace A370319

/-- `A379672(A291716(n+1))` -/
def P12296970435270427647.Spec : Prop :=
  ∀ n, P12296970435270427647.a n = A370319 n

end A370319

/-!
# A370320: Number of non-condensed integer partitions of n, or partitions where it is not possible to choose a different divisor of each part.

The programs for A370320, there is no canonical definition to state claims against.
-/

/-! ## A370320.P10190132030590618445

`A000041(n)-A239312(n)`
-/

namespace A370320.P10190132030590618445
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n - A239312 n

end

end A370320.P10190132030590618445

/-! ## A370320.P5622354103135364630

`A047967(n)-A370806(n)`
-/

namespace A370320.P5622354103135364630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047967 n - A370806 n

end

end A370320.P5622354103135364630

/-! ## A370320.P1821536585174244423

`A213598(n)-A239312(n)`
-/

namespace A370320.P1821536585174244423
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213598 n - A239312 n

end

end A370320.P1821536585174244423

/-! ## A370320.P3340953182517407042

`sqrt(A001255(n))-A239312(n)`
-/

namespace A370320.P3340953182517407042
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A001255 n : ℝ) - (A239312 n : ℝ)

end

end A370320.P3340953182517407042

/-! ## A370320.P1153748064414504526

`∑[A002865(n)]-A239312(n)`
-/

namespace A370320.P1153748064414504526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002865 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - A239312 n

end

end A370320.P1153748064414504526

/-!
# A370321: Expansion of e.g.f. (1 + x + x^2)^(x^2).

The programs for A370321, there is no canonical definition to state claims against.
-/

/-! ## A370321.P5164872761994262575

`A222254(A362891(n))-A052765(n)`
-/

namespace A370321.P5164872761994262575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A222254 (A362891 n).toNat - A052765 n

end

end A370321.P5164872761994262575

/-!
# A370322: Least prime p such that exactly n distinct primes can be formed using one or more of the digits of p.

The programs for A370322, there is no canonical definition to state claims against.
-/

/-! ## A370322.P13499558572665975531

`A159477(A076449(n+1))`
-/

namespace A370322.P13499558572665975531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159477 (A076449 (n + 1)).toNat

end

end A370322.P13499558572665975531

/-! ## A370322.P16303024205753396984

`A076449(n+1)+A034154(A084857(n+1))`
-/

namespace A370322.P16303024205753396984
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076449 (n + 1) + A034154 (A084857 (n + 1)).toNat

end

end A370322.P16303024205753396984

/-!
# A370323: Number of derangements of [n] having no adjacent 2-cycles, no adjacent 3-cycles and no adjacent 4-cycles.

The programs for A370323, there is no canonical definition to state claims against.
-/

/-! ## A370323.P9803045733707623224

`A284258(A000142(n))+A184185(n)`
-/

namespace A370323.P9803045733707623224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284258 (A000142 n).toNat + A184185 n

end

end A370323.P9803045733707623224

/-! ## A370323.P2962529795307493582

`A370324(n)+A365573(A368095(n))`
-/

namespace A370323.P2962529795307493582
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370324 n + A365573 (A368095 n).toNat

end

end A370323.P2962529795307493582

/-! ## A370323.P12015149343950395307

`A284258(A154130(n+1))+A184185(n)`
-/

namespace A370323.P12015149343950395307
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284258 (A154130 (n + 1)).toNat + A184185 n

end

end A370323.P12015149343950395307

/-!
# A370324: Number of derangements of [n] having no adjacent 2-cycles, no adjacent 3-cycles, no adjacent 4-cycles and no adjacent 5-cycles.

The programs for A370324, there is no canonical definition to state claims against.
-/

/-! ## A370324.P13724718791943622534

`A370323(n)-A365573(A368095(n))`
-/

namespace A370324.P13724718791943622534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370323 n - A365573 (A368095 n).toNat

end

end A370324.P13724718791943622534

/-! ## A370324.P9361838079161855487

`or(A079944(A184185(n)), A184185(n))`
-/

namespace A370324.P9361838079161855487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A079944 (A184185 n).toNat) (A184185 n)

end

end A370324.P9361838079161855487

/-! ## A370324.P10190780213617378230

`A184185(n)+A124762(A126233(n+1))`
-/

namespace A370324.P10190780213617378230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184185 n + A124762 (A126233 (n + 1)).toNat

end

end A370324.P10190780213617378230

/-! ## A370324.P1891423940588854245

`A373601(A224281(2*(n+2)))+A184185(n)`
-/

namespace A370324.P1891423940588854245
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373601 (A224281 (2 * (n + 2))).toNat + A184185 n

end

end A370324.P1891423940588854245

/-!
# A370325: Decimal expansion of exp(1)/(1+exp(1)).

The programs for A370325, there is no canonical definition to state claims against.
-/

/-! ## A370325.P10409965892094752917

`9-A201776(n)`
-/

namespace A370325.P10409965892094752917
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A201776 n

end

end A370325.P10409965892094752917

/-!
# A370326: E.g.f.: exp(Sum_{k>=1} binomial(2*k,k) * x^k).

The programs for A370326, there is no canonical definition to state claims against.
-/

/-! ## A370326.P12424117546118286181

`A000079(n)*A049118(A028310(n))`
-/

namespace A370326.P12424117546118286181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A049118 (A028310 n).toNat

end

end A370326.P12424117546118286181

/-! ## A370326.P8898003186101452709

`A049118(A028310(n))*A296188(A000040(n+1))`
-/

namespace A370326.P8898003186101452709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049118 (A028310 n).toNat * A296188 (A000040 (n + 1)).toNat

end

end A370326.P8898003186101452709

/-!
# A370328: The number of powerful divisors of the powerful numbers.

The programs for A370328, there is no canonical definition to state claims against.
-/

/-! ## A370328.P18238150902567949114

`A000005(A306458(n+1))`
-/

namespace A370328.P18238150902567949114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A306458 (n + 1)).toNat

end

end A370328.P18238150902567949114

/-! ## A370328.P2857533576271622897

`A005361(A001694(n+1))`
-/

namespace A370328.P2857533576271622897
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A001694 (n + 1)).toNat

end

end A370328.P2857533576271622897

/-! ## A370328.P2370189553175593437

`∏{e}[A306458(n+1), #+1]`
-/

namespace A370328.P2370189553175593437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306458 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, (Nat.factorization (f1 n).natAbs p + 1)

end

end A370328.P2370189553175593437

/-! ## A370328.P11289558361263119337

`∏{e}[A001694(1+n), #]`
-/

namespace A370328.P11289558361263119337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A370328.P11289558361263119337

/-! ## A370328.P5165416978635510628

`∏{e}[sqrt(A374291(1+n)), #]`
-/

namespace A370328.P5165416978635510628
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A374291 (1 + n) : ℝ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A370328.P5165416978635510628

/-! ## A370328.P18154096303955862026

`∏{e}[1-A224866(n+1), #]`
-/

namespace A370328.P18154096303955862026
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A224866 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A370328.P18154096303955862026

/-! ## A370328.P496013369100678990

`∏{e}[A076446(n)+a(n-1), #]` with `a(0)=1`
-/

namespace A370328.P496013369100678990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A076446 n + f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A370328.P496013369100678990

/-! ## A370328.P16644308190970692208

`∏{e}[∪[A001597(n+1), A216427(n+1)], #]`
-/

namespace A370328.P16644308190970692208
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001597 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216427 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), Nat.factorization (f1 n) p

end

end A370328.P16644308190970692208

/-! ## A370328.P790199455256180373

`∑{d}[A306458(n+1), A057427(#)]`
-/

namespace A370328.P790199455256180373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306458 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A057427 d

end

end A370328.P790199455256180373

/-! ## A370328.P14331151126139249552

`∏{e}[record[A057521(n+1)], #]`
-/

namespace A370328.P14331151126139249552
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057521 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A370328.P14331151126139249552

/-! ## A370328.P14426583556663530093

`A366763(A001694(2*n+1-n))`
-/

namespace A370328.P14426583556663530093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A366763 (A001694 (2 * n + 1 - n)).toNat

end

end A370328.P14426583556663530093

/-!
# A370329: a(n) is the number of coreful divisors of the n-th powerful number that are also powerful numbers.

The programs for A370329, there is no canonical definition to state claims against.
-/

/-! ## A370329.P16403656851237300643

`A361430(A001694(n+1))`
-/

namespace A370329.P16403656851237300643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361430 (A001694 (n + 1)).toNat

end

end A370329.P16403656851237300643

/-! ## A370329.P12203130726808137031

`∏{e}[A306458(n+1), #]`
-/

namespace A370329.P12203130726808137031
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306458 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A370329.P12203130726808137031

/-! ## A370329.P4988093874792489647

`∏{e}[A001694(n+1)/A084371(n+1), #]`
-/

namespace A370329.P4988093874792489647
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001694 (n + 1) : ℚ) / (A084371 (n + 1) : ℚ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p

end

end A370329.P4988093874792489647

/-! ## A370329.P15030919607910202593

`∏{e}[A001694(n+1), #-1]`
-/

namespace A370329.P15030919607910202593
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001694 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, ((Nat.factorization (f1 n).natAbs p : ℤ) - 1)

end

end A370329.P15030919607910202593

/-! ## A370329.P395814804561406605

`∏{e}[col(2*A374291(n+1)), #-1]`
-/

namespace A370329.P395814804561406605
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (2 * A374291 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n), ((Nat.factorization (f1 n) p : ℤ) - 1)

end

end A370329.P395814804561406605

/-! ## A370329.P15235651239862876331

`A000005(A306458(n+1)/A084371(n+1))`
-/

namespace A370329.P15235651239862876331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (SequenceMachineLib.roundAway ((A306458 (n + 1) : ℚ) / (A084371 (n + 1) : ℚ))).toNat

end

end A370329.P15235651239862876331

/-! ## A370329.P14031518134375862617

`A005361(A306458(n+1))`
-/

namespace A370329.P14031518134375862617
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005361 (A306458 (n + 1)).toNat

end

end A370329.P14031518134375862617

/-! ## A370329.P16411714928130277555

`A190867(A001694(n+1))`
-/

namespace A370329.P16411714928130277555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190867 (A001694 (n + 1)).toNat

end

end A370329.P16411714928130277555

/-!
# A370330: Expansion of e.g.f. C(x,k) satisfying C(x,k) = cos( x*cos(k*x*C(x,k)) ), as a triangle read by rows.

The programs for A370330, there is no canonical definition to state claims against.
-/

/-! ## A370330.P3251634036879428502

`A370332(∑[char[∑[n]]]²-n-1)`
-/

namespace A370330.P3251634036879428502
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370332 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A370330.P3251634036879428502

/-! ## A370330.P4184303086737877754

`A370331(n)*A370430(n)/A370431(n)`
-/

namespace A370330.P4184303086737877754
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370331 n * A370430 n : ℚ) / (A370431 n : ℚ)

end

end A370330.P4184303086737877754

/-! ## A370330.P17172044356336135143

`A370333(n)*A370430(n)/A370433(n)`
-/

namespace A370330.P17172044356336135143
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370333 n * A370430 n : ℚ) / (A370433 n : ℚ)

end

end A370330.P17172044356336135143

/-!
# A370331: Expansion of e.g.f. S(x,k) satisfying S(x,k) = sin( x*cos(k*x*sqrt(1 - S(x,k)^2)) ), as a triangle read by rows.

The programs for A370331, there is no canonical definition to state claims against.
-/

/-! ## A370331.P16542203327440920099

`A370333(∑[2*n]%comp[∑[n]])`
-/

namespace A370331.P16542203327440920099
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370333 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A370331.P16542203327440920099

/-! ## A370331.P2349938850421800866

`A370333(n)*A370431(n)/A370433(n)`
-/

namespace A370331.P2349938850421800866
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370333 n * A370431 n : ℚ) / (A370433 n : ℚ)

end

end A370331.P2349938850421800866

/-!
# A370332: Expansion of e.g.f. D(x,k) satisfying D(x,k) = cos( k*x*cos(x*D(x,k)) ), as a triangle read by rows.

The programs for A370332, there is no canonical definition to state claims against.
-/

/-! ## A370332.P10116042187370758574

`A370330(A061579(n))`
-/

namespace A370332.P10116042187370758574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370330 (A061579 n).toNat

end

end A370332.P10116042187370758574

/-! ## A370332.P6318397894413867581

`A370331(n)/A370431(n)*A370432(n)`
-/

namespace A370332.P6318397894413867581
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370331 n : ℚ) / (A370431 n : ℚ) * (A370432 n : ℚ)

end

end A370332.P6318397894413867581

/-! ## A370332.P9250119349159459454

`A370333(n)*A370432(n)/A370433(n)`
-/

namespace A370332.P9250119349159459454
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370333 n * A370432 n : ℚ) / (A370433 n : ℚ)

end

end A370332.P9250119349159459454

/-!
# A370333: Expansion of e.g.f. T(x,k) satisfying T(x,k) = (1/k) * sin( k*x*cos(x*sqrt(1 - k^2*T(x,k)^2)) ), as a triangle read by rows.

The programs for A370333, there is no canonical definition to state claims against.
-/

/-! ## A370333.P2543250074644183022

`A370331(∑[char[∑[n]]]²-n-1)`
-/

namespace A370333.P2543250074644183022
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370331 ((((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2 : ℕ) : ℤ) - (n : ℤ) - 1).toNat

end

end A370333.P2543250074644183022

/-! ## A370333.P17432443316047096424

`A370331(n)*A370433(n)/A370431(n)`
-/

namespace A370333.P17432443316047096424
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A370331 n * A370433 n : ℚ) / (A370431 n : ℚ)

end

end A370333.P17432443316047096424

/-!
# A370338: Expansion of Product_{n>=1} (1 - 3^(n-1)*x^n) * (1 + 3^(n-1)*x^n)^2.

The programs for A370338, there is no canonical definition to state claims against.
-/

/-! ## A370338.P2656810342849989568

`A065825(A026117(n+1))`
-/

namespace A370338.P2656810342849989568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065825 (A026117 (n + 1)).toNat

end

end A370338.P2656810342849989568

/-! ## A370338.P1127850942127996143

`A018476(A036469(n))-n`
-/

namespace A370338.P1127850942127996143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018476 (A036469 n).toNat - (n : ℤ)

end

end A370338.P1127850942127996143

/-!
# A370340: Expansion of g.f. A(x) satisfying Sum_{n>=0} Product_{k=1..n} (x^(2*k-1) - 3*A(x)) = 1 - 2*Sum_{n>=1} x^(n^2).

The programs for A370340, there is no canonical definition to state claims against.
-/

/-! ## A370340.P14679490282918424543

`2*A338555(a(n-1))` with `a(0)=1`
-/

namespace A370340.P14679490282918424543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * A338555 (a (n - 1)).toNat

end

end A370340.P14679490282918424543

/-! ## A370340.P11302715088295209202

`A074712(A150737(n))`
-/

namespace A370340.P11302715088295209202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074712 (A150737 n).toNat

end

end A370340.P11302715088295209202

/-! ## A370340.P10248851243452742216

`∑[A002024(A352624(n))]`
-/

namespace A370340.P10248851243452742216
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (A352624 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370340.P10248851243452742216

/-! ## A370340.P14729702292127087504

`∑[A112970(A268600(n))]`
-/

namespace A370340.P14729702292127087504
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112970 (A268600 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370340.P14729702292127087504

/-!
# A370342: Expansion of g.f. A(x) satisfying 1 - 2*Sum_{n>=1} (x^n - 2*A(x))^n = Product_{k>=1} (1 - x^(2*k)) * (1 + x^k - 2*A(x))^2 / (1 + x^(2*k) - 2*A(x))^2.

The programs for A370342, there is no canonical definition to state claims against.
-/

/-! ## A370342.P4823194747146800532

`A227858(n+1)+A043096(A262910(n))`
-/

namespace A370342.P4823194747146800532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227858 (n + 1) + A043096 (A262910 n).toNat

end

end A370342.P4823194747146800532

/-!
# A370343: Expansion of g.f. A(x) satisfying 1 - Sum_{n>=1} (x^n - 3*A(x))^n = Product_{k>=1} (1 - x^(2*k)) * (1 + x^k - 3*A(x))^2 / (1 + x^(2*k) - 3*A(x))^2.

The programs for A370343, there is no canonical definition to state claims against.
-/

/-! ## A370343.P14516863553345892855

`A043096(A379203(n+1)+1)`
-/

namespace A370343.P14516863553345892855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A043096 (A379203 (n + 1) + 1).toNat

end

end A370343.P14516863553345892855

/-!
# A370345: Expansion of g.f. A(x) satisfying 1 - 2*Sum_{n>=1} Product_{k=1..n} (x^(2*k-1) - 2*A(x)) = Product_{k>=1} (1 - x^(2*k)) * (1 + x^k - 2*A(x))^2 / (1 + x^(2*k) - 2*A(x))^2.

The programs for A370345, there is no canonical definition to state claims against.
-/

/-! ## A370345.P11748859502745222881

`A028310(A389435(n))`
-/

namespace A370345.P11748859502745222881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 (A389435 n).toNat

end

end A370345.P11748859502745222881

/-! ## A370345.P10057420173330790761

`A389435(A038106(n+1))`
-/

namespace A370345.P10057420173330790761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A389435 (A038106 (n + 1)).toNat

end

end A370345.P10057420173330790761

/-!
# A370346: Expansion of g.f. A(x) satisfying 1 - Sum_{n>=1} Product_{k=1..n} (x^(2*k-1) - 3*A(x)) = Product_{k>=1} (1 - x^(2*k)) * (1 + x^k - 3*A(x))^2 / (1 + x^(2*k) - 3*A(x))^2.

The programs for A370346, there is no canonical definition to state claims against.
-/

/-! ## A370346.P5620948019730326823

`∑[A004277(floor((A092690(n)/2)²))+n]`
-/

namespace A370346.P5620948019730326823
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 ⌊((A092690 n : ℚ) / 2) ^ 2⌋.toNat + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370346.P5620948019730326823

/-!
# A370347: Number T(n,k) of partitions of [3n] into n sets of size 3 having exactly k sets {3j-2,3j-1,3j} (1<=j<=n); triangle T(n,k), n>=0, 0<=k<=n, read by rows.

The programs for A370347, the canonical program `A370347.P4034947934020754218` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370347 has offset 0).

The definition of A370347 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370347.P4034947934020754218

`C(row(n), col(n))*A370357(row(n)-col(n))`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A370347

/-- `C(row(n), col(n))*A370357(row(n)-col(n))` -/
def P4034947934020754218.Spec : Prop :=
  ∀ n, P4034947934020754218.a n = A370347 n

theorem P4034947934020754218.correct : P4034947934020754218.Spec := by
  intro n
  simp only [A370347]

end A370347

/-! ## A370347.P17152118766549953975

`A007318(n)*A370357(row(n)-col(n))`
-/

namespace A370347.P17152118766549953975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A370357 (SequenceMachineLib.triRow n - SequenceMachineLib.triCol n)

end

end A370347.P17152118766549953975

namespace A370347

/-- `A007318(n)*A370357(row(n)-col(n))` -/
def P17152118766549953975.Spec : Prop :=
  ∀ n, P17152118766549953975.a n = A370347 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P17152118766549953975.correct : P17152118766549953975.Spec := by
  sequence_tactic Tactics.offset_window_closers [A370347] [A370347.P17152118766549953975.a, A370347.P4034947934020754218.a] []

end A370347

/-! ## A370347.P1948279839566932577

`A061816(A339350(n+1)²)`
-/

namespace A370347.P1948279839566932577
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061816 (A339350 (n + 1) ^ 2).toNat

end

end A370347.P1948279839566932577

namespace A370347

/-- `A061816(A339350(n+1)²)` -/
def P1948279839566932577.Spec : Prop :=
  ∀ n, P1948279839566932577.a n = A370347 n

end A370347

/-!
# A370348: Numbers k such that there are fewer divisors of prime indices of k than there are prime indices of k.

The programs for A370348, there is no canonical definition to state claims against.
-/

/-! ## A370348.P11660885407007642776

`comp[A371170(n+1)-1]+1`
-/

namespace A370348.P11660885407007642776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371170 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A370348.P11660885407007642776

/-! ## A370348.P2218128656996476884

`lt[A070080(A376198(2*n+1)), A140185(n)]`
-/

namespace A370348.P2218128656996476884
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070080 (A376198 (2 * n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140185 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A370348.P2218128656996476884

/-! ## A370348.P3913322122281392052

`A355740(lt[A284499(n), A326647(3*(n+1))])`
-/

namespace A370348.P3913322122281392052
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284499 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326647 (3 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355740 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A370348.P3913322122281392052

/-! ## A370348.P5960164135795175102

`lt[A370820(n+1), ∑{e}[n+1, #]]+1`
-/

namespace A370348.P5960164135795175102
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370820 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f3 n), Nat.factorization (f3 n) p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A370348.P5960164135795175102

/-! ## A370348.P9000751293292089711

`lt[A370820(n+1), A001222(n+1)]+1`
-/

namespace A370348.P9000751293292089711
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370820 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A370348.P9000751293292089711

/-!
# A370349: a(n) is the number of integer triples (x,y,z) satisfying a system of linear inequalities and congruences specified in the comments.

The programs for A370349, the canonical program `A370349.P7129333881566646392` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370349 has offset 0).

The definition of A370349 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370349.P2260347403078090352

`ogf((1+3x+3x^2+x^3)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))`
-/

namespace A370349.P2260347403078090352
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 3, 1] [1, -3, 3, -2, 3, -3, 1] n

end

end A370349.P2260347403078090352

namespace A370349

/-- `ogf((1+3x+3x^2+x^3)/(1-3x+3x^2-2x^3+3x^4-3x^5+x^6))` -/
def P2260347403078090352.Spec : Prop :=
  ∀ n, P2260347403078090352.a n = A370349 n

/-- Found by the tactic `generating_function_floor`. -/
theorem P2260347403078090352.correct : P2260347403078090352.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370349, Nat.add_sub_cancel, A370349.P2260347403078090352.a, A370349.P7129333881566646392.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 6) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try norm_cast
      try push_cast
      first | omega | (obtain ⟨k, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ : ∃ k, m = 9 * k ∨ m = 9 * k + 1 ∨ m = 9 * k + 2 ∨ m = 9 * k + 3 ∨ m = 9 * k + 4 ∨ m = 9 * k + 5 ∨ m = 9 * k + 6 ∨ m = 9 * k + 7 ∨ m = 9 * k + 8 := ⟨m / 9, by omega⟩ <;> push_cast <;> ring_nf <;> omega)

end A370349

/-! ## A370349.P7129333881566646392

`floor((10+24*n+18*n²+4*n^3)/9)`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370349

/-- `floor((10+24*n+18*n²+4*n^3)/9)` -/
def P7129333881566646392.Spec : Prop :=
  ∀ n, P7129333881566646392.a n = A370349 n

theorem P7129333881566646392.correct : P7129333881566646392.Spec := by
  intro n
  simp only [A370349]

end A370349

/-! ## A370349.P10085562745400898634

`(A141530(n+2)-A102283(n))/9`
-/

namespace A370349.P10085562745400898634
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A141530 (n + 2) - A102283 n : ℚ) / 9

end

end A370349.P10085562745400898634

namespace A370349

/-- `(A141530(n+2)-A102283(n))/9` -/
def P10085562745400898634.Spec : Prop :=
  ∀ n, P10085562745400898634.a n = (A370349 n : ℚ)

end A370349

/-! ## A370349.P8966893700473113621

`∑[∑[a(n-3)+8]]` with `a(0)=1, a(1)=4, a(2)=7`
-/

namespace A370349.P8966893700473113621
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 7] fun n f2 =>
  f2 (n - 3) + 8

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P8966893700473113621

namespace A370349

/-- `∑[∑[a(n-3)+8]]` -/
def P8966893700473113621.Spec : Prop :=
  ∀ n, (P8966893700473113621.a n : ℤ) = A370349 n

end A370349

/-! ## A370349.P220507425148863473

`∑[record[floor((xor(1, n)+1)²/3)]]`
-/

namespace A370349.P220507425148863473
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((Nat.xor 1 n + 1) ^ 2 : ℚ) / 3⌋

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P220507425148863473

namespace A370349

/-- `∑[record[floor((xor(1, n)+1)²/3)]]` -/
def P220507425148863473.Spec : Prop :=
  ∀ n, P220507425148863473.a n = A370349 n

end A370349

/-! ## A370349.P13021736793711820622

`∑[∑[∑[(n²+1)%3]+n]]`
-/

namespace A370349.P13021736793711820622
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n ^ 2 + 1) % 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P13021736793711820622

namespace A370349

/-- `∑[∑[∑[(n²+1)%3]+n]]` -/
def P13021736793711820622.Spec : Prop :=
  ∀ n, (P13021736793711820622.a n : ℤ) = A370349 n

end A370349

/-! ## A370349.P3665684809117008994

`∑[∑[∑[floor(a(n-3))]]]` with `a(0)=1, a(1)=3, a(2)=3, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A370349.P3665684809117008994
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 3, 2] fun n f3 =>
  f3 (n - 3)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P3665684809117008994

namespace A370349

/-- `∑[∑[∑[floor(a(n-3))]]]` -/
def P3665684809117008994.Spec : Prop :=
  ∀ n, (P3665684809117008994.a n : ℤ) = A370349 n

end A370349

/-! ## A370349.P18411616982264490118

`∑[∑[∑[5-a(a(n-3))]]]` with `a(0)=1, a(1)=3, a(2)=3`
-/

namespace A370349.P18411616982264490118
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 3] fun n f3 =>
  5 - f3 (f3 (n - 3)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P18411616982264490118

namespace A370349

/-- `∑[∑[∑[5-a(a(n-3))]]]` -/
def P18411616982264490118.Spec : Prop :=
  ∀ n, P18411616982264490118.a n = A370349 n

end A370349

/-! ## A370349.P750235325320577901

`floor(a(n-1)+(2*(n+1))²/3)` with `a(0)=1`
-/

namespace A370349.P750235325320577901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊(a (n - 1) : ℚ) + ((2 * (n + 1)) ^ 2 : ℚ) / 3⌋

end

end A370349.P750235325320577901

namespace A370349

/-- `floor(a(n-1)+(2*(n+1))²/3)` -/
def P750235325320577901.Spec : Prop :=
  ∀ n, P750235325320577901.a n = A370349 n

end A370349

/-! ## A370349.P7469094493276539951

`∑[∑[A047537(n+1)]]`
-/

namespace A370349.P7469094493276539951
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047537 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P7469094493276539951

namespace A370349

/-- `∑[∑[A047537(n+1)]]` -/
def P7469094493276539951.Spec : Prop :=
  ∀ n, P7469094493276539951.a n = A370349 n

end A370349

/-! ## A370349.P9902329673044464034

`A001860(n)+∑[n+1]`
-/

namespace A370349.P9902329673044464034
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001860 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A370349.P9902329673044464034

namespace A370349

/-- `A001860(n)+∑[n+1]` -/
def P9902329673044464034.Spec : Prop :=
  ∀ n, P9902329673044464034.a n = A370349 n

end A370349

/-! ## A370349.P6563898889573963139

`A212983(n)+A034198(n+1)`
-/

namespace A370349.P6563898889573963139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212983 n + A034198 (n + 1)

end

end A370349.P6563898889573963139

namespace A370349

/-- `A212983(n)+A034198(n+1)` -/
def P6563898889573963139.Spec : Prop :=
  ∀ n, P6563898889573963139.a n = A370349 n

end A370349

/-! ## A370349.P4242725257299249140

`∑[A256320(n+1)]`
-/

namespace A370349.P4242725257299249140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256320 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P4242725257299249140

namespace A370349

/-- `∑[A256320(n+1)]` -/
def P4242725257299249140.Spec : Prop :=
  ∀ n, P4242725257299249140.a n = A370349 n

end A370349

/-! ## A370349.P5285897371011638199

`∑[A115285(n+1)-2]`
-/

namespace A370349.P5285897371011638199
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115285 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P5285897371011638199

namespace A370349

/-- `∑[A115285(n+1)-2]` -/
def P5285897371011638199.Spec : Prop :=
  ∀ n, P5285897371011638199.a n = A370349 n

end A370349

/-! ## A370349.P5403209149376488553

`A212971(n+1)+A060999(n+1)`
-/

namespace A370349.P5403209149376488553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212971 (n + 1) + A060999 (n + 1)

end

end A370349.P5403209149376488553

namespace A370349

/-- `A212971(n+1)+A060999(n+1)` -/
def P5403209149376488553.Spec : Prop :=
  ∀ n, P5403209149376488553.a n = A370349 n

end A370349

/-! ## A370349.P11415992216949647439

`A299261(n+1)-A001845(n+1)`
-/

namespace A370349.P11415992216949647439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299261 (n + 1) - A001845 (n + 1)

end

end A370349.P11415992216949647439

namespace A370349

/-- `A299261(n+1)-A001845(n+1)` -/
def P11415992216949647439.Spec : Prop :=
  ∀ n, P11415992216949647439.a n = A370349 n

end A370349

/-! ## A370349.P9141439343477480364

`A001845(n+1)-A299265(n+1)`
-/

namespace A370349.P9141439343477480364
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001845 (n + 1) - A299265 (n + 1)

end

end A370349.P9141439343477480364

namespace A370349

/-- `A001845(n+1)-A299265(n+1)` -/
def P9141439343477480364.Spec : Prop :=
  ∀ n, P9141439343477480364.a n = A370349 n

end A370349

/-! ## A370349.P963751713898526353

`A014125(2*n)`
-/

namespace A370349.P963751713898526353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014125 (2 * n)

end

end A370349.P963751713898526353

namespace A370349

/-- `A014125(2*n)` -/
def P963751713898526353.Spec : Prop :=
  ∀ n, P963751713898526353.a n = A370349 n

/-- Found by the tactic `unfold_references`. -/
theorem P963751713898526353.correct : P963751713898526353.Spec := by
  intro n
  simp only [A370349, Nat.add_sub_cancel, A370349.P963751713898526353.a, A370349.P7129333881566646392.a, A014125, A014125.P12104461457447797973.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A370349

/-! ## A370349.P2195844611569465483

`∑[A229154(2*(n+1))]`
-/

namespace A370349.P2195844611569465483
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229154 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P2195844611569465483

namespace A370349

/-- `∑[A229154(2*(n+1))]` -/
def P2195844611569465483.Spec : Prop :=
  ∀ n, P2195844611569465483.a n = A370349 n

end A370349

/-! ## A370349.P6574784749384336479

`∑[A239231(2*(n+1))]`
-/

namespace A370349.P6574784749384336479
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A239231 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370349.P6574784749384336479

namespace A370349

/-- `∑[A239231(2*(n+1))]` -/
def P6574784749384336479.Spec : Prop :=
  ∀ n, P6574784749384336479.a n = A370349 n

end A370349

/-!
# A370352: The smallest number such that n or more numbers k exist with k - a(n) = sopfr(k) + sopfr(a(n)), where sopfr(m) is the sum of the primes dividing m with repetition.

The programs for A370352, there is no canonical definition to state claims against.
-/

/-! ## A370352.P15532543729610561903

`A304328(A370356(n+1))`
-/

namespace A370352.P15532543729610561903
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304328 (A370356 (n + 1)).toNat

end

end A370352.P15532543729610561903

/-! ## A370352.P8216682947652326663

`A188134(A161122(n)+4)`
-/

namespace A370352.P8216682947652326663
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188134 (A161122 n + 4).toNat

end

end A370352.P8216682947652326663

/-!
# A370354: Composite numbers k that share a factor with sopfr(k), the sum of the primes dividing k, with repetition.

The programs for A370354, the canonical program `A370354.P16956646947341725089` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370354 has offset 1).

The definition of A370354 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 3422 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370354.P16956646947341725089

`lt[A089026(n+1), A082299(n+1)]+1`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A370354

/-- `lt[A089026(n+1), A082299(n+1)]+1` -/
def P16956646947341725089.Spec : Prop :=
  ∀ n, (P16956646947341725089.a n : ℤ) = A370354 (n + 1)

theorem P16956646947341725089.correct : P16956646947341725089.Spec := by
  intro n
  simp only [A370354, Nat.add_sub_cancel]

end A370354

/-! ## A370354.P7780004132416420657

`lt[A067722(n^A342592(3*n+2)), n]`
-/

namespace A370354.P7780004132416420657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067722 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A342592 (3 * n + 2) : ℤ))).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370354.P7780004132416420657

namespace A370354

/-- `lt[A067722(n^A342592(3*n+2)), n]` -/
def P7780004132416420657.Spec : Prop :=
  ∀ n, (P7780004132416420657.a n : ℤ) = A370354 (n + 1)

end A370354

/-! ## A370354.P14467888668769809911

`lt[A067722(C(n, A342592(3*n+2))), n]`
-/

namespace A370354.P14467888668769809911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067722 (Nat.choose n (A342592 (3 * n + 2)).toNat)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A370354.P14467888668769809911

namespace A370354

/-- `lt[A067722(C(n, A342592(3*n+2))), n]` -/
def P14467888668769809911.Spec : Prop :=
  ∀ n, (P14467888668769809911.a n : ℤ) = A370354 (n + 1)

end A370354

/-! ## A370354.P18251885934204672797

`lt[A279387(3*(n+1)), A001222(n+2)]+2`
-/

namespace A370354.P18251885934204672797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279387 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001222 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A370354.P18251885934204672797

namespace A370354

/-- `lt[A279387(3*(n+1)), A001222(n+2)]+2` -/
def P18251885934204672797.Spec : Prop :=
  ∀ n, (P18251885934204672797.a n : ℤ) = A370354 (n + 1)

end A370354

/-!
# A370356: a(n) is the smallest number such that exactly n numbers k exist with k - a(n) = sopfr(k) + sopfr(a(n)), where sopfr(m) is the sum of the primes dividing m with repetition.

The programs for A370356, there is no canonical definition to state claims against.
-/

/-! ## A370356.P1506442571822874711

`A370352(n+1)-A005928(A057969(n))`
-/

namespace A370356.P1506442571822874711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370352 (n + 1) - A005928 (A057969 n).toNat

end

end A370356.P1506442571822874711

/-! ## A370356.P1753055190376345992

`A178764(A291232(n))*A370352(n+1)`
-/

namespace A370356.P1753055190376345992
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178764 (A291232 n).toNat * A370352 (n + 1)

end

end A370356.P1753055190376345992

/-!
# A370357: Number of partitions of [3n] into n sets of size 3 avoiding any set {3j-2,3j-1,3j} (1<=j<=n).

The programs for A370357, the canonical program `A370357.P17837870967034224486` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370357 has offset 0).

The definition of A370357 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370357.P17837870967034224486

`∑{#}[n, (-1)^(n-#)*C(n, #)*A025035(#)]`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370357

/-- `∑{#}[n, (-1)^(n-#)*C(n, #)*A025035(#)]` -/
def P17837870967034224486.Spec : Prop :=
  ∀ n, P17837870967034224486.a n = (A370357 n : ℚ)

end A370357

/-! ## A370357.P3354988726158138390

`A025035(n)-A370358(n)`
-/

namespace A370357.P3354988726158138390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025035 n - A370358 n

end

end A370357.P3354988726158138390

namespace A370357

/-- `A025035(n)-A370358(n)` -/
def P3354988726158138390.Spec : Prop :=
  ∀ n, P3354988726158138390.a n = A370357 n

end A370357

/-! ## A370357.P17641753142614494966

`A370347(∑[n])`
-/

namespace A370357.P17641753142614494966
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370347 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370357.P17641753142614494966

namespace A370357

/-- `A370347(∑[n])` -/
def P17641753142614494966.Spec : Prop :=
  ∀ n, P17641753142614494966.a n = A370357 n

end A370357

/-!
# A370358: Number of partitions of [3n] into n sets of size 3 having at least one set {3j-2,3j-1,3j} (1<=j<=n).

The programs for A370358, the canonical program `A370358.P5165562145281802693` is in `Seq.B002.C008`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370358 has offset 0).

The definition of A370358 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370358.P16142331860022704820

`∑{#}[n-1, (-1)^(n-#+1)*C(n, #)*A025035(#)]`
-/

namespace A370358.P16142331860022704820
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1 : ℚ) ^ ((n : ℤ) - (k : ℤ) + 1 : ℤ) * (Nat.choose n k : ℚ) * (A025035 k : ℚ)

end

end A370358.P16142331860022704820

namespace A370358

/-- `∑{#}[n-1, (-1)^(n-#+1)*C(n, #)*A025035(#)]` -/
def P16142331860022704820.Spec : Prop :=
  ∀ n, P16142331860022704820.a n = (A370358 n : ℚ)

end A370358

/-! ## A370358.P15382220040297023900

`∑{#}[n-1, A370347(C(n+1, 2)+#+1)]`
-/

namespace A370358.P15382220040297023900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, A370347 (Nat.choose (n + 1) 2 + (k + 1))

end

end A370358.P15382220040297023900

namespace A370358

/-- `∑{#}[n-1, A370347(C(n+1, 2)+#+1)]` -/
def P15382220040297023900.Spec : Prop :=
  ∀ n, P15382220040297023900.a n = A370358 n

end A370358

/-! ## A370358.P5165562145281802693

`A025035(n)-A370357(n)`

The canonical program, it is in `Seq.B002.C008`.
-/

namespace A370358

/-- `A025035(n)-A370357(n)` -/
def P5165562145281802693.Spec : Prop :=
  ∀ n, P5165562145281802693.a n = A370358 n

theorem P5165562145281802693.correct : P5165562145281802693.Spec := by
  intro n
  simp only [A370358]

end A370358

/-! ## A370358.P10633989236942425637

`A025035(n)-A370347(A000217(n))`
-/

namespace A370358.P10633989236942425637
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025035 n - A370347 (A000217 n).toNat

end

end A370358.P10633989236942425637

namespace A370358

/-- `A025035(n)-A370347(A000217(n))` -/
def P10633989236942425637.Spec : Prop :=
  ∀ n, P10633989236942425637.a n = A370358 n

end A370358

/-! ## A370358.P9592384298730097700

`A370363(A141214(n+1)-1)`
-/

namespace A370358.P9592384298730097700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370363 (A141214 (n + 1) - 1).toNat

end

end A370358.P9592384298730097700

namespace A370358

/-- `A370363(A141214(n+1)-1)` -/
def P9592384298730097700.Spec : Prop :=
  ∀ n, P9592384298730097700.a n = A370358 n

end A370358

/-!
# A370359: Imaginary part of (n + n*i)^n where i = sqrt(-1).

The programs for A370359, the canonical program `A370359.P3050715892632633690` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370359 has offset 0).

The definition of A370359 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370359.P6657628279344842353

`n^n*∑{#}[floor((n-1)/2), C(n, 2*#+1)*(-1)^#]`
-/

namespace A370359.P6657628279344842353
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((n : ℤ) - 1 : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℤ) * (∑ k ∈ Finset.range (f1 n + 1).toNat, (Nat.choose n (2 * k + 1) : ℤ) * (-1) ^ k)

end

end A370359.P6657628279344842353

namespace A370359

/-- `n^n*∑{#}[floor((n-1)/2), C(n, 2*#+1)*(-1)^#]` -/
def P6657628279344842353.Spec : Prop :=
  ∀ n, P6657628279344842353.a n = A370359 n

end A370359

/-! ## A370359.P3050715892632633690

`n^n*A009545(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370359

/-- `n^n*A009545(n)` -/
def P3050715892632633690.Spec : Prop :=
  ∀ n, P3050715892632633690.a n = A370359 n

theorem P3050715892632633690.correct : P3050715892632633690.Spec := by
  intro n
  simp only [A370359]

end A370359

/-! ## A370359.P8989723115156062731

`n^n*A138231(2*n)`
-/

namespace A370359.P8989723115156062731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n ^ n : ℤ) * A138231 (2 * n)

end

end A370359.P8989723115156062731

namespace A370359

/-- `n^n*A138231(2*n)` -/
def P8989723115156062731.Spec : Prop :=
  ∀ n, P8989723115156062731.a n = A370359 n

end A370359

/-! ## A370359.P14874308395077918468

`∑{#}[n-1, (-1)^floor(#/2)*C(n-1, #)]*A000312(n)`
-/

namespace A370359.P14874308395077918468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (∑ k ∈ Finset.range (f1 n + 1).toNat, (-1 : ℚ) ^ (⌊(k : ℚ) / 2⌋ : ℤ) * (Nat.choose ((n : ℤ) - 1).toNat k : ℚ)) * (A000312 n : ℚ)

end

end A370359.P14874308395077918468

namespace A370359

/-- `∑{#}[n-1, (-1)^floor(#/2)*C(n-1, #)]*A000312(n)` -/
def P14874308395077918468.Spec : Prop :=
  ∀ n, P14874308395077918468.a n = (A370359 n : ℚ)

end A370359

/-! ## A370359.P3845303460104455984

`Δ[-A146559(n)]*A000312(n)`
-/

namespace A370359.P3845303460104455984
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A146559 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A000312 n

end

end A370359.P3845303460104455984

namespace A370359

/-- `Δ[-A146559(n)]*A000312(n)` -/
def P3845303460104455984.Spec : Prop :=
  ∀ n, P3845303460104455984.a n = A370359 n

end A370359

/-! ## A370359.P10888364511025586761

`floor(A106664(n+1)/2)*A000312(n)`
-/

namespace A370359.P10888364511025586761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A106664 (n + 1) : ℚ) / 2⌋ * A000312 n

end

end A370359.P10888364511025586761

namespace A370359

/-- `floor(A106664(n+1)/2)*A000312(n)` -/
def P10888364511025586761.Spec : Prop :=
  ∀ n, P10888364511025586761.a n = A370359 n

end A370359

/-! ## A370359.P18406561954599529530

`A046978(n)*A158780(n+2)*A000312(n)`
-/

namespace A370359.P18406561954599529530
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046978 n * A158780 (n + 2) * A000312 n

end

end A370359.P18406561954599529530

namespace A370359

/-- `A046978(n)*A158780(n+2)*A000312(n)` -/
def P18406561954599529530.Spec : Prop :=
  ∀ n, P18406561954599529530.a n = A370359 n

end A370359

/-!
# A370360: Number of labeled semisimple rings with n elements.

The programs for A370360, there is no canonical definition to state claims against.
-/

/-! ## A370360.P10434844390757581140

`record[∏{e}[4*n, #!]]`
-/

namespace A370360.P10434844390757581140
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), Nat.factorial (Nat.factorization (f2 n) p)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370360.P10434844390757581140

/-! ## A370360.P10876853311681179685

`((n+1)^round(atan(n)))!`
-/

namespace A370360.P10876853311681179685
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway ((n + 1 : ℚ) ^ (SequenceMachineLib.roundAway (Real.arctan (n : ℝ)) : ℤ))).toNat

end

end A370360.P10876853311681179685

/-! ## A370360.P4471124287199432774

`C(n+1, round(atan(n)))!`
-/

namespace A370360.P4471124287199432774
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Nat.choose (n + 1) (SequenceMachineLib.roundAway (Real.arctan (n : ℝ))).toNat)

end

end A370360.P4471124287199432774

/-! ## A370360.P3446225345116082536

`log2(runs[floor(log2(n+2))])!`
-/

namespace A370360.P3446225345116082536
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (SequenceMachineLib.roundAway (Real.logb 2 ((SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n : ℕ) : ℝ))).toNat

end

end A370360.P3446225345116082536

/-! ## A370360.P17137207807145671771

`record[∑{e}[2*n, #+1]!]`
-/

namespace A370360.P17137207807145671771
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (∑ p ∈ Nat.primeFactors (f2 n), (Nat.factorization (f2 n) p + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370360.P17137207807145671771

/-!
# A370362: Numbers k such that any two consecutive decimal digits of k^2 differ by 1 after arranging the digits in decreasing order.

The programs for A370362, there is no canonical definition to state claims against.
-/

/-! ## A370362.P10201678976131516701

`sqrt(A370610(n+1))`
-/

namespace A370362.P10201678976131516701
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A370610 (n + 1) : ℝ)

end

end A370362.P10201678976131516701

/-!
# A370363: Number A(n,k) of partitions of [k*n] into n sets of size k having at least one set of consecutive numbers whose maximum (if k>0) is a multiple of k; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A370363, there is no canonical definition to state claims against.
-/

/-! ## A370363.P16687856588095421346

`A361948(n%A300785(n))-A370366(n)`
-/

namespace A370363.P16687856588095421346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 (Int.tmod (n : ℤ) (A300785 n)).toNat - A370366 n

end

end A370363.P16687856588095421346

/-! ## A370363.P17084426620458460749

`A361948(n)-A370366(n)`
-/

namespace A370363.P17084426620458460749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 n - A370366 n

end

end A370363.P17084426620458460749

/-! ## A370363.P13217946935574889221

`A327522(A180803(n+1))`
-/

namespace A370363.P13217946935574889221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A327522 (A180803 (n + 1)).toNat

end

end A370363.P13217946935574889221

/-! ## A370363.P603986650827048179

`A304118(A208597(n+1))`
-/

namespace A370363.P603986650827048179
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304118 (A208597 (n + 1)).toNat

end

end A370363.P603986650827048179

/-! ## A370363.P8364130537171659394

`A185620(A242095(n))-A010054(n)`
-/

namespace A370363.P8364130537171659394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185620 (A242095 n).toNat - A010054 n

end

end A370363.P8364130537171659394

/-!
# A370364: Number of partitions of [n^2] into n sets of size n having at least one set of consecutive numbers whose maximum (if n>0) is a multiple of n.

The programs for A370364, there is no canonical definition to state claims against.
-/

/-! ## A370364.P5357210954163419727

`A370363(C(n+n+1, 2)+n)`
-/

namespace A370364.P5357210954163419727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370363 (Nat.choose (n + n + 1) 2 + n)

end

end A370364.P5357210954163419727

/-! ## A370364.P17873894403904161102

`A370363(∑[4*n])`
-/

namespace A370364.P17873894403904161102
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370363 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370364.P17873894403904161102

/-! ## A370364.P11674785683191185437

`A057599(n)-A370367(n)`
-/

namespace A370364.P11674785683191185437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057599 n - A370367 n

end

end A370364.P11674785683191185437

/-!
# A370365: Total sum over all j in [n] of the number of partitions of [j*(n-j)] into (n-j) sets of size j having at least one set of consecutive numbers whose maximum (if j>0) is a multiple of j.

The programs for A370365, there is no canonical definition to state claims against.
-/

/-! ## A370365.P3239453054463795155

`A370407(n)-A370368(n)`
-/

namespace A370365.P3239453054463795155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370407 n - A370368 n

end

end A370365.P3239453054463795155

/-!
# A370366: Number A(n,k) of partitions of [k*n] into n sets of size k having no set of consecutive numbers whose maximum (if k>0) is a multiple of k; square array A(n,k), n>=0, k>=0, read by antidiagonals.

The programs for A370366, there is no canonical definition to state claims against.
-/

/-! ## A370366.P565112483427002215

`A361948(n)-A370363(n)`
-/

namespace A370366.P565112483427002215
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 n - A370363 n

end

end A370366.P565112483427002215

/-! ## A370366.P14123405763061847875

`A361948(n)-A327522(A180803(n+1))`
-/

namespace A370366.P14123405763061847875
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 n - A327522 (A180803 (n + 1)).toNat

end

end A370366.P14123405763061847875

/-! ## A370366.P2293247208891812277

`A361948(n)-(A185620(A242095(n))-A010054(n))`
-/

namespace A370366.P2293247208891812277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 n - (A185620 (A242095 n).toNat - A010054 n)

end

end A370366.P2293247208891812277

/-! ## A370366.P5907853232143673696

`A361948(n)-A372565(A325551(n+1))%A193842(n)`
-/

namespace A370366.P5907853232143673696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 n - Int.tmod (A372565 (A325551 (n + 1)).toNat) (A193842 n)

end

end A370366.P5907853232143673696

/-! ## A370366.P16872780534361958598

`A361948(n)-A283826(A065553(n))`
-/

namespace A370366.P16872780534361958598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361948 n - A283826 (A065553 n).toNat

end

end A370366.P16872780534361958598

/-!
# A370367: Number of partitions of [n^2] into n sets of size n having no set of consecutive numbers whose maximum (if k>n) is a multiple of n.

The programs for A370367, there is no canonical definition to state claims against.
-/

/-! ## A370367.P619991629843175938

`A370366(C(n+n+1, 2)+n)`
-/

namespace A370367.P619991629843175938
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370366 (Nat.choose (n + n + 1) 2 + n)

end

end A370367.P619991629843175938

/-! ## A370367.P2261631268922848105

`A370366(∑[4*n])`
-/

namespace A370367.P2261631268922848105
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370366 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A370367.P2261631268922848105

/-! ## A370367.P7906850383706279887

`A057599(n)-A370364(n)`
-/

namespace A370367.P7906850383706279887
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057599 n - A370364 n

end

end A370367.P7906850383706279887

/-! ## A370367.P7984621288866709903

`∑{#}[n, (-1)^#*C(n, #)*((n-#)*n)!/(n!^(n-#)*(n-#)!)]`
-/

namespace A370367.P7984621288866709903
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), ((-1) ^ k * (Nat.choose n k : ℤ) : ℚ) * ((Nat.factorial (((n : ℤ) - (k : ℤ)) * (n : ℤ)).toNat : ℚ) / ((Nat.factorial n : ℚ) ^ ((n : ℤ) - (k : ℤ) : ℤ) * (Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℚ)))

end

end A370367.P7984621288866709903

/-!
# A370368: Total sum over all j in [n] of the number of partitions of [j*(n-j)] into (n-j) sets of size j having no set of consecutive numbers whose maximum (if j>0) is a multiple of j.

The programs for A370368, there is no canonical definition to state claims against.
-/

/-! ## A370368.P7673206651700658003

`A370407(n)-A370365(n)`
-/

namespace A370368.P7673206651700658003
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A370407 n - A370365 n

end

end A370368.P7673206651700658003

/-! ## A370368.P9900078952780785168

`row(A241091(A124302(n)))`
-/

namespace A370368.P9900078952780785168
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A241091 (A124302 n).toNat).toNat

end

end A370368.P9900078952780785168

/-! ## A370368.P9483835556099368581

`A241827(A099131(n+1))`
-/

namespace A370368.P9483835556099368581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241827 (A099131 (n + 1)).toNat

end

end A370368.P9483835556099368581

/-!
# A370369: a(n) = n! + Sum_{k=1..n-1} (n-k)*k! = n! + A014145(n-1); for n >= 2, number of m such that any two consecutive digits of the base-n expansion of m differ by 1 after arranging the digits in decreasing order.

The programs for A370369, the canonical program `A370369.P10592005557351599252` is in `Seq.B001.C014`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370369 has offset 1).

The definition of A370369 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370369.P15047417084633231902

`(n+1)!+∑{#}[n-1, (n+1-(#+1))*(#+1)!]`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A370369.P15047417084633231902
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) + ∑ k ∈ Finset.range (f1 n + 1).toNat, ((n + 1 : ℤ) - (k + 1 : ℤ)) * (Nat.factorial (k + 1) : ℤ)

end

end A370369.P15047417084633231902

namespace A370369

/-- `(n+1)!+∑{#}[n-1, (n+1-(#+1))*(#+1)!]` -/
def P15047417084633231902.Spec : Prop :=
  ∀ n, P15047417084633231902.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P10592005557351599252

`(n+1)!+A014145(n)`

The canonical program, it is in `Seq.B001.C014`.
-/

namespace A370369

/-- `(n+1)!+A014145(n)` -/
def P10592005557351599252.Spec : Prop :=
  ∀ n, P10592005557351599252.a n = A370369 (n + 1)

theorem P10592005557351599252.correct : P10592005557351599252.Spec := by
  intro n
  simp only [A370369, Nat.add_sub_cancel]

end A370369

/-! ## A370369.P16724841243632749484

`(1+n)*∑[n!]-n`
-/

namespace A370369.P16724841243632749484
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((1 + n) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - (n : ℤ)

end

end A370369.P16724841243632749484

namespace A370369

/-- `(1+n)*∑[n!]-n` -/
def P16724841243632749484.Spec : Prop :=
  ∀ n, P16724841243632749484.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P11195860720364558600

`(n+1)!-∑[1-∑[n!]]`
-/

namespace A370369.P11195860720364558600
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℤ) - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A370369.P11195860720364558600

namespace A370369

/-- `(n+1)!-∑[1-∑[n!]]` -/
def P11195860720364558600.Spec : Prop :=
  ∀ n, P11195860720364558600.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P18353081229891646454

`1+∑[lcm(n!, dr(n))]*(n+1)`
-/

namespace A370369.P18353081229891646454
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lcm (Nat.factorial n) (SequenceMachineLib.digitalRoot (n : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1)

end

end A370369.P18353081229891646454

namespace A370369

/-- `1+∑[lcm(n!, dr(n))]*(n+1)` -/
def P18353081229891646454.Spec : Prop :=
  ∀ n, (P18353081229891646454.a n : ℤ) = A370369 (n + 1)

end A370369

/-! ## A370369.P2827873847814227520

`∑{#}[n, (1+n)*(n-#)!]-n`
-/

namespace A370369.P2827873847814227520
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ k ∈ Finset.range (f1 n + 1), (1 + n) * Nat.factorial ((n : ℤ) - (k : ℤ)).toNat : ℕ) : ℤ) - (n : ℤ)

end

end A370369.P2827873847814227520

namespace A370369

/-- `∑{#}[n, (1+n)*(n-#)!]-n` -/
def P2827873847814227520.Spec : Prop :=
  ∀ n, P2827873847814227520.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P2594012087839524442

`(n+1)*xor(-1, ∑[-n!])+1`
-/

namespace A370369.P2594012087839524442
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(Nat.factorial n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * Int.xor (-1) (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A370369.P2594012087839524442

namespace A370369

/-- `(n+1)*xor(-1, ∑[-n!])+1` -/
def P2594012087839524442.Spec : Prop :=
  ∀ n, P2594012087839524442.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P14960835428204696599

`(n+1)*∑[n*a(n-1)]-n` with `a(0)=1`
-/

namespace A370369.P14960835428204696599
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  n * f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (((n + 1) * (∑ j ∈ Finset.range (n + 1), f1 j) : ℕ) : ℤ) - (n : ℤ)

end

end A370369.P14960835428204696599

namespace A370369

/-- `(n+1)*∑[n*a(n-1)]-n` -/
def P14960835428204696599.Spec : Prop :=
  ∀ n, P14960835428204696599.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P15753977711243537337

`∑[-∏[n-C(2, n+2)]]*(n+1)-n`
-/

namespace A370369.P15753977711243537337
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (Nat.choose 2 (n + 2) : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∏ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f1 j) * (n + 1 : ℤ) - (n : ℤ)

end

end A370369.P15753977711243537337

namespace A370369

/-- `∑[-∏[n-C(2, n+2)]]*(n+1)-n` -/
def P15753977711243537337.Spec : Prop :=
  ∀ n, P15753977711243537337.a n = A370369 (n + 1)

end A370369

/-! ## A370369.P5264721998880623928

`A288780(n+1)+1`
-/

namespace A370369.P5264721998880623928
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288780 (n + 1) + 1

end

end A370369.P5264721998880623928

namespace A370369

/-- `A288780(n+1)+1` -/
def P5264721998880623928.Spec : Prop :=
  ∀ n, P5264721998880623928.a n = A370369 (n + 1)

end A370369

/-!
# A370371: Largest m such that any two consecutive digits of the base-n expansion of m^2 differ by 1 after arranging the digits in decreasing order.

The programs for A370371, there is no canonical definition to state claims against.
-/

/-! ## A370371.P7345965392106868968

`sqrt(A370611(n+2))`
-/

namespace A370371.P7345965392106868968
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A370611 (n + 2) : ℝ)

end

end A370371.P7345965392106868968

/-!
# A370372: Row lengths of A369276.

The programs for A370372, there is no canonical definition to state claims against.
-/

/-! ## A370372.P12339168934469310964

`runs[A369276(n+1)-n]`
-/

namespace A370372.P12339168934469310964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369276 (n + 1) - (n : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f1 j ≠ f1 (j - 1)) n

end

end A370372.P12339168934469310964

/-! ## A370372.P16229343500338881375

`A076050(gcd(A088145(2*(n+1)), A146289(3*n+1)))`
-/

namespace A370372.P16229343500338881375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A076050 (Int.gcd (A088145 (2 * (n + 1))) (A146289 (3 * n + 1)))

end

end A370372.P16229343500338881375

/-! ## A370372.P10118328183985475776

`A391042(gcd(A007947(n+1), A321691(n)))`
-/

namespace A370372.P10118328183985475776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391042 (Int.gcd (A007947 (n + 1)) (A321691 n))

end

end A370372.P10118328183985475776

/-! ## A370372.P12907146863488693782

`A124767(gcd(A324886(n+1), A338322(3*n)))+1`
-/

namespace A370372.P12907146863488693782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124767 (Int.gcd (A324886 (n + 1)) (A338322 (3 * n))) + 1

end

end A370372.P12907146863488693782

/-! ## A370372.P13385981234030939175

`A373260(2*n+5)+A359238(A336168(2*(n+2)))`
-/

namespace A370372.P13385981234030939175
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373260 (2 * n + 5) + A359238 (A336168 (2 * (n + 2))).toNat

end

end A370372.P13385981234030939175

/-!
# A370375: Number of compositions of n where there are A005809(k) sorts of part k.

The programs for A370375, there is no canonical definition to state claims against.
-/

/-! ## A370375.P2163748867423060989

`A362210(n)+A007095(A002605(2*n))`
-/

namespace A370375.P2163748867423060989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362210 n + A007095 (A002605 (2 * n)).toNat

end

end A370375.P2163748867423060989

/-!
# A370376: Number of compositions of n where there are A025174(k) sorts of part k.

The programs for A370376, there is no canonical definition to state claims against.
-/

/-! ## A370376.P5714523108860779574

`A168317(2*n)-A353814(A377595(n))`
-/

namespace A370376.P5714523108860779574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A168317 (2 * n) - A353814 (A377595 n).toNat

end

end A370376.P5714523108860779574

/-!
# A370377: a(n) is the number of symmetrical linear hydrocarbon chains with n C-C bonds.

The programs for A370377, the canonical program `A370377.P4252393598828634084` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370377 has offset 0).

The definition of A370377 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A370377.P4252393598828634084

`ogf((1+3x-x^5)/(1-2x^2-x^4+x^6))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370377

/-- `ogf((1+3x-x^5)/(1-2x^2-x^4+x^6))` -/
def P4252393598828634084.Spec : Prop :=
  ∀ n, P4252393598828634084.a n = A370377 n

theorem P4252393598828634084.correct : P4252393598828634084.Spec := by
  intro n
  simp only [A370377]

end A370377

/-! ## A370377.P18429911286481266220

`2*A306334(n+1)-A006356(n)`
-/

namespace A370377.P18429911286481266220
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A306334 (n + 1) - A006356 n

end

end A370377.P18429911286481266220

namespace A370377

/-- `2*A306334(n+1)-A006356(n)` -/
def P18429911286481266220.Spec : Prop :=
  ∀ n, P18429911286481266220.a n = A370377 n

/-- Found by the tactic `common_recurrence`. -/
theorem P18429911286481266220.correct : P18429911286481266220.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370377, Nat.add_sub_cancel, A370377.P18429911286481266220.a, A370377.P4252393598828634084.a, A006356, A006356.P9763101395776818287.a, A306334, A306334.P10510986783539491031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 3, 0, 0, 0, -1] [1, 0, -2, 0, -1, 0, 1] [1, -2, -1, 1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1, -5, -2, 2, -1, 2, 1, -1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] [1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 2 = m + 7 by omega, show m + 7 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370377

/-! ## A370377.P8832450552471086277

`A038196(n-(-1)^n+2)`
-/

namespace A370377.P8832450552471086277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038196 ((n : ℤ) - (-1) ^ n + 2).toNat

end

end A370377.P8832450552471086277

namespace A370377

/-- `A038196(n-(-1)^n+2)` -/
def P8832450552471086277.Spec : Prop :=
  ∀ n, P8832450552471086277.a n = A370377 n

end A370377

/-! ## A370377.P9569250489122606230

`A187068(A014681(n+2)+4)`
-/

namespace A370377.P9569250489122606230
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187068 (A014681 (n + 2) + 4).toNat

end

end A370377.P9569250489122606230

namespace A370377

/-- `A187068(A014681(n+2)+4)` -/
def P9569250489122606230.Spec : Prop :=
  ∀ n, P9569250489122606230.a n = A370377 n

end A370377

/-! ## A370377.P7381583414601521219

`A187070(A062157(n)+A009005(n+1))`
-/

namespace A370377.P7381583414601521219
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187070 (A062157 n + A009005 (n + 1)).toNat

end

end A370377.P7381583414601521219

namespace A370377

/-- `A187070(A062157(n)+A009005(n+1))` -/
def P7381583414601521219.Spec : Prop :=
  ∀ n, P7381583414601521219.a n = A370377 n

end A370377

/-! ## A370377.P1633126163539905487

`A306334(n+1)+A306334(n+1)-A077998(n+1)`
-/

namespace A370377.P1633126163539905487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306334 (n + 1) + (A306334 (n + 1) - A077998 (n + 1))

end

end A370377.P1633126163539905487

namespace A370377

/-- `A306334(n+1)+A306334(n+1)-A077998(n+1)` -/
def P1633126163539905487.Spec : Prop :=
  ∀ n, P1633126163539905487.a n = A370377 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1633126163539905487.correct : P1633126163539905487.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370377, Nat.add_sub_cancel, A370377.P1633126163539905487.a, A370377.P4252393598828634084.a, A077998, A077998.P10353918802167166776.a, A306334, A306334.P10510986783539491031.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 3, 0, 0, 0, -1] [1, 0, -2, 0, -1, 0, 1] [1, -2, -1, 1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega, show m + 10 - 1 = m + 9 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 10) [1, -1] [1, -2, -1, 1] [1, 0, -2, 0, -1, 0, 1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 10 - 1 = m + 9 by omega, show m + 10 - 2 = m + 8 by omega, show m + 10 - 3 = m + 7 by omega, show m + 10 - 4 = m + 6 by omega, show m + 10 - 5 = m + 5 by omega, show m + 10 - 6 = m + 4 by omega, show m + 10 - 7 = m + 3 by omega, show m + 10 - 8 = m + 2 by omega, show m + 10 - 9 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1, -5, -2, 2, -1, 2, 1, -1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] [1] [1, -2, -3, 5, 1, 0, 2, -3, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370377

/-!
# A370381: Array read by downward antidiagonals: A(n,k) = Sum_{j=0..k+1} binomial(k+2, j+1)*A(n-1,j) with A(0,k) = 1, n >= 0, k >= 0.

The programs for A370381, there is no canonical definition to state claims against.
-/

/-! ## A370381.P11171728696441913785

`or(A113647(n), A377784(A113647(n)))`
-/

namespace A370381.P11171728696441913785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A113647 n) (A377784 (A113647 n).toNat)

end

end A370381.P11171728696441913785

/-! ## A370381.P13173373291196630489

`A135317(row(A002808(n+1))!^col(n))`
-/

namespace A370381.P13173373291196630489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135317 (Nat.factorial (SequenceMachineLib.triRow (A002808 (n + 1)).toNat) ^ SequenceMachineLib.triCol n)

end

end A370381.P13173373291196630489

/-! ## A370381.P5947411159578219402

`or(A059268(n), A130048(A090642(n)))`
-/

namespace A370381.P5947411159578219402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A059268 n) (A130048 (A090642 n).toNat)

end

end A370381.P5947411159578219402

/-! ## A370381.P6617141813808693970

`or(A113647(n), A322338(A006888(n)))`
-/

namespace A370381.P6617141813808693970
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A113647 n) (A322338 (A006888 n).toNat)

end

end A370381.P6617141813808693970

/-! ## A370381.P6341672865390265293

`or(A113340(n), A383014(A071949(n)))`
-/

namespace A370381.P6341672865390265293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A113340 n) (A383014 (A071949 n).toNat)

end

end A370381.P6341672865390265293

/-!
# A370383: Number of permutations of [n] having no substring [k,k+1,k+2,k+3,k+4].

The programs for A370383, there is no canonical definition to state claims against.
-/

/-! ## A370383.P3919987397132647813

`A073288(A073288(n!))`
-/

namespace A370383.P3919987397132647813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073288 (A073288 (Nat.factorial n)).toNat

end

end A370383.P3919987397132647813

/-! ## A370383.P167601571722792426

`A000142(n)-A025428(A088506(n))`
-/

namespace A370383.P167601571722792426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A025428 (A088506 n).toNat

end

end A370383.P167601571722792426

/-! ## A370383.P8765161452203900696

`A000142(n)-A144625(A053505(n))`
-/

namespace A370383.P8765161452203900696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000142 n - A144625 (A053505 n).toNat

end

end A370383.P8765161452203900696

/-! ## A370383.P6940468054562910976

`A177533(n)-A086016(A177520(n))`
-/

namespace A370383.P6940468054562910976
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A177533 n - A086016 (A177520 n).toNat

end

end A370383.P6940468054562910976

/-!
# A370384: Number of permutations of [n] having no substring [k,k+1,k+2,k+3,k+4,k+5].

The programs for A370384, there is no canonical definition to state claims against.
-/

/-! ## A370384.P10568250587145942501

`A230231(n)-A048735(A006248(n+1))`
-/

namespace A370384.P10568250587145942501
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230231 n - A048735 (A006248 (n + 1)).toNat

end

end A370384.P10568250587145942501

/-! ## A370384.P16940677261613974756

`A306209(A051936(n+10)-1)-A000196(A205578(n+3))`
-/

namespace A370384.P16940677261613974756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306209 (A051936 (n + 10) - 1).toNat - A000196 (A205578 (n + 3)).toNat

end

end A370384.P16940677261613974756

/-! ## A370384.P18070700917237268785

`A306209(A034856(n+9)-8)-A000196(A205578(n+3))`
-/

namespace A370384.P18070700917237268785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306209 (A034856 (n + 9) - 8).toNat - A000196 (A205578 (n + 3)).toNat

end

end A370384.P18070700917237268785

/-! ## A370384.P1954407456238278859

`A306209(A000217(n+9)-9)-A000196(A205578(n+3))`
-/

namespace A370384.P1954407456238278859
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306209 (A000217 (n + 9) - 9).toNat - A000196 (A205578 (n + 3)).toNat

end

end A370384.P1954407456238278859

/-! ## A370384.P9072504882012486820

`A306209(2*n+A056119(n)+28)-A000196(A205578(n+3))`
-/

namespace A370384.P9072504882012486820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A306209 ((2 * n : ℤ) + (A056119 n + 28)).toNat - A000196 (A205578 (n + 3)).toNat

end

end A370384.P9072504882012486820

/-!
# A370386: Irregular triangle read by rows. An infinite rooted tree having root node 1 in row n = 0. Nodes in row n each have n + 1 children with values m + k, where m is the value of the parent node and k takes the values of all nodes from the root to the parent including the parent itself.

The programs for A370386, there is no canonical definition to state claims against.
-/

/-! ## A370386.P9299848245293243910

`A064064(lt[A000041(n), A249707(n+1)])`
-/

namespace A370386.P9299848245293243910
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000041 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249707 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064064 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A370386.P9299848245293243910

/-!
# A370390: Number of permutations of [n] whose longest block is of length 2. A block of a permutation is a maximal sequence of consecutive integers which appear in consecutive positions.

The programs for A370390, there is no canonical definition to state claims against.
-/

/-! ## A370390.P6845494993793889843

`A184182(∑[char[1]+n]+1)`
-/

namespace A370390.P6845494993793889843
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = n then 1 else 0) + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184182 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A370390.P6845494993793889843

/-! ## A370390.P3773270638435892204

`A184182(∑[A000007(n)+n]+1)-A000007(n)`
-/

namespace A370390.P3773270638435892204
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184182 (∑ j ∈ Finset.range (n + 1), f1 j + 1).toNat - A000007 n

end

end A370390.P3773270638435892204

/-! ## A370390.P3675817130995376694

`A002266(n)+A002266(A112836(n))`
-/

namespace A370390.P3675817130995376694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 n + A002266 (A112836 n).toNat

end

end A370390.P3675817130995376694

/-!
# A370391: Expansion of (1 - 2*x)/(1 - 9*x + 28*x^2 - 35*x^3 + 15*x^4 - x^5).

The programs for A370391, the canonical program `A370391.P4891300136031773264` is in `Seq.B000.C050`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370391 has offset 0).

The definition of A370391 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-2x)/(1-9x+28x^2-35x^3+15x^4-x^5))` (program `A370391.P4891300136031773264`, by `A370391.P4891300136031773264.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A370391.P4891300136031773264

`ogf((1-2x)/(1-9x+28x^2-35x^3+15x^4-x^5))`

The canonical program, it is in `Seq.B000.C050`.
-/

namespace A370391

/-- `ogf((1-2x)/(1-9x+28x^2-35x^3+15x^4-x^5))` -/
def P4891300136031773264.Spec : Prop :=
  ∀ n, P4891300136031773264.a n = A370391 n

theorem P4891300136031773264.correct : P4891300136031773264.Spec := by
  intro n
  simp only [A370391]

end A370391

/-! ## A370391.P11059753993777246019

`9*a(n-1)-28*a(n-2)+35*a(n-3)-15*a(n-4)+a(n-5)` with `a(0)=1, a(1)=7, a(2)=35, a(3)=154, a(4)=636`
-/

namespace A370391.P11059753993777246019
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 7, 35, 154, 636] fun n a =>
  9 * a (n - 1) - 28 * a (n - 2) + 35 * a (n - 3) - 15 * a (n - 4) + a (n - 5)

end

end A370391.P11059753993777246019

namespace A370391

/-- `9*a(n-1)-28*a(n-2)+35*a(n-3)-15*a(n-4)+a(n-5)` -/
def P11059753993777246019.Spec : Prop :=
  ∀ n, P11059753993777246019.a n = A370391 n

/-- Found by the tactic `generating_function`. -/
theorem P11059753993777246019.correct : P11059753993777246019.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370391, Nat.add_sub_cancel, A370391.P11059753993777246019.a, A370391.P4891300136031773264.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A370391

/-! ## A370391.P9343264298420193310

`A231185(2*n+3)`
-/

namespace A370391.P9343264298420193310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231185 (2 * n + 3)

end

end A370391.P9343264298420193310

namespace A370391

/-- `A231185(2*n+3)` -/
def P9343264298420193310.Spec : Prop :=
  ∀ n, P9343264298420193310.a n = A370391 n

end A370391

/-! ## A370391.P18010809241100768064

`record[A231185(record[A006369(n)])]`
-/

namespace A370391.P18010809241100768064
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006369 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A231185 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A370391.P18010809241100768064

namespace A370391

/-- `record[A231185(record[A006369(n)])]` -/
def P18010809241100768064.Spec : Prop :=
  ∀ n, P18010809241100768064.a n = A370391 n

end A370391

/-! ## A370391.P5343320082028616733

`A221863(n+1)-A224422(n+1)`
-/

namespace A370391.P5343320082028616733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221863 (n + 1) - A224422 (n + 1)

end

end A370391.P5343320082028616733

namespace A370391

/-- `A221863(n+1)-A224422(n+1)` -/
def P5343320082028616733.Spec : Prop :=
  ∀ n, P5343320082028616733.a n = A370391 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5343320082028616733.correct : P5343320082028616733.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370391, Nat.add_sub_cancel, A370391.P5343320082028616733.a, A370391.P4891300136031773264.a, A221863, A221863.P5729343731604708728.a, A224422, A224422.P8756552002184330950.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -4, 3] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -3, 1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370391

/-! ## A370391.P5961897305644166580

`2*A370568(n)-A122588(n+1)`
-/

namespace A370391.P5961897305644166580
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A370568 n - A122588 (n + 1)

end

end A370391.P5961897305644166580

namespace A370391

/-- `2*A370568(n)-A122588(n+1)` -/
def P5961897305644166580.Spec : Prop :=
  ∀ n, P5961897305644166580.a n = A370391 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5961897305644166580.correct : P5961897305644166580.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370391, Nat.add_sub_cancel, A370391.P5961897305644166580.a, A370391.P4891300136031773264.a, A122588, A122588.P14343425271427761441.a, A370568, A370568.P11598623186300641225.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370391

/-! ## A370391.P1124048434328307611

`A221863(n+1)-(A370051(n+1)+A221863(n))`
-/

namespace A370391.P1124048434328307611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A221863 (n + 1) - (A370051 (n + 1) + A221863 n)

end

end A370391.P1124048434328307611

namespace A370391

/-- `A221863(n+1)-(A370051(n+1)+A221863(n))` -/
def P1124048434328307611.Spec : Prop :=
  ∀ n, P1124048434328307611.a n = A370391 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1124048434328307611.correct : P1124048434328307611.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A370391, Nat.add_sub_cancel, A370391.P1124048434328307611.a, A370391.P4891300136031773264.a, A221863, A221863.P5729343731604708728.a, A370051, A370051.P8165503736466036002.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -2] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -5, 6, -1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -3, 1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -3, 1] [1, -9, 28, -35, 15, -1] [1] [1, -9, 28, -35, 15, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A370391

/-!
# A370392: Number of permutations of [n] whose longest block is of length 3. A block of a permutation is a maximal sequence of consecutive integers which appear in consecutive positions.

The programs for A370392, there is no canonical definition to state claims against.
-/

/-! ## A370392.P16837152604249870913

`A132647(n)-A002628(n)`
-/

namespace A370392.P16837152604249870913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132647 n - A002628 n

end

end A370392.P16837152604249870913

/-! ## A370392.P11560566327779284951

`A184182(∑[C(n, A026007(n))+n]+1)`
-/

namespace A370392.P11560566327779284951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose n (A026007 n).toNat + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184182 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A370392.P11560566327779284951

/-! ## A370392.P557150446583713030

`A132647(n)-A047921(A016028(n+1)-1)`
-/

namespace A370392.P557150446583713030
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132647 n - A047921 (A016028 (n + 1) - 1).toNat

end

end A370392.P557150446583713030

/-! ## A370392.P10999354846829812227

`A132647(n)-A047921(A000124(n)-A004275(n))`
-/

namespace A370392.P10999354846829812227
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132647 n - A047921 (A000124 n - A004275 n).toNat

end

end A370392.P10999354846829812227

/-!
# A370395: Numbers k that are neither squarefree nor prime powers sandwiched between twin primes.

The programs for A370395, the canonical program `A370395.P4184803640140549501` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A370395 has offset 1).

The definition of A370395 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A370395.P4184803640140549501

`A061368(2+n)+1`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A370395

/-- `A061368(2+n)+1` -/
def P4184803640140549501.Spec : Prop :=
  ∀ n, P4184803640140549501.a n = A370395 (n + 1)

theorem P4184803640140549501.correct : P4184803640140549501.Spec := by
  intro n
  simp only [A370395, Nat.add_sub_cancel]

end A370395

/-! ## A370395.P15646278479458720725

`A008864(A378620(2+n))`
-/

namespace A370395.P15646278479458720725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (A378620 (2 + n)).toNat

end

end A370395.P15646278479458720725

namespace A370395

/-- `A008864(A378620(2+n))` -/
def P15646278479458720725.Spec : Prop :=
  ∀ n, P15646278479458720725.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P16851316822264347987

`A054265(A378620(n+2))`
-/

namespace A370395.P16851316822264347987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054265 (A378620 (n + 2)).toNat

end

end A370395.P16851316822264347987

namespace A370395

/-- `A054265(A378620(n+2))` -/
def P16851316822264347987.Spec : Prop :=
  ∀ n, P16851316822264347987.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P17720612557091188202

`A006093(A378620(n+2)+1)`
-/

namespace A370395.P17720612557091188202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (A378620 (n + 2) + 1).toNat

end

end A370395.P17720612557091188202

namespace A370395

/-- `A006093(A378620(n+2)+1)` -/
def P17720612557091188202.Spec : Prop :=
  ∀ n, P17720612557091188202.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P6230566953719100733

`∩[A135731(n+1), A145199(n+1)]`
-/

namespace A370395.P6230566953719100733
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135731 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145199 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370395.P6230566953719100733

namespace A370395

/-- `∩[A135731(n+1), A145199(n+1)]` -/
def P6230566953719100733.Spec : Prop :=
  ∀ n, (P6230566953719100733.a n : ℤ) = A370395 (n + 1)

end A370395

/-! ## A370395.P8802800790574211616

`A000203(A061368(n+2))`
-/

namespace A370395.P8802800790574211616
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A061368 (n + 2)).toNat

end

end A370395.P8802800790574211616

namespace A370395

/-- `A000203(A061368(n+2))` -/
def P8802800790574211616.Spec : Prop :=
  ∀ n, P8802800790574211616.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P14662765990621625208

`filter[A014574(n+1), A355447(#)]`
-/

namespace A370395.P14662765990621625208
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A370395.P14662765990621625208

namespace A370395

/-- `filter[A014574(n+1), A355447(#)]` -/
def P14662765990621625208.Spec : Prop :=
  ∀ n, P14662765990621625208.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P3410100555557643444

`filter[A167706(n+1), A355447(#)]`
-/

namespace A370395.P3410100555557643444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A370395.P3410100555557643444

namespace A370395

/-- `filter[A167706(n+1), A355447(#)]` -/
def P3410100555557643444.Spec : Prop :=
  ∀ n, P3410100555557643444.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P3382388247987656860

`filter[A362296(n+2), A355447(#)]`
-/

namespace A370395.P3382388247987656860
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362296 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A370395.P3382388247987656860

namespace A370395

/-- `filter[A362296(n+2), A355447(#)]` -/
def P3382388247987656860.Spec : Prop :=
  ∀ n, P3382388247987656860.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P7613203578988923859

`filter[A163656(2*(n+1)), A355447(#)]`
-/

namespace A370395.P7613203578988923859
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163656 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A370395.P7613203578988923859

namespace A370395

/-- `filter[A163656(2*(n+1)), A355447(#)]` -/
def P7613203578988923859.Spec : Prop :=
  ∀ n, P7613203578988923859.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P9812930375830450975

`filter[A174219(n+1), A355447(#)]`
-/

namespace A370395.P9812930375830450975
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174219 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A370395.P9812930375830450975

namespace A370395

/-- `filter[A174219(n+1), A355447(#)]` -/
def P9812930375830450975.Spec : Prop :=
  ∀ n, P9812930375830450975.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P6591993913805594137

`filter[A129297(n+2), A355447(#)]`
-/

namespace A370395.P6591993913805594137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129297 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A355447 (f1 j).toNat = 1) n)

end

end A370395.P6591993913805594137

namespace A370395

/-- `filter[A129297(n+2), A355447(#)]` -/
def P6591993913805594137.Spec : Prop :=
  ∀ n, P6591993913805594137.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P13273646538311418106

`filter[A014574(n+1), A340673(#)]`
-/

namespace A370395.P13273646538311418106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A340673 (f1 j).toNat = 1) n)

end

end A370395.P13273646538311418106

namespace A370395

/-- `filter[A014574(n+1), A340673(#)]` -/
def P13273646538311418106.Spec : Prop :=
  ∀ n, P13273646538311418106.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P10378565785948848485

`filter[A014574(n+2), A087049(#)]`
-/

namespace A370395.P10378565785948848485
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A370395.P10378565785948848485

namespace A370395

/-- `filter[A014574(n+2), A087049(#)]` -/
def P10378565785948848485.Spec : Prop :=
  ∀ n, P10378565785948848485.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P9139773264362939736

`filter[A014574(n+2), A105234(#)]`
-/

namespace A370395.P9139773264362939736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105234 (f1 j).toNat = 1) n)

end

end A370395.P9139773264362939736

namespace A370395

/-- `filter[A014574(n+2), A105234(#)]` -/
def P9139773264362939736.Spec : Prop :=
  ∀ n, P9139773264362939736.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P4122549082395781657

`filter[A014574(n+2), A401791(#)]`
-/

namespace A370395.P4122549082395781657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A401791 (f1 j).toNat = 1) n)

end

end A370395.P4122549082395781657

namespace A370395

/-- `filter[A014574(n+2), A401791(#)]` -/
def P4122549082395781657.Spec : Prop :=
  ∀ n, P4122549082395781657.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P11145533198442242263

`filter[A167706(n+3), A087049(#)]`
-/

namespace A370395.P11145533198442242263
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167706 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A370395.P11145533198442242263

namespace A370395

/-- `filter[A167706(n+3), A087049(#)]` -/
def P11145533198442242263.Spec : Prop :=
  ∀ n, P11145533198442242263.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P3252165002989994762

`filter[A163656(2*(n+1)), A087049(#)]`
-/

namespace A370395.P3252165002989994762
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163656 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A087049 (f1 j).toNat = 1) n)

end

end A370395.P3252165002989994762

namespace A370395

/-- `filter[A163656(2*(n+1)), A087049(#)]` -/
def P3252165002989994762.Spec : Prop :=
  ∀ n, P3252165002989994762.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P15138814578840591284

`filter[A163656(2*(n+1)), A105234(#)]`
-/

namespace A370395.P15138814578840591284
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163656 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105234 (f1 j).toNat = 1) n)

end

end A370395.P15138814578840591284

namespace A370395

/-- `filter[A163656(2*(n+1)), A105234(#)]` -/
def P15138814578840591284.Spec : Prop :=
  ∀ n, P15138814578840591284.a n = A370395 (n + 1)

end A370395

/-! ## A370395.P2880588750334081245

`∩[A014574(n+1), A087245(n+1)]`
-/

namespace A370395.P2880588750334081245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014574 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087245 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A370395.P2880588750334081245

namespace A370395

/-- `∩[A014574(n+1), A087245(n+1)]` -/
def P2880588750334081245.Spec : Prop :=
  ∀ n, (P2880588750334081245.a n : ℤ) = A370395 (n + 1)

end A370395

/-!
# A370396: Number of nonnegative integer matrices with sum of entries equal to 2*n or 2*n+1, no zero rows or columns, which are symmetric about both diagonals.

The programs for A370396, there is no canonical definition to state claims against.
-/

/-! ## A370396.P6007156739713632858

`A087834((n+2)^(n+1))`
-/

namespace A370396.P6007156739713632858
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087834 ((n + 2) ^ (n + 1))

end

end A370396.P6007156739713632858

/-!
# A370397: a(n) = floor(g(n + 1/4)), where g(x) is the function defined for all real numbers except the negative integers by the recurrence formula g(x+1) = g(x)*(x+1), with g(x) = 1 for 0 <= x < 1.

The programs for A370397, there is no canonical definition to state claims against.
-/

/-! ## A370397.P13758716140970662484

`floor(4*∏[(1/2)²+n])`
-/

namespace A370397.P13758716140970662484
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((1 : ℚ) / 2) ^ 2 + (n : ℚ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊4 * (∏ j ∈ Finset.range (n + 1), f1 j)⌋

end

end A370397.P13758716140970662484

/-! ## A370397.P7978000587476046711

`A247910(n!)`
-/

namespace A370397.P7978000587476046711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (Nat.factorial n)

end

end A370397.P7978000587476046711

/-!
# A370398: Triangle read by rows: T(n,k) is the numerator of the probability of winning a 1-player game M(n,k) as defined below while playing optimally.

The programs for A370398, there is no canonical definition to state claims against.
-/

/-! ## A370398.P17941083094526179703

`A319627(2*(n+2))%A350768(A107717(n))`
-/

namespace A370398.P17941083094526179703
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A319627 (2 * (n + 2))) (A350768 (A107717 n).toNat)

end

end A370398.P17941083094526179703

/-! ## A370398.P13996147962087519197

`A003309(A280000(n+4))%A123490(n)`
-/

namespace A370398.P13996147962087519197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A003309 (A280000 (n + 4)).toNat) (A123490 n)

end

end A370398.P13996147962087519197

/-! ## A370398.P11820049610632675913

`A080335(A078012(2*(n+2)))%A093561(n)`
-/

namespace A370398.P11820049610632675913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A080335 (A078012 (2 * (n + 2))).toNat) (A093561 n)

end

end A370398.P11820049610632675913

