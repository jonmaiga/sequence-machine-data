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
import Seq.B000.C017
import Seq.B000.C018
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
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C048
import Seq.B000.C050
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
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A291700: Number of ways of writing n as a sum of n nonnegative cubes.

The programs for A291700, there is no canonical definition to state claims against.
-/

/-! ## A291700.P5788902402737370726

`A290054(∑[4*n])`
-/

namespace A291700.P5788902402737370726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290054 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291700.P5788902402737370726

/-! ## A291700.P7956684890747872006

`A017077(C(n, 8))`
-/

namespace A291700.P7956684890747872006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017077 (Nat.choose n 8)

end

end A291700.P7956684890747872006

/-! ## A291700.P9367281018602614324

`sqrt(A017078(C(n, 8)))`
-/

namespace A291700.P9367281018602614324
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A017078 (Nat.choose n 8) : ℝ)

end

end A291700.P9367281018602614324

/-! ## A291700.P5550318626728583192

`A017113(C(n, 8))-3`
-/

namespace A291700.P5550318626728583192
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017113 (Nat.choose n 8) - 3

end

end A291700.P5550318626728583192

/-!
# A291701: Square array A(n,k), n>=0, k>=0, read by antidiagonals, where column k is the expansion of k-th power of continued fraction 1 - x/(1 - x^2/(1 - x^3/(1 - x^4/(1 - x^5/(1 - ...))))).

The programs for A291701, there is no canonical definition to state claims against.
-/

/-! ## A291701.P13364151635045277759

`A286352(n)-A125005(A326323(n))`
-/

namespace A291701.P13364151635045277759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286352 n - A125005 (A326323 n).toNat

end

end A291701.P13364151635045277759

/-! ## A291701.P3688897351795756044

`A286352(A089311(A094544(n))+n)`
-/

namespace A291701.P3688897351795756044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286352 (A089311 (A094544 n).toNat + (n : ℤ)).toNat

end

end A291701.P3688897351795756044

/-! ## A291701.P17686070065093944696

`A286352(n)-A089311(A094544(n))`
-/

namespace A291701.P17686070065093944696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286352 n - A089311 (A094544 n).toNat

end

end A291701.P17686070065093944696

/-!
# A291703: Number of connected dominating sets in the complete tripartite graph K_{n,n,n}.

The programs for A291703, the canonical program `A291703.P4043166109593787238` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291703 has offset 1).

The definition of A291703 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291703.P4043166109593787238

`ogf((7-23x+78x^2-48x^3)/(1-11x+26x^2-16x^3))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291703

/-- `ogf((7-23x+78x^2-48x^3)/(1-11x+26x^2-16x^3))` -/
def P4043166109593787238.Spec : Prop :=
  ∀ n, P4043166109593787238.a n = A291703 (n + 1)

theorem P4043166109593787238.correct : P4043166109593787238.Spec := by
  intro n
  simp only [A291703, Nat.add_sub_cancel]

end A291703

/-! ## A291703.P10698987530802811860

`A291537(n+1)-3%(n+3)`
-/

namespace A291703.P10698987530802811860
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291537 (n + 1) - ((3 % (n + 3) : ℕ) : ℤ)

end

end A291703.P10698987530802811860

namespace A291703

/-- `A291537(n+1)-3%(n+3)` -/
def P10698987530802811860.Spec : Prop :=
  ∀ n, P10698987530802811860.a n = A291703 (n + 1)

end A291703

/-! ## A291703.P6005652907121646023

`A291537(n+1)-A002262(A167614(n+1))`
-/

namespace A291703.P6005652907121646023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291537 (n + 1) - A002262 (A167614 (n + 1)).toNat

end

end A291703.P6005652907121646023

namespace A291703

/-- `A291537(n+1)-A002262(A167614(n+1))` -/
def P6005652907121646023.Spec : Prop :=
  ∀ n, P6005652907121646023.a n = A291703 (n + 1)

end A291703

/-! ## A291703.P17490541784166398240

`A023503(p?[5-A000120(n)])+2*A020537(n)`
-/

namespace A291703.P17490541784166398240
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 - A000120 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023503 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)).toNat + 2 * A020537 n

end

end A291703.P17490541784166398240

namespace A291703

/-- `A023503(p?[5-A000120(n)])+2*A020537(n)` -/
def P17490541784166398240.Spec : Prop :=
  ∀ n, P17490541784166398240.a n = A291703 (n + 1)

end A291703

/-! ## A291703.P1411116637664858176

`A033428(n+1)+A291537(n+1)-A290325(n+1)`
-/

namespace A291703.P1411116637664858176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033428 (n + 1) + (A291537 (n + 1) - A290325 (n + 1))

end

end A291703.P1411116637664858176

namespace A291703

/-- `A033428(n+1)+A291537(n+1)-A290325(n+1)` -/
def P1411116637664858176.Spec : Prop :=
  ∀ n, P1411116637664858176.a n = A291703 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1411116637664858176.correct : P1411116637664858176.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291703] [A291703.P1411116637664858176.a, A291703.P4043166109593787238.a] [A033428, A033428.P10473664201403486648.a, A290325, A290325.P10345901416278462345.a, A291537, A291537.P14366127907905057936.a]

end A291703

/-! ## A291703.P5061799993381006172

`A291537(n+1)+A347536(n+2)-A290325(n+2)`
-/

namespace A291703.P5061799993381006172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291537 (n + 1) + (A347536 (n + 2) - A290325 (n + 2))

end

end A291703.P5061799993381006172

namespace A291703

/-- `A291537(n+1)+A347536(n+2)-A290325(n+2)` -/
def P5061799993381006172.Spec : Prop :=
  ∀ n, P5061799993381006172.a n = A291703 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5061799993381006172.correct : P5061799993381006172.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291703, Nat.add_sub_cancel, A291703.P5061799993381006172.a, A291703.P4043166109593787238.a, A290325, A290325.P10345901416278462345.a, A291537, A291537.P14366127907905057936.a, A347536, A347536.P14515302599324115495.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [7, -23, 78, -48] [1, -11, 26, -16] [1, -3, 3, -1] [1, -14, 62, -128, 137, -74, 16] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 7 - 1 = m + 6 by omega, show m + 6 < m + 7 by omega, show m + 7 - 2 = m + 5 by omega, show m + 5 < m + 7 by omega, show m + 7 - 3 = m + 4 by omega, show m + 4 < m + 7 by omega, show m + 8 - 1 = m + 7 by omega, show m + 7 < m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show m + 6 < m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show m + 5 < m + 8 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291703

/-!
# A291706: Number of connected dominating sets in the n-ladder graph.

The programs for A291706, the canonical program `A291706.P4093605294459976754` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291706 has offset 1).

The definition of A291706 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291706.P13812118066084592158

`ogf((3+3x+3x^2-x^3)/(1-2x-x^2))`
-/

namespace A291706.P13812118066084592158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 3, 3, -1] [1, -2, -1] n

end

end A291706.P13812118066084592158

namespace A291706

/-- `ogf((3+3x+3x^2-x^3)/(1-2x-x^2))` -/
def P13812118066084592158.Spec : Prop :=
  ∀ n, P13812118066084592158.a n = A291706 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P13812118066084592158.correct : P13812118066084592158.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291706, Nat.add_sub_cancel, A291706.P13812118066084592158.a, A291706.P4093605294459976754.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291706

/-! ## A291706.P4093605294459976754

`2*a(n-1)+a(n-2)` with `a(0)=3, a(1)=9, a(2)=24, a(3)=56`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291706

/-- `2*a(n-1)+a(n-2)` -/
def P4093605294459976754.Spec : Prop :=
  ∀ n, (P4093605294459976754.a n : ℤ) = A291706 (n + 1)

theorem P4093605294459976754.correct : P4093605294459976754.Spec := by
  intro n
  simp only [A291706, Nat.add_sub_cancel]

end A291706

/-! ## A291706.P9626170775295616590

`A001333(n)*A329513(2*n+1)`
-/

namespace A291706.P9626170775295616590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001333 n * A329513 (2 * n + 1)

end

end A291706.P9626170775295616590

namespace A291706

/-- `A001333(n)*A329513(2*n+1)` -/
def P9626170775295616590.Spec : Prop :=
  ∀ n, P9626170775295616590.a n = A291706 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9626170775295616590.correct : P9626170775295616590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291706] [A291706.P9626170775295616590.a, A291706.P4093605294459976754.a] [A001333, A001333.P7655660048620087713.a, A329513, A329513.P15536757398260850019.a]

end A291706

/-! ## A291706.P2655396037662703751

`Δ[A000129(n)]*A329513(2*n+1)`
-/

namespace A291706.P2655396037662703751
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000129 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A329513 (2 * n + 1)

end

end A291706.P2655396037662703751

namespace A291706

/-- `Δ[A000129(n)]*A329513(2*n+1)` -/
def P2655396037662703751.Spec : Prop :=
  ∀ n, P2655396037662703751.a n = A291706 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2655396037662703751.correct : P2655396037662703751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291706] [A291706.P2655396037662703751.f1, A291706.P2655396037662703751.a, A291706.P4093605294459976754.a] [A000129, A000129.P3563729298025900801.a, A329513, A329513.P15536757398260850019.a]

end A291706

/-! ## A291706.P11759864503876923154

`lcm(A001333(n), A329513(A010061(n+1)))`
-/

namespace A291706.P11759864503876923154
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001333 n) (A329513 (A010061 (n + 1)).toNat)

end

end A291706.P11759864503876923154

namespace A291706

/-- `lcm(A001333(n), A329513(A010061(n+1)))` -/
def P11759864503876923154.Spec : Prop :=
  ∀ n, (P11759864503876923154.a n : ℤ) = A291706 (n + 1)

end A291706

/-! ## A291706.P6098281262697927924

`A097564(A016777(n))*A329513(2*n+1)`
-/

namespace A291706.P6098281262697927924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097564 (A016777 n).toNat * A329513 (2 * n + 1)

end

end A291706.P6098281262697927924

namespace A291706

/-- `A097564(A016777(n))*A329513(2*n+1)` -/
def P6098281262697927924.Spec : Prop :=
  ∀ n, P6098281262697927924.a n = A291706 (n + 1)

end A291706

/-! ## A291706.P12731158211729995718

`lcm(A001333(n), A329513((n+1)²))`
-/

namespace A291706.P12731158211729995718
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001333 n) (A329513 ((n + 1) ^ 2))

end

end A291706.P12731158211729995718

namespace A291706

/-- `lcm(A001333(n), A329513((n+1)²))` -/
def P12731158211729995718.Spec : Prop :=
  ∀ n, (P12731158211729995718.a n : ℤ) = A291706 (n + 1)

end A291706

/-!
# A291708: Number of partitions of n into two prime parts or two nonprime parts.

The programs for A291708, the canonical program `A291708.P680071887614674239` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291708 has offset 1).

The definition of A291708 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A062602, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A291708.P680071887614674239

`floor((n+1)/2)-A062602(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A291708

/-- `floor((n+1)/2)-A062602(n+1)` -/
def P680071887614674239.Spec : Prop :=
  ∀ n, P680071887614674239.a n = A291708 (n + 1)

theorem P680071887614674239.correct : P680071887614674239.Spec := by
  intro n
  simp only [A291708, Nat.add_sub_cancel]

end A291708

/-! ## A291708.P2258903702376835534

`ceil(n/2-A062602(n+1))`
-/

namespace A291708.P2258903702376835534
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(n : ℚ) / 2 - (A062602 (n + 1) : ℚ)⌉

end

end A291708.P2258903702376835534

namespace A291708

/-- `ceil(n/2-A062602(n+1))` -/
def P2258903702376835534.Spec : Prop :=
  ∀ n, P2258903702376835534.a n = A291708 (n + 1)

end A291708

/-! ## A291708.P5371437299909070424

`A061358(n+1)+A062610(n+1)`
-/

namespace A291708.P5371437299909070424
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061358 (n + 1) + A062610 (n + 1)

end

end A291708.P5371437299909070424

namespace A291708

/-- `A061358(n+1)+A062610(n+1)` -/
def P5371437299909070424.Spec : Prop :=
  ∀ n, P5371437299909070424.a n = A291708 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P5371437299909070424.correct : P5371437299909070424.Spec := by
  intro n
  simp only [A291708, Nat.add_sub_cancel, A291708.P5371437299909070424.a, A291708.P680071887614674239.a, A061358, A061358.P17459104721166670744.f1, A061358.P17459104721166670744.a, A062602, A062602.P15976741372333884415.a, A062610, A062610.P4050296161301265459.f1, A062610.P4050296161301265459.a, A005171, A005171.P15860856746370777121.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a, A295629, A295629.P18345784372025408051.a, A004526, A004526.P10084182425416171735.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A291708

/-! ## A291708.P10013350360568032965

`n-(A062602(n+1)+A004526(n))`
-/

namespace A291708.P10013350360568032965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - (A062602 (n + 1) + A004526 n)

end

end A291708.P10013350360568032965

namespace A291708

/-- `n-(A062602(n+1)+A004526(n))` -/
def P10013350360568032965.Spec : Prop :=
  ∀ n, P10013350360568032965.a n = A291708 (n + 1)

end A291708

/-! ## A291708.P5791155937256500602

`abs(A062602(n+1)-abs(A001057(n)))`
-/

namespace A291708.P5791155937256500602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(A062602 (n + 1) - |A001057 n|)|

end

end A291708.P5791155937256500602

namespace A291708

/-- `abs(A062602(n+1)-abs(A001057(n)))` -/
def P5791155937256500602.Spec : Prop :=
  ∀ n, P5791155937256500602.a n = A291708 (n + 1)

end A291708

/-! ## A291708.P2550597703868891718

`(A156859(n)-A062602(n+1))%(n+1)`
-/

namespace A291708.P2550597703868891718
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A156859 n - A062602 (n + 1)) (n + 1 : ℤ)

end

end A291708.P2550597703868891718

namespace A291708

/-- `(A156859(n)-A062602(n+1))%(n+1)` -/
def P2550597703868891718.Spec : Prop :=
  ∀ n, P2550597703868891718.a n = A291708 (n + 1)

end A291708

/-!
# A291709: Square array A(n,k), n >= 0, k >= 0, read by antidiagonals, where column k is the expansion of e.g.f.: exp(Sum_{j>=1} (-1)^(j-1)*binomial(-k,j-1)*x^j/j).

The programs for A291709, there is no canonical definition to state claims against.
-/

/-! ## A291709.P18403024264637750828

`A326323(n)-A025469(A086350(2*(n+1)))`
-/

namespace A291709.P18403024264637750828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326323 n - A025469 (A086350 (2 * (n + 1))).toNat

end

end A291709.P18403024264637750828

/-! ## A291709.P2617240961467328303

`A326323(n)-A027870(A305567(3*n+2))`
-/

namespace A291709.P2617240961467328303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326323 n - A027870 (A305567 (3 * n + 2)).toNat

end

end A291709.P2617240961467328303

/-!
# A291711: The minimum number of coins needed to pay for n units in the currency system of values 1, 3, 8, 21, 55, 144, ..., Fibonacci(2k), ...

The programs for A291711, the canonical program `A291711.P15975325620196948492` is in `Seq.B006.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291711 has offset 1).

The definition of A291711 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A381579, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A291711.P15975325620196948492

`A007953(A381579(n+1))`

The canonical program, it is in `Seq.B006.C001`.
-/

namespace A291711

/-- `A007953(A381579(n+1))` -/
def P15975325620196948492.Spec : Prop :=
  ∀ n, P15975325620196948492.a n = A291711 (n + 1)

theorem P15975325620196948492.correct : P15975325620196948492.Spec := by
  intro n
  simp only [A291711, Nat.add_sub_cancel]

end A291711

/-! ## A291711.P4452844091996582830

`∑{digits}[A381579(1+n), #]`
-/

namespace A291711.P4452844091996582830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381579 (1 + n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f1 n).natAbs).map fun (x : ℕ) => x).sum

end

end A291711.P4452844091996582830

namespace A291711

/-- `∑{digits}[A381579(1+n), #]` -/
def P4452844091996582830.Spec : Prop :=
  ∀ n, (P4452844091996582830.a n : ℤ) = A291711 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4452844091996582830.correct : P4452844091996582830.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291711] [A291711.P4452844091996582830.f1, A291711.P4452844091996582830.a, A291711.P15975325620196948492.a] [A007953, A007953.P17470406891730602483.f1, A007953.P17470406891730602483.a, A381579, A381579.P9755719263119690810.a, A007089, A007089.P15426934171605968316.a, A381608, A381608.P6073522075897922791.f1, A381608.P6073522075897922791.f2, A381608.P6073522075897922791.a, A005812, A005812.P15868546208220252248.a, A053735, A053735.P3640341592284089632.a, A054861, A054861.P6137810495506521191.a, A081134, A081134.P5939115943637325282.a]

end A291711

/-! ## A291711.P9284269620312153165

`A005812(A381608(n+1))`
-/

namespace A291711.P9284269620312153165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005812 (A381608 (n + 1)).toNat

end

end A291711.P9284269620312153165

namespace A291711

/-- `A005812(A381608(n+1))` -/
def P9284269620312153165.Spec : Prop :=
  ∀ n, P9284269620312153165.a n = A291711 (n + 1)

end A291711

/-! ## A291711.P6066707334793520454

`A245588(ceil(ϕ*n)+1)`
-/

namespace A291711.P6066707334793520454
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245588 (⌈Real.goldenRatio * (n : ℝ)⌉ + 1).toNat

end

end A291711.P6066707334793520454

namespace A291711

/-- `A245588(ceil(ϕ*n)+1)` -/
def P6066707334793520454.Spec : Prop :=
  ∀ n, P6066707334793520454.a n = A291711 (n + 1)

end A291711

/-! ## A291711.P17272924040505371924

`A245588(A101868(n+1)+1)-1`
-/

namespace A291711.P17272924040505371924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245588 (A101868 (n + 1) + 1).toNat - 1

end

end A291711.P17272924040505371924

namespace A291711

/-- `A245588(A101868(n+1)+1)-1` -/
def P17272924040505371924.Spec : Prop :=
  ∀ n, P17272924040505371924.a n = A291711 (n + 1)

end A291711

/-! ## A291711.P1857239857120877987

`A139351(A003754(n+1))+1`
-/

namespace A291711.P1857239857120877987
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A003754 (n + 1)).toNat + 1

end

end A291711.P1857239857120877987

namespace A291711

/-- `A139351(A003754(n+1))+1` -/
def P1857239857120877987.Spec : Prop :=
  ∀ n, P1857239857120877987.a n = A291711 (n + 1)

end A291711

/-! ## A291711.P16364271473018239990

`A139352(A247648(n+1))+1`
-/

namespace A291711.P16364271473018239990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139352 (A247648 (n + 1)).toNat + 1

end

end A291711.P16364271473018239990

namespace A291711

/-- `A139352(A247648(n+1))+1` -/
def P16364271473018239990.Spec : Prop :=
  ∀ n, P16364271473018239990.a n = A291711 (n + 1)

end A291711

/-! ## A291711.P5681344720474571323

`A139351(A380358(n+1))`
-/

namespace A291711.P5681344720474571323
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139351 (A380358 (n + 1)).toNat

end

end A291711.P5681344720474571323

namespace A291711

/-- `A139351(A380358(n+1))` -/
def P5681344720474571323.Spec : Prop :=
  ∀ n, P5681344720474571323.a n = A291711 (n + 1)

end A291711

/-!
# A291712: Lexicographically earliest sequence of positive terms such that, for any m and n > 0, if m < n then a(m) != a(n) or a(m+1) != a(n+1), and if n = least k > m such that a(k) = a(m) then m and n have a different parity.

The programs for A291712, there is no canonical definition to state claims against.
-/

/-! ## A291712.P17860473035651748705

`A124748(A357187(n+2)+A108950(n+1))`
-/

namespace A291712.P17860473035651748705
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A124748 (A357187 (n + 2) + A108950 (n + 1)).toNat

end

end A291712.P17860473035651748705

/-! ## A291712.P14882770581024368787

`A377168(A329703(n))`
-/

namespace A291712.P14882770581024368787
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377168 (A329703 n).toNat

end

end A291712.P14882770581024368787

/-! ## A291712.P12189037213203474759

`A175665(A156789(n))`
-/

namespace A291712.P12189037213203474759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175665 (A156789 n).toNat

end

end A291712.P12189037213203474759

/-! ## A291712.P12482729347491324868

`A379672(A134620(n+1))`
-/

namespace A291712.P12482729347491324868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A379672 (A134620 (n + 1)).toNat

end

end A291712.P12482729347491324868

/-! ## A291712.P13038188128465109574

`A333381(A300415(n)+1)`
-/

namespace A291712.P13038188128465109574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A333381 (A300415 n + 1).toNat

end

end A291712.P13038188128465109574

/-!
# A291713: 144 * preferred ratios of room width / length in Alberti's Ten Books on Architecture.

The programs for A291713, there is no canonical definition to state claims against.
-/

/-! ## A291713.P8273919731720258547

`A114334(n+14)`
-/

namespace A291713.P8273919731720258547
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A114334 (n + 14)

end

end A291713.P8273919731720258547

/-! ## A291713.P4471863473054855730

`record[gcd(n, A003586(5*n+14))]`
-/

namespace A291713.P4471863473054855730
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A003586 (5 * n + 14))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291713.P4471863473054855730

/-! ## A291713.P2336268491443884181

`A144566(A111222(n+1))`
-/

namespace A291713.P2336268491443884181
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144566 (A111222 (n + 1)).toNat

end

end A291713.P2336268491443884181

/-! ## A291713.P8997334078148076213

`A179276(A060769(n+2))`
-/

namespace A291713.P8997334078148076213
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179276 (A060769 (n + 2)).toNat

end

end A291713.P8997334078148076213

/-! ## A291713.P15249373636871573668

`A350604(A217400(n+2))`
-/

namespace A291713.P15249373636871573668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350604 (A217400 (n + 2)).toNat

end

end A291713.P15249373636871573668

/-!
# A291715: a(n) = 420*(preferred ratios of room width / height in Alberti's Ten Books on Architecture).

The programs for A291715, there is no canonical definition to state claims against.
-/

/-! ## A291715.P12178713907385169414

`A062857(A062886(n)+27)`
-/

namespace A291715.P12178713907385169414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062857 (A062886 n + 27).toNat

end

end A291715.P12178713907385169414

/-!
# A291717: Triangle T(m,k) read by rows, where T(m,k) is the number of ways in which 1 <= k <= m positions can be picked in an m X m square grid such that the picked positions have a central symmetry.

The programs for A291717, there is no canonical definition to state claims against.
-/

/-! ## A291717.P14591424633118756731

`A292154(n+1)+A292155(n+1)`
-/

namespace A291717.P14591424633118756731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292154 (n + 1) + A292155 (n + 1)

end

end A291717.P14591424633118756731

/-! ## A291717.P518024214090308159

`A292153(n+1)-A292156(n+1)`
-/

namespace A291717.P518024214090308159
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292153 (n + 1) - A292156 (n + 1)

end

end A291717.P518024214090308159

/-! ## A291717.P17063368925890518650

`A292155(n+1)+A292154(A077168(n))`
-/

namespace A291717.P17063368925890518650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292155 (n + 1) + A292154 (A077168 n).toNat

end

end A291717.P17063368925890518650

/-! ## A291717.P8676069482580026031

`A292154(n+1)+A072068(A072063(n+3)*A072103(n+1))`
-/

namespace A291717.P8676069482580026031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292154 (n + 1) + A072068 (A072063 (n + 3) * A072103 (n + 1)).toNat

end

end A291717.P8676069482580026031

/-! ## A291717.P7434069927436348656

`lcm(A292154(n+1), A353516(A077969(n+1)))`
-/

namespace A291717.P7434069927436348656
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A292154 (n + 1)) (A353516 (A077969 (n + 1)).toNat)

end

end A291717.P7434069927436348656

/-!
# A291718: Triangle T(m,k) read by rows, where T(m,k) is the number of ways in which 1 <= k <= m positions can be picked in an m X m square grid such that the picked positions have a line symmetry.

The programs for A291718, there is no canonical definition to state claims against.
-/

/-! ## A291718.P17463522350427464277

`A292153(n+1)-A010051(A002709(n))`
-/

namespace A291718.P17463522350427464277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292153 (n + 1) - A010051 (A002709 n).toNat

end

end A291718.P17463522350427464277

/-! ## A291718.P12969346960277969835

`A292153(n+1)-A010051(A003266(n))`
-/

namespace A291718.P12969346960277969835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292153 (n + 1) - A010051 (A003266 n).toNat

end

end A291718.P12969346960277969835

/-! ## A291718.P4754467083386143073

`A292153(n+1)-A014083(A001848(n))`
-/

namespace A291718.P4754467083386143073
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292153 (n + 1) - A014083 (A001848 n).toNat

end

end A291718.P4754467083386143073

/-! ## A291718.P12683632868175655825

`A292153(n+1)-A010054(A084507(n))`
-/

namespace A291718.P12683632868175655825
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292153 (n + 1) - A010054 (A084507 n).toNat

end

end A291718.P12683632868175655825

/-! ## A291718.P16002079479291427469

`A292153(n+1)-A191322(A181061(n))`
-/

namespace A291718.P16002079479291427469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292153 (n + 1) - A191322 (A181061 n).toNat

end

end A291718.P16002079479291427469

/-!
# A291719: Numbers occurring in Ezra Ehrenkrantz's "Modular Coordination System".

The programs for A291719, there is no canonical definition to state claims against.
-/

/-! ## A291719.P6311001629228099944

`∩[A200001(n+1), A356939(n+1)]`
-/

namespace A291719.P6311001629228099944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A200001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A356939 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291719.P6311001629228099944

/-! ## A291719.P14640271518507632513

`eq[2, A141256(A326302(n))]`
-/

namespace A291719.P14640271518507632513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141256 (A326302 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A291719.P14640271518507632513

/-! ## A291719.P5769346920349018388

`lt[A002034(A366905(n+1)²), 13]+1`
-/

namespace A291719.P5769346920349018388
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002034 (A366905 (n + 1) ^ 2).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  13

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A291719.P5769346920349018388

/-! ## A291719.P11578215291530486958

`eq[0, A001335(A126760(n))]`
-/

namespace A291719.P11578215291530486958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001335 (A126760 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A291719.P11578215291530486958

/-! ## A291719.P9581319465096510543

`eq[1, A195875(A007737(n+1))]+1`
-/

namespace A291719.P9581319465096510543
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A195875 (A007737 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291719.P9581319465096510543

/-!
# A291720: Expansion of Product_{k>=1} 1/(1 - x^(k^3))^(k^3).

The programs for A291720, there is no canonical definition to state claims against.
-/

/-! ## A291720.P2934894026996092321

`A151970(6^A132292(n+1))`
-/

namespace A291720.P2934894026996092321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A151970 (SequenceMachineLib.roundAway ((6 : ℚ) ^ (A132292 (n + 1) : ℤ))).toNat

end

end A291720.P2934894026996092321

/-! ## A291720.P6700276894620665400

`A238690(A110656(n+1)^8)`
-/

namespace A291720.P6700276894620665400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238690 (A110656 (n + 1) ^ 8).toNat

end

end A291720.P6700276894620665400

/-! ## A291720.P13153020556036873138

`A035936(A034386(A303168(n))²)`
-/

namespace A291720.P13153020556036873138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035936 (A034386 (A303168 n).toNat ^ 2).toNat

end

end A291720.P13153020556036873138

/-! ## A291720.P3212353981358571313

`A316108(A070939(n)%A128158(n+5))`
-/

namespace A291720.P3212353981358571313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316108 (Int.tmod (A070939 n) (A128158 (n + 5))).toNat

end

end A291720.P3212353981358571313

/-! ## A291720.P14251126012999025126

`A161332(A290850(n))`
-/

namespace A291720.P14251126012999025126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161332 (A290850 n).toNat

end

end A291720.P14251126012999025126

/-!
# A291721: Expansion of Product_{k>=1} ((1 + x^(k^3))/(1 - x^(k^3)))^(k^3).

The programs for A291721, there is no canonical definition to state claims against.
-/

/-! ## A291721.P3637481223479353793

`∑[A028601(A139714(n))²]`
-/

namespace A291721.P3637481223479353793
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028601 (A139714 n).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291721.P3637481223479353793

/-! ## A291721.P8167761015911136639

`∑[A136664(A056219(or(1, n)))]`
-/

namespace A291721.P8167761015911136639
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136664 (A056219 (Nat.lor 1 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291721.P8167761015911136639

/-! ## A291721.P10719071793260377756

`∑[A062756(A071542(n)!)²]`
-/

namespace A291721.P10719071793260377756
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062756 (Nat.factorial (A071542 n).toNat) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291721.P10719071793260377756

/-! ## A291721.P840237731005611658

`∑[A035327(A052955(A008642(n)))]`
-/

namespace A291721.P840237731005611658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 (A052955 (A008642 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291721.P840237731005611658

/-! ## A291721.P4863485749591497473

`A072793(∑[A000045(A291692(n))])`
-/

namespace A291721.P4863485749591497473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A291692 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072793 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A291721.P4863485749591497473

/-!
# A291723: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - S^3.

The programs for A291723, the canonical program `A291723.P13868917721459428928` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291723 has offset 0).

The definition of A291723 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291723.P13868917721459428928

`a(n-3)+3*a(n-5)+3*a(n-7)+a(n-9)` with `a(0)=0, a(1)=0, a(2)=1, a(3)=0, a(4)=3, a(5)=1, a(6)=3, a(7)=6, a(8)=2`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291723

/-- `a(n-3)+3*a(n-5)+3*a(n-7)+a(n-9)` -/
def P13868917721459428928.Spec : Prop :=
  ∀ n, (P13868917721459428928.a n : ℤ) = A291723 n

theorem P13868917721459428928.correct : P13868917721459428928.Spec := by
  intro n
  simp only [A291723]

end A291723

/-! ## A291723.P13969437637274626283

`ogf((x^2+3x^4+3x^6+x^8)/(1-x^3-3x^5-3x^7-x^9))`
-/

namespace A291723.P13969437637274626283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 1, 0, 3, 0, 3, 0, 1] [1, 0, 0, -1, 0, -3, 0, -3, 0, -1] n

end

end A291723.P13969437637274626283

namespace A291723

/-- `ogf((x^2+3x^4+3x^6+x^8)/(1-x^3-3x^5-3x^7-x^9))` -/
def P13969437637274626283.Spec : Prop :=
  ∀ n, P13969437637274626283.a n = A291723 n

/-- Found by the tactic `generating_function`. -/
theorem P13969437637274626283.correct : P13969437637274626283.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291723, Nat.add_sub_cancel, A291723.P13969437637274626283.a, A291723.P13868917721459428928.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291723

/-!
# A291725: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - S)^2.

The programs for A291725, the canonical program `A291725.P12612644847781527468` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291725 has offset 0).

The definition of A291725 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291725.P5119091530543083174

`ogf((2-x+2x^2-2x^3-x^5)/(1-2x+x^2-2x^3+2x^4+x^6))`
-/

namespace A291725.P5119091530543083174
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -1, 2, -2, 0, -1] [1, -2, 1, -2, 2, 0, 1] n

end

end A291725.P5119091530543083174

namespace A291725

/-- `ogf((2-x+2x^2-2x^3-x^5)/(1-2x+x^2-2x^3+2x^4+x^6))` -/
def P5119091530543083174.Spec : Prop :=
  ∀ n, P5119091530543083174.a n = A291725 n

/-- Found by the tactic `generating_function`. -/
theorem P5119091530543083174.correct : P5119091530543083174.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291725, Nat.add_sub_cancel, A291725.P5119091530543083174.a, A291725.P12612644847781527468.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291725

/-! ## A291725.P12612644847781527468

`2*a(n-1)-a(n-2)+2*a(n-3)-2*a(n-4)-a(n-6)` with `a(0)=2, a(1)=3, a(2)=6, a(3)=11, a(4)=18, a(5)=30`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291725

/-- `2*a(n-1)-a(n-2)+2*a(n-3)-2*a(n-4)-a(n-6)` -/
def P12612644847781527468.Spec : Prop :=
  ∀ n, P12612644847781527468.a n = A291725 n

theorem P12612644847781527468.correct : P12612644847781527468.Spec := by
  intro n
  simp only [A291725]

end A291725

/-! ## A291725.P17138981138360678172

`A164406(n)+A068921(n)`
-/

namespace A291725.P17138981138360678172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164406 n + A068921 n

end

end A291725.P17138981138360678172

namespace A291725

/-- `A164406(n)+A068921(n)` -/
def P17138981138360678172.Spec : Prop :=
  ∀ n, P17138981138360678172.a n = A291725 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17138981138360678172.correct : P17138981138360678172.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291725] [A291725.P17138981138360678172.a, A291725.P12612644847781527468.a] [A068921, A068921.P14390823611597591154.a, A164406, A164406.P9724344063056008445.a]

end A291725

/-! ## A291725.P8730229182581689750

`∑{#}[n+1, A000930(#)*A000930(n-#+1)]`
-/

namespace A291725.P8730229182581689750
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A000930 k * A000930 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A291725.P8730229182581689750

namespace A291725

/-- `∑{#}[n+1, A000930(#)*A000930(n-#+1)]` -/
def P8730229182581689750.Spec : Prop :=
  ∀ n, P8730229182581689750.a n = A291725 n

end A291725

/-! ## A291725.P1631812672007777227

`A143361(∑[n+2]+3)`
-/

namespace A291725.P1631812672007777227
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143361 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A291725.P1631812672007777227

namespace A291725

/-- `A143361(∑[n+2]+3)` -/
def P1631812672007777227.Spec : Prop :=
  ∀ n, P1631812672007777227.a n = A291725 n

end A291725

/-! ## A291725.P2733549901216009179

`record[A143361(A133263(n))]`
-/

namespace A291725.P2733549901216009179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143361 (A133263 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291725.P2733549901216009179

namespace A291725

/-- `record[A143361(A133263(n))]` -/
def P2733549901216009179.Spec : Prop :=
  ∀ n, P2733549901216009179.a n = A291725 n

end A291725

/-! ## A291725.P10908675644630317624

`record[A143361(A238531(n))]`
-/

namespace A291725.P10908675644630317624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143361 (A238531 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291725.P10908675644630317624

namespace A291725

/-- `record[A143361(A238531(n))]` -/
def P10908675644630317624.Spec : Prop :=
  ∀ n, P10908675644630317624.a n = A291725 n

end A291725

/-! ## A291725.P6708153992069336742

`record[A143361(A089071(n+1))]`
-/

namespace A291725.P6708153992069336742
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143361 (A089071 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291725.P6708153992069336742

namespace A291725

/-- `record[A143361(A089071(n+1))]` -/
def P6708153992069336742.Spec : Prop :=
  ∀ n, P6708153992069336742.a n = A291725 n

end A291725

/-! ## A291725.P16775644656411025886

`A202191(eq[2, A002262(n)])`
-/

namespace A291725.P16775644656411025886
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202191 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A291725.P16775644656411025886

namespace A291725

/-- `A202191(eq[2, A002262(n)])` -/
def P16775644656411025886.Spec : Prop :=
  ∀ n, P16775644656411025886.a n = A291725 n

end A291725

/-! ## A291725.P5388789914428110566

`A144401(A000096(n+2))`
-/

namespace A291725.P5388789914428110566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144401 (A000096 (n + 2)).toNat

end

end A291725.P5388789914428110566

namespace A291725

/-- `A144401(A000096(n+2))` -/
def P5388789914428110566.Spec : Prop :=
  ∀ n, P5388789914428110566.a n = A291725 n

end A291725

/-!
# A291726: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - S)^3.

The programs for A291726, the canonical program `A291726.P13371972315946375938` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291726 has offset 0).

The definition of A291726 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291726.P13371972315946375938

`ogf((3-3x+4x^2-6x^3+3x^4-3x^5+3x^6+x^8)/(1-3x+3x^2-4x^3+6x^4-3x^5+3x^6-3x^7-x^9))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291726

/-- `ogf((3-3x+4x^2-6x^3+3x^4-3x^5+3x^6+x^8)/(1-3x+3x^2-4x^3+6x^4-3x^5+3x^6-3x^7-x^9))` -/
def P13371972315946375938.Spec : Prop :=
  ∀ n, P13371972315946375938.a n = A291726 n

theorem P13371972315946375938.correct : P13371972315946375938.Spec := by
  intro n
  simp only [A291726]

end A291726

/-! ## A291726.P12578370710758357917

`((n+3)*a(n-1)+(n+7)*a(n-3))/(n+1)` with `a(0)=3, a(1)=6, a(2)=13`
-/

namespace A291726.P12578370710758357917
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [3, 6, 13] fun n a =>
  ((n + 3 : ℚ) * a (n - 1) + (n + 7 : ℚ) * a (n - 3)) / (n + 1 : ℚ)

end

end A291726.P12578370710758357917

namespace A291726

/-- `((n+3)*a(n-1)+(n+7)*a(n-3))/(n+1)` -/
def P12578370710758357917.Spec : Prop :=
  ∀ n, P12578370710758357917.a n = (A291726 n : ℚ)

end A291726

/-! ## A291726.P17127615051588691213

`∑[A143361(A167614(n+2))]+1`
-/

namespace A291726.P17127615051588691213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A143361 (A167614 (n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A291726.P17127615051588691213

namespace A291726

/-- `∑[A143361(A167614(n+2))]+1` -/
def P17127615051588691213.Spec : Prop :=
  ∀ n, P17127615051588691213.a n = A291726 n

end A291726

/-! ## A291726.P7796502528661922573

`A202191(A167614(n+2))`
-/

namespace A291726.P7796502528661922573
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202191 (A167614 (n + 2)).toNat

end

end A291726.P7796502528661922573

namespace A291726

/-- `A202191(A167614(n+2))` -/
def P7796502528661922573.Spec : Prop :=
  ∀ n, P7796502528661922573.a n = A291726 n

end A291726

/-! ## A291726.P15820800741125067565

`A144401((n+3)²-∑[n+1])`
-/

namespace A291726.P15820800741125067565
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144401 ((n + 3) ^ 2 - ∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291726.P15820800741125067565

namespace A291726

/-- `A144401((n+3)²-∑[n+1])` -/
def P15820800741125067565.Spec : Prop :=
  ∀ n, P15820800741125067565.a n = A291726 n

end A291726

/-!
# A291727: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - S)^4.

The programs for A291727, the canonical program `A291727.P4158819893177555473` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291727 has offset 0).

The definition of A291727 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291727.P4158819893177555473

`ogf((4-6x+8x^2-13x^3+12x^4-10x^5+12x^6-6x^7+4x^8-4x^9-x^11)/(1-4x+6x^2-8x^3+13x^4-12x^5+10x^6-12x^7+6x^8-4x^9+4x^10+x^12))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291727

/-- `ogf((4-6x+8x^2-13x^3+12x^4-10x^5+12x^6-6x^7+4x^8-4x^9-x^11)/(1-4x+6x^2-8x^3+13x^4-12x^5+10x^6-12x^7+6x^8-4x^9+4x^10+x^12))` -/
def P4158819893177555473.Spec : Prop :=
  ∀ n, P4158819893177555473.a n = A291727 n

theorem P4158819893177555473.correct : P4158819893177555473.Spec := by
  intro n
  simp only [A291727]

end A291727

/-! ## A291727.P10066272617305368019

`A202191(∑[n+4]+10)`
-/

namespace A291727.P10066272617305368019
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A202191 (∑ j ∈ Finset.range (n + 1), f1 j + 10)

end

end A291727.P10066272617305368019

namespace A291727

/-- `A202191(∑[n+4]+10)` -/
def P10066272617305368019.Spec : Prop :=
  ∀ n, P10066272617305368019.a n = A291727 n

end A291727

/-! ## A291727.P4073778465074325129

`A144401(Δ[A111396(n)])`
-/

namespace A291727.P4073778465074325129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111396 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144401 (f1 (n + 1) - f1 n).toNat

end

end A291727.P4073778465074325129

namespace A291727

/-- `A144401(Δ[A111396(n)])` -/
def P4073778465074325129.Spec : Prop :=
  ∀ n, P4073778465074325129.a n = A291727 n

end A291727

/-!
# A291728: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - S - S^2.

The programs for A291728, the canonical program `A291728.P16994734202063689907` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291728 has offset 0).

The definition of A291728 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291728.P11490974805021936754

`ogf((1+x+x^2+2x^3+x^5)/(1-x-x^2-x^3-2x^4-x^6))`
-/

namespace A291728.P11490974805021936754
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 1, 2, 0, 1] [1, -1, -1, -1, -2, 0, -1] n

end

end A291728.P11490974805021936754

namespace A291728

/-- `ogf((1+x+x^2+2x^3+x^5)/(1-x-x^2-x^3-2x^4-x^6))` -/
def P11490974805021936754.Spec : Prop :=
  ∀ n, P11490974805021936754.a n = A291728 n

/-- Found by the tactic `generating_function`. -/
theorem P11490974805021936754.correct : P11490974805021936754.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291728, Nat.add_sub_cancel, A291728.P11490974805021936754.a, A291728.P16994734202063689907.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291728

/-! ## A291728.P16994734202063689907

`a(n-1)+a(n-2)+a(n-3)+2*a(n-4)+a(n-6)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9, a(4)=17, a(5)=35`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291728

/-- `a(n-1)+a(n-2)+a(n-3)+2*a(n-4)+a(n-6)` -/
def P16994734202063689907.Spec : Prop :=
  ∀ n, (P16994734202063689907.a n : ℤ) = A291728 n

theorem P16994734202063689907.correct : P16994734202063689907.Spec := by
  intro n
  simp only [A291728]

end A291728

/-! ## A291728.P5718863351757498355

`A165190(A211476(n+2))`
-/

namespace A291728.P5718863351757498355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165190 (A211476 (n + 2)).toNat

end

end A291728.P5718863351757498355

namespace A291728

/-- `A165190(A211476(n+2))` -/
def P5718863351757498355.Spec : Prop :=
  ∀ n, P5718863351757498355.a n = A291728 n

end A291728

/-! ## A291728.P4546563025526813598

`A372888(n)+A000005(A001862(n))`
-/

namespace A291728.P4546563025526813598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372888 n + A000005 (A001862 n).toNat

end

end A291728.P4546563025526813598

namespace A291728

/-- `A372888(n)+A000005(A001862(n))` -/
def P4546563025526813598.Spec : Prop :=
  ∀ n, P4546563025526813598.a n = A291728 n

end A291728

/-! ## A291728.P6026159135668115516

`A320847(A355190(n))+A000079(n)`
-/

namespace A291728.P6026159135668115516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320847 (A355190 n).toNat + A000079 n

end

end A291728.P6026159135668115516

namespace A291728

/-- `A320847(A355190(n))+A000079(n)` -/
def P6026159135668115516.Spec : Prop :=
  ∀ n, P6026159135668115516.a n = A291728 n

end A291728

/-!
# A291729: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - 2 S - S^2.

The programs for A291729, the canonical program `A291729.P7257159050829882454` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291729 has offset 0).

The definition of A291729 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291729.P2943156195315926089

`ogf((2+x+2x^2+2x^3+x^5)/(1-2x-x^2-2x^3-2x^4-x^6))`
-/

namespace A291729.P2943156195315926089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, 1, 2, 2, 0, 1] [1, -2, -1, -2, -2, 0, -1] n

end

end A291729.P2943156195315926089

namespace A291729

/-- `ogf((2+x+2x^2+2x^3+x^5)/(1-2x-x^2-2x^3-2x^4-x^6))` -/
def P2943156195315926089.Spec : Prop :=
  ∀ n, P2943156195315926089.a n = A291729 n

/-- Found by the tactic `generating_function`. -/
theorem P2943156195315926089.correct : P2943156195315926089.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291729, Nat.add_sub_cancel, A291729.P2943156195315926089.a, A291729.P7257159050829882454.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291729

/-! ## A291729.P7257159050829882454

`2*a(n-1)+a(n-2)+2*a(n-3)+2*a(n-4)+a(n-6)` with `a(0)=2, a(1)=5, a(2)=14, a(3)=39, a(4)=106, a(5)=290`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291729

/-- `2*a(n-1)+a(n-2)+2*a(n-3)+2*a(n-4)+a(n-6)` -/
def P7257159050829882454.Spec : Prop :=
  ∀ n, (P7257159050829882454.a n : ℤ) = A291729 n

theorem P7257159050829882454.correct : P7257159050829882454.Spec := by
  intro n
  simp only [A291729]

end A291729

/-!
# A291730: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - 2 S - 2 S^2.

The programs for A291730, the canonical program `A291730.P510105190133008980` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291730 has offset 0).

The definition of A291730 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291730.P510105190133008980

`ogf((2+2x+2x^2+4x^3+2x^5)/(1-2x-2x^2-2x^3-4x^4-2x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291730

/-- `ogf((2+2x+2x^2+4x^3+2x^5)/(1-2x-2x^2-2x^3-4x^4-2x^6))` -/
def P510105190133008980.Spec : Prop :=
  ∀ n, P510105190133008980.a n = A291730 n

theorem P510105190133008980.correct : P510105190133008980.Spec := by
  intro n
  simp only [A291730]

end A291730

/-! ## A291730.P6882613750362891909

`2*A291731(n)`
-/

namespace A291730.P6882613750362891909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A291731 n

end

end A291730.P6882613750362891909

namespace A291730

/-- `2*A291731(n)` -/
def P6882613750362891909.Spec : Prop :=
  ∀ n, P6882613750362891909.a n = A291730 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6882613750362891909.correct : P6882613750362891909.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291730, Nat.add_sub_cancel, A291730.P6882613750362891909.a, A291730.P510105190133008980.a, A291731, A291731.P3683021955564562243.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, 2, 2, 4, 0, 2] [1, -2, -2, -2, -4, 0, -2] [1] [1, -2, -2, -2, -4, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 1, 2, 0, 1] [1, -2, -2, -2, -4, 0, -2] [1] [1, -2, -2, -2, -4, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291730

/-! ## A291730.P10741180532753050531

`A291731(sqrt(A000290(n)))+A291731(n)`
-/

namespace A291730.P10741180532753050531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291731 (SequenceMachineLib.roundAway (Real.sqrt (A000290 n : ℝ))).toNat + A291731 n

end

end A291730.P10741180532753050531

namespace A291730

/-- `A291731(sqrt(A000290(n)))+A291731(n)` -/
def P10741180532753050531.Spec : Prop :=
  ∀ n, P10741180532753050531.a n = A291730 n

end A291730

/-! ## A291730.P1249355040671833849

`A291731(A005843(n)/2)+A291731(n)`
-/

namespace A291730.P1249355040671833849
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291731 (SequenceMachineLib.roundAway ((A005843 n : ℚ) / 2)).toNat + A291731 n

end

end A291730.P1249355040671833849

namespace A291730

/-- `A291731(A005843(n)/2)+A291731(n)` -/
def P1249355040671833849.Spec : Prop :=
  ∀ n, P1249355040671833849.a n = A291730 n

end A291730

/-! ## A291730.P7638861756698426982

`A291731(A005843(n)-n)+A291731(n)`
-/

namespace A291730.P7638861756698426982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291731 (A005843 n - (n : ℤ)).toNat + A291731 n

end

end A291730.P7638861756698426982

namespace A291730

/-- `A291731(A005843(n)-n)+A291731(n)` -/
def P7638861756698426982.Spec : Prop :=
  ∀ n, P7638861756698426982.a n = A291730 n

end A291730

/-! ## A291730.P1689666337635445380

`A291731(n)+A291731(n)%A291382(n)`
-/

namespace A291730.P1689666337635445380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291731 n + Int.tmod (A291731 n) (A291382 n)

end

end A291730.P1689666337635445380

namespace A291730

/-- `A291731(n)+A291731(n)%A291382(n)` -/
def P1689666337635445380.Spec : Prop :=
  ∀ n, P1689666337635445380.a n = A291730 n

end A291730

/-!
# A291731: a(n) = (1/2)*A291730(n).

The programs for A291731, the canonical program `A291731.P3683021955564562243` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291731 has offset 0).

The definition of A291731 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291731.P3683021955564562243

`ogf((1+x+x^2+2x^3+x^5)/(1-2x-2x^2-2x^3-4x^4-2x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291731

/-- `ogf((1+x+x^2+2x^3+x^5)/(1-2x-2x^2-2x^3-4x^4-2x^6))` -/
def P3683021955564562243.Spec : Prop :=
  ∀ n, P3683021955564562243.a n = A291731 n

theorem P3683021955564562243.correct : P3683021955564562243.Spec := by
  intro n
  simp only [A291731]

end A291731

/-! ## A291731.P11715822475457201049

`1/2*A291730(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291731.P11715822475457201049
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (A291730 n : ℚ)

end

end A291731.P11715822475457201049

namespace A291731

/-- `1/2*A291730(n)` -/
def P11715822475457201049.Spec : Prop :=
  ∀ n, P11715822475457201049.a n = (A291731 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P11715822475457201049.correct : P11715822475457201049.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291731, Nat.add_sub_cancel, A291731.P11715822475457201049.a, A291731.P3683021955564562243.a, A291730, A291730.P510105190133008980.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 1, 2, 0, 1] [1, -2, -2, -2, -4, 0, -2] [1] [1, -2, -2, -2, -4, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, 2, 2, 4, 0, 2] [1, -2, -2, -2, -4, 0, -2] [1] [1, -2, -2, -2, -4, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291731

/-! ## A291731.P2386701982196399001

`A291730(n)/2`
-/

namespace A291731.P2386701982196399001
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291730 n : ℚ) / 2

end

end A291731.P2386701982196399001

namespace A291731

/-- `A291730(n)/2` -/
def P2386701982196399001.Spec : Prop :=
  ∀ n, P2386701982196399001.a n = (A291731 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P2386701982196399001.correct : P2386701982196399001.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291731, Nat.add_sub_cancel, A291731.P2386701982196399001.a, A291731.P3683021955564562243.a, A291730, A291730.P510105190133008980.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1, 1, 2, 0, 1] [1, -2, -2, -2, -4, 0, -2] [1] [1, -2, -2, -2, -4, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [2, 2, 2, 4, 0, 2] [1, -2, -2, -2, -4, 0, -2] [1] [1, -2, -2, -2, -4, 0, -2] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291731

/-! ## A291731.P1243551199718126069

`record[ratio[A291730(A142150(n))]]`
-/

namespace A291731.P1243551199718126069
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291730 (A142150 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291731.P1243551199718126069

namespace A291731

/-- `record[ratio[A291730(A142150(n))]]` -/
def P1243551199718126069.Spec : Prop :=
  ∀ n, P1243551199718126069.a n = (A291731 n : ℚ)

end A291731

/-! ## A291731.P16899935817167955074

`A014682(A291730(n))`
-/

namespace A291731.P16899935817167955074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A291730 n).toNat

end

end A291731.P16899935817167955074

namespace A291731

/-- `A014682(A291730(n))` -/
def P16899935817167955074.Spec : Prop :=
  ∀ n, P16899935817167955074.a n = A291731 n

end A291731

/-!
# A291732: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - 2 S)^2.

The programs for A291732, the canonical program `A291732.P1635204442497224730` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291732 has offset 0).

The definition of A291732 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291732.P1635204442497224730

`ogf((4-4x+4x^2-8x^3-4x^5)/(1-4x+4x^2-4x^3+8x^4+4x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291732

/-- `ogf((4-4x+4x^2-8x^3-4x^5)/(1-4x+4x^2-4x^3+8x^4+4x^6))` -/
def P1635204442497224730.Spec : Prop :=
  ∀ n, P1635204442497224730.a n = A291732 n

theorem P1635204442497224730.correct : P1635204442497224730.Spec := by
  intro n
  simp only [A291732]

end A291732

/-! ## A291732.P13261516951979889428

`4*A291733(n)`
-/

namespace A291732.P13261516951979889428
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A291733 n

end

end A291732.P13261516951979889428

namespace A291732

/-- `4*A291733(n)` -/
def P13261516951979889428.Spec : Prop :=
  ∀ n, P13261516951979889428.a n = A291732 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13261516951979889428.correct : P13261516951979889428.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291732, Nat.add_sub_cancel, A291732.P13261516951979889428.a, A291732.P1635204442497224730.a, A291733, A291733.P1494918771360059098.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, -4, 4, -8, 0, -4] [1, -4, 4, -4, 8, 0, 4] [1] [1, -4, 4, -4, 8, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 1, -2, 0, -1] [1, -4, 4, -4, 8, 0, 4] [1] [1, -4, 4, -4, 8, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291732

/-! ## A291732.P10404861469236377789

`∑{#}[n+1, A052912(#)*A052912(n-#+1)]`
-/

namespace A291732.P10404861469236377789
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), A052912 k * A052912 ((n : ℤ) - (k : ℤ) + 1).toNat

end

end A291732.P10404861469236377789

namespace A291732

/-- `∑{#}[n+1, A052912(#)*A052912(n-#+1)]` -/
def P10404861469236377789.Spec : Prop :=
  ∀ n, P10404861469236377789.a n = A291732 n

end A291732

/-! ## A291732.P857897582170128998

`A008574(A291733(n))`
-/

namespace A291732.P857897582170128998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 (A291733 n).toNat

end

end A291732.P857897582170128998

namespace A291732

/-- `A008574(A291733(n))` -/
def P857897582170128998.Spec : Prop :=
  ∀ n, P857897582170128998.a n = A291732 n

end A291732

/-! ## A291732.P7318008587305314150

`A008586(or(C(2, n)%2, A291733(n)))`
-/

namespace A291732.P7318008587305314150
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (Int.lor ((Nat.choose 2 n % 2 : ℕ) : ℤ) (A291733 n)).toNat

end

end A291732.P7318008587305314150

namespace A291732

/-- `A008586(or(C(2, n)%2, A291733(n)))` -/
def P7318008587305314150.Spec : Prop :=
  ∀ n, P7318008587305314150.a n = A291732 n

end A291732

/-!
# A291733: a(n) = (1/4)*A291732(n).

The programs for A291733, the canonical program `A291733.P1494918771360059098` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291733 has offset 0).

The definition of A291733 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291733.P1494918771360059098

`ogf((1-x+x^2-2x^3-x^5)/(1-4x+4x^2-4x^3+8x^4+4x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291733

/-- `ogf((1-x+x^2-2x^3-x^5)/(1-4x+4x^2-4x^3+8x^4+4x^6))` -/
def P1494918771360059098.Spec : Prop :=
  ∀ n, P1494918771360059098.a n = A291733 n

theorem P1494918771360059098.correct : P1494918771360059098.Spec := by
  intro n
  simp only [A291733]

end A291733

/-! ## A291733.P8943639482601632587

`1/4*A291732(n)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A291733.P8943639482601632587
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 4 * (A291732 n : ℚ)

end

end A291733.P8943639482601632587

namespace A291733

/-- `1/4*A291732(n)` -/
def P8943639482601632587.Spec : Prop :=
  ∀ n, P8943639482601632587.a n = (A291733 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P8943639482601632587.correct : P8943639482601632587.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291733, Nat.add_sub_cancel, A291733.P8943639482601632587.a, A291733.P1494918771360059098.a, A291732, A291732.P1635204442497224730.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 1, -2, 0, -1] [1, -4, 4, -4, 8, 0, 4] [1] [1, -4, 4, -4, 8, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, -4, 4, -8, 0, -4] [1, -4, 4, -4, 8, 0, 4] [1] [1, -4, 4, -4, 8, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291733

/-! ## A291733.P14696390937698890705

`A291732(n)/4`
-/

namespace A291733.P14696390937698890705
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A291732 n : ℚ) / 4

end

end A291733.P14696390937698890705

namespace A291733

/-- `A291732(n)/4` -/
def P14696390937698890705.Spec : Prop :=
  ∀ n, P14696390937698890705.a n = (A291733 n : ℚ)

/-- Found by the tactic `common_recurrence`. -/
theorem P14696390937698890705.correct : P14696390937698890705.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291733, Nat.add_sub_cancel, A291733.P14696390937698890705.a, A291733.P1494918771360059098.a, A291732, A291732.P1635204442497224730.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 6 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, -1, 1, -2, 0, -1] [1, -4, 4, -4, 8, 0, 4] [1] [1, -4, 4, -4, 8, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [4, -4, 4, -8, 0, -4] [1, -4, 4, -4, 8, 0, 4] [1] [1, -4, 4, -4, 8, 0, 4] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A291733

/-! ## A291733.P17334366354661632478

`A110962(A291732(n))`
-/

namespace A291733.P17334366354661632478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110962 (A291732 n).toNat

end

end A291733.P17334366354661632478

namespace A291733

/-- `A110962(A291732(n))` -/
def P17334366354661632478.Spec : Prop :=
  ∀ n, P17334366354661632478.a n = A291733 n

end A291733

/-! ## A291733.P6947631377630296866

`A174571(A179051(n)*A291732(n))`
-/

namespace A291733.P6947631377630296866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174571 (A179051 n * A291732 n).toNat

end

end A291733.P6947631377630296866

namespace A291733

/-- `A174571(A179051(n)*A291732(n))` -/
def P6947631377630296866.Spec : Prop :=
  ∀ n, P6947631377630296866.a n = A291733 n

end A291733

/-!
# A291734: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - S)(1 - 2 S).

The programs for A291734, the canonical program `A291734.P12881561330870804752` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291734 has offset 0).

The definition of A291734 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291734.P12881561330870804752

`ogf((3-2x+3x^2-4x^3-2x^5)/(1-3x+2x^2-3x^3+4x^4+2x^6))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291734

/-- `ogf((3-2x+3x^2-4x^3-2x^5)/(1-3x+2x^2-3x^3+4x^4+2x^6))` -/
def P12881561330870804752.Spec : Prop :=
  ∀ n, P12881561330870804752.a n = A291734 n

theorem P12881561330870804752.correct : P12881561330870804752.Spec := by
  intro n
  simp only [A291734]

end A291734

/-! ## A291734.P17297414494026807977

`2*A052912(n+1)-A000930(n+1)`
-/

namespace A291734.P17297414494026807977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A052912 (n + 1) - A000930 (n + 1)

end

end A291734.P17297414494026807977

namespace A291734

/-- `2*A052912(n+1)-A000930(n+1)` -/
def P17297414494026807977.Spec : Prop :=
  ∀ n, P17297414494026807977.a n = A291734 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P17297414494026807977.correct : P17297414494026807977.Spec := by
  sequence_tactic Tactics.window7_closers_references [A291734] [A291734.P17297414494026807977.a, A291734.P12881561330870804752.a] [A000930, A000930.P1809025983395262284.a, A052912, A052912.P3655550449553510719.a]

end A291734

/-!
# A291735: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - S - S^3.

The programs for A291735, the canonical program `A291735.P15331994252251203647` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291735 has offset 0).

The definition of A291735 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291735.P15331994252251203647

`a(n-1)+2*a(n-3)+3*a(n-5)+3*a(n-7)+a(n-9)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=5, a(4)=10, a(5)=19, a(6)=35, a(7)=67, a(8)=124`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291735

/-- `a(n-1)+2*a(n-3)+3*a(n-5)+3*a(n-7)+a(n-9)` -/
def P15331994252251203647.Spec : Prop :=
  ∀ n, (P15331994252251203647.a n : ℤ) = A291735 n

theorem P15331994252251203647.correct : P15331994252251203647.Spec := by
  intro n
  simp only [A291735]

end A291735

/-! ## A291735.P12640563445387650124

`ogf((1+2x^2+3x^4+3x^6+x^8)/(1-x-2x^3-3x^5-3x^7-x^9))`
-/

namespace A291735.P12640563445387650124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, 2, 0, 3, 0, 3, 0, 1] [1, -1, 0, -2, 0, -3, 0, -3, 0, -1] n

end

end A291735.P12640563445387650124

namespace A291735

/-- `ogf((1+2x^2+3x^4+3x^6+x^8)/(1-x-2x^3-3x^5-3x^7-x^9))` -/
def P12640563445387650124.Spec : Prop :=
  ∀ n, P12640563445387650124.a n = A291735 n

/-- Found by the tactic `generating_function`. -/
theorem P12640563445387650124.correct : P12640563445387650124.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291735, Nat.add_sub_cancel, A291735.P12640563445387650124.a, A291735.P15331994252251203647.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 9 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 9) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 9) _ _ (by simp)]
        simp only [show m + 9 - 1 = m + 8 by omega, show m + 8 < m + 9 by omega, show m + 9 - 3 = m + 6 by omega, show m + 6 < m + 9 by omega, show m + 9 - 5 = m + 4 by omega, show m + 4 < m + 9 by omega, show m + 9 - 7 = m + 2 by omega, show m + 2 < m + 9 by omega, show m + 9 - 9 = m by omega, show m < m + 9 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291735

/-! ## A291735.P3725784619271904537

`A330779(A372370(n))`
-/

namespace A291735.P3725784619271904537
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330779 (A372370 n).toNat

end

end A291735.P3725784619271904537

namespace A291735

/-- `A330779(A372370(n))` -/
def P3725784619271904537.Spec : Prop :=
  ∀ n, P3725784619271904537.a n = A291735 n

end A291735

/-! ## A291735.P348268720828988939

`A183423(A186546(n+1))`
-/

namespace A291735.P348268720828988939
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183423 (A186546 (n + 1)).toNat

end

end A291735.P348268720828988939

namespace A291735

/-- `A183423(A186546(n+1))` -/
def P348268720828988939.Spec : Prop :=
  ∀ n, P348268720828988939.a n = A291735 n

end A291735

/-! ## A291735.P14984632751194229806

`A002024(∏{digits}[n, gcd(#, #!²)]*A075202(n+1))`
-/

namespace A291735.P14984632751194229806
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002024 (((((SequenceMachineLib.digits10 (f1 n)).map fun (x : ℕ) => Nat.gcd x (Nat.factorial x ^ 2)).prod : ℕ) : ℤ) * A075202 (n + 1)).toNat

end

end A291735.P14984632751194229806

namespace A291735

/-- `A002024(∏{digits}[n, gcd(#, #!²)]*A075202(n+1))` -/
def P14984632751194229806.Spec : Prop :=
  ∀ n, P14984632751194229806.a n = A291735 n

end A291735

/-!
# A291736: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - S^2 - S^3.

The programs for A291736, the canonical program `A291736.P6873651336557243453` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291736 has offset 0).

The definition of A291736 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291736.P6873651336557243453

`ogf((x+x^2+2x^3+3x^4+x^5+3x^6+x^8)/(1-x^2-x^3-2x^4-3x^5-x^6-3x^7-x^9))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291736

/-- `ogf((x+x^2+2x^3+3x^4+x^5+3x^6+x^8)/(1-x^2-x^3-2x^4-3x^5-x^6-3x^7-x^9))` -/
def P6873651336557243453.Spec : Prop :=
  ∀ n, P6873651336557243453.a n = A291736 n

theorem P6873651336557243453.correct : P6873651336557243453.Spec := by
  intro n
  simp only [A291736]

end A291736

/-! ## A291736.P5158404909872016823

`A057574(n)-A215861(n)`
-/

namespace A291736.P5158404909872016823
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057574 n - A215861 n

end

end A291736.P5158404909872016823

namespace A291736

/-- `A057574(n)-A215861(n)` -/
def P5158404909872016823.Spec : Prop :=
  ∀ n, P5158404909872016823.a n = A291736 n

end A291736

/-! ## A291736.P8863304389650374419

`A328929(A171621(n+2))+A326982(n)`
-/

namespace A291736.P8863304389650374419
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328929 (A171621 (n + 2)).toNat + A326982 n

end

end A291736.P8863304389650374419

namespace A291736

/-- `A328929(A171621(n+2))+A326982(n)` -/
def P8863304389650374419.Spec : Prop :=
  ∀ n, P8863304389650374419.a n = A291736 n

end A291736

/-!
# A291737: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - S - S^2 - S^3.

The programs for A291737, the canonical program `A291737.P5346076891898510641` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291737 has offset 0).

The definition of A291737 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291737.P5346076891898510641

`ogf((1+x+2x^2+2x^3+3x^4+x^5+3x^6+x^8)/(1-x-x^2-2x^3-2x^4-3x^5-x^6-3x^7-x^9))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291737

/-- `ogf((1+x+2x^2+2x^3+3x^4+x^5+3x^6+x^8)/(1-x-x^2-2x^3-2x^4-3x^5-x^6-3x^7-x^9))` -/
def P5346076891898510641.Spec : Prop :=
  ∀ n, P5346076891898510641.a n = A291737 n

theorem P5346076891898510641.correct : P5346076891898510641.Spec := by
  intro n
  simp only [A291737]

end A291737

/-! ## A291737.P12254824512375395948

`A342497(n)+A049610(A032559(n+1))`
-/

namespace A291737.P12254824512375395948
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342497 n + A049610 (A032559 (n + 1)).toNat

end

end A291737.P12254824512375395948

namespace A291737

/-- `A342497(n)+A049610(A032559(n+1))` -/
def P12254824512375395948.Spec : Prop :=
  ∀ n, P12254824512375395948.a n = A291737 n

end A291737

/-! ## A291737.P3645571944942522290

`A245473(A077826(n))`
-/

namespace A291737.P3645571944942522290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245473 (A077826 n).toNat

end

end A291737.P3645571944942522290

namespace A291737

/-- `A245473(A077826(n))` -/
def P3645571944942522290.Spec : Prop :=
  ∀ n, P3645571944942522290.a n = A291737 n

end A291737

/-! ## A291737.P7425989957655620844

`A001462(∑[record[A294105(n)]])`
-/

namespace A291737.P7425989957655620844
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A294105 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001462 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A291737.P7425989957655620844

namespace A291737

/-- `A001462(∑[record[A294105(n)]])` -/
def P7425989957655620844.Spec : Prop :=
  ∀ n, P7425989957655620844.a n = A291737 n

end A291737

/-!
# A291738: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = 1 - S - S^4.

The programs for A291738, the canonical program `A291738.P1899860569015606971` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291738 has offset 0).

The definition of A291738 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291738.P1899860569015606971

`ogf((1+x^2+x^3+4x^5+6x^7+4x^9+x^11)/(1-x-x^3-x^4-4x^6-6x^8-4x^10-x^12))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291738

/-- `ogf((1+x^2+x^3+4x^5+6x^7+4x^9+x^11)/(1-x-x^3-x^4-4x^6-6x^8-4x^10-x^12))` -/
def P1899860569015606971.Spec : Prop :=
  ∀ n, P1899860569015606971.a n = A291738 n

theorem P1899860569015606971.correct : P1899860569015606971.Spec := by
  intro n
  simp only [A291738]

end A291738

/-! ## A291738.P3482122468131458914

`A243283(lcm(A052542(n), A059317(n)))`
-/

namespace A291738.P3482122468131458914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A243283 (Int.lcm (A052542 n) (A059317 n))

end

end A291738.P3482122468131458914

namespace A291738

/-- `A243283(lcm(A052542(n), A059317(n)))` -/
def P3482122468131458914.Spec : Prop :=
  ∀ n, P3482122468131458914.a n = A291738 n

end A291738

/-! ## A291738.P11493834923247892270

`A396877(A307127(n))`
-/

namespace A291738.P11493834923247892270
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A396877 (A307127 n).toNat

end

end A291738.P11493834923247892270

namespace A291738

/-- `A396877(A307127(n))` -/
def P11493834923247892270.Spec : Prop :=
  ∀ n, P11493834923247892270.a n = A291738 n

end A291738

/-! ## A291738.P7077762115607288478

`A105223(A333971(n+3))`
-/

namespace A291738.P7077762115607288478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A105223 (A333971 (n + 3)).toNat

end

end A291738.P7077762115607288478

namespace A291738

/-- `A105223(A333971(n+3))` -/
def P7077762115607288478.Spec : Prop :=
  ∀ n, P7077762115607288478.a n = A291738 n

end A291738

/-!
# A291740: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - S)(1 - S^2).

The programs for A291740, the canonical program `A291740.P16627923226697675827` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291740 has offset 0).

The definition of A291740 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291740.P16627923226697675827

`ogf((1+x+2x^3-3x^4+x^5-3x^6-x^8)/(1-x-x^2-2x^4+3x^5-x^6+3x^7+x^9))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291740

/-- `ogf((1+x+2x^3-3x^4+x^5-3x^6-x^8)/(1-x-x^2-2x^4+3x^5-x^6+3x^7+x^9))` -/
def P16627923226697675827.Spec : Prop :=
  ∀ n, P16627923226697675827.a n = A291740 n

theorem P16627923226697675827.correct : P16627923226697675827.Spec := by
  intro n
  simp only [A291740]

end A291740

/-! ## A291740.P11954412306243518126

`A276057(n+5)/2`
-/

namespace A291740.P11954412306243518126
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A276057 (n + 5) : ℚ) / 2

end

end A291740.P11954412306243518126

namespace A291740

/-- `A276057(n+5)/2` -/
def P11954412306243518126.Spec : Prop :=
  ∀ n, P11954412306243518126.a n = (A291740 n : ℚ)

end A291740

/-! ## A291740.P3039398897039892489

`A273943(A276057(n+5))`
-/

namespace A291740.P3039398897039892489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A273943 (A276057 (n + 5)).toNat

end

end A291740.P3039398897039892489

namespace A291740

/-- `A273943(A276057(n+5))` -/
def P3039398897039892489.Spec : Prop :=
  ∀ n, P3039398897039892489.a n = A291740 n

end A291740

/-! ## A291740.P6123510131025669190

`xor(A276057(n+5)+1, A003188(A276057(n+5)+1))`
-/

namespace A291740.P6123510131025669190
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A276057 (n + 5) + 1) (A003188 (A276057 (n + 5) + 1).toNat)

end

end A291740.P6123510131025669190

namespace A291740

/-- `xor(A276057(n+5)+1, A003188(A276057(n+5)+1))` -/
def P6123510131025669190.Spec : Prop :=
  ∀ n, P6123510131025669190.a n = A291740 n

end A291740

/-! ## A291740.P14290529389877597913

`A249122(A276057(n+5)+1)`
-/

namespace A291740.P14290529389877597913
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A249122 (A276057 (n + 5) + 1).toNat

end

end A291740.P14290529389877597913

namespace A291740

/-- `A249122(A276057(n+5)+1)` -/
def P14290529389877597913.Spec : Prop :=
  ∀ n, P14290529389877597913.a n = A291740 n

end A291740

/-!
# A291741: p-INVERT of (1,0,1,0,0,0,0,...), where p(S) = (1 - S)(1 + S^2).

The programs for A291741, the canonical program `A291741.P9021143216699086633` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291741 has offset 0).

The definition of A291741 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291741.P9021143216699086633

`ogf((1-x+2x^2-2x^3+3x^4-x^5+3x^6+x^8)/(1-x+x^2-2x^3+2x^4-3x^5+x^6-3x^7-x^9))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291741

/-- `ogf((1-x+2x^2-2x^3+3x^4-x^5+3x^6+x^8)/(1-x+x^2-2x^3+2x^4-3x^5+x^6-3x^7-x^9))` -/
def P9021143216699086633.Spec : Prop :=
  ∀ n, P9021143216699086633.a n = A291741 n

theorem P9021143216699086633.correct : P9021143216699086633.Spec := by
  intro n
  simp only [A291741]

end A291741

/-! ## A291741.P12768629901189111634

`A002264(A107341(n+1)-A076341(n+1))`
-/

namespace A291741.P12768629901189111634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002264 (A107341 (n + 1) - A076341 (n + 1)).toNat

end

end A291741.P12768629901189111634

namespace A291741

/-- `A002264(A107341(n+1)-A076341(n+1))` -/
def P12768629901189111634.Spec : Prop :=
  ∀ n, P12768629901189111634.a n = A291741 n

end A291741

/-!
# A291742: Number of maximal independent vertex sets in the n-Fibonacci cube graph.

The programs for A291742, there is no canonical definition to state claims against.
-/

/-! ## A291742.P16066994963585019768

`or(2, A265536(C(n², 2)/6))`
-/

namespace A291742.P16066994963585019768
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (A265536 (SequenceMachineLib.roundAway ((Nat.choose (n ^ 2) 2 : ℚ) / 6)).toNat)

end

end A291742.P16066994963585019768

/-! ## A291742.P961899286447033325

`A321378(∑[n²+2]-2)+1+n`
-/

namespace A291742.P961899286447033325
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2 + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321378 (∑ j ∈ Finset.range (n + 1), f1 j - 2) + 1 + (n : ℤ)

end

end A291742.P961899286447033325

/-!
# A291743: G.f. A(x) satisfies: A(x - 2*x*A(x)) = x + x*A(x).

The programs for A291743, there is no canonical definition to state claims against.
-/

/-! ## A291743.P706355505051420818

`A020703(Δ[n^n]-a(n-1)+1)` with `a(0)=1`
-/

namespace A291743.P706355505051420818
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A020703 ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - a (n - 1) + 1).toNat

end

end A291743.P706355505051420818

/-!
# A291744: G.f. A(x) satisfies: A(x - x*A(x)) = x + 2*x*A(x).

The programs for A291744, there is no canonical definition to state claims against.
-/

/-! ## A291744.P16987780078878595644

`A275913(A277954(n))`
-/

namespace A291744.P16987780078878595644
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275913 (A277954 n).toNat

end

end A291744.P16987780078878595644

/-!
# A291745: Nonprimes of the form 3*k + 1.

The programs for A291745, the canonical program `A291745.P15561010009955465839` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291745 has offset 1).

The definition of A291745 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291745.P15561010009955465839

`3*A153309(1+n)+1`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A291745

/-- `3*A153309(1+n)+1` -/
def P15561010009955465839.Spec : Prop :=
  ∀ n, P15561010009955465839.a n = A291745 (n + 1)

theorem P15561010009955465839.correct : P15561010009955465839.Spec := by
  intro n
  simp only [A291745, Nat.add_sub_cancel]

end A291745

/-! ## A291745.P18431063996151179857

`3*A153184(n+1)-2`
-/

namespace A291745.P18431063996151179857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A153184 (n + 1) - 2

end

end A291745.P18431063996151179857

namespace A291745

/-- `3*A153184(n+1)-2` -/
def P18431063996151179857.Spec : Prop :=
  ∀ n, P18431063996151179857.a n = A291745 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18431063996151179857.correct : P18431063996151179857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291745] [A291745.P18431063996151179857.a, A291745.P15561010009955465839.a] [A153184, A153184.P14178844453753704744.f1, A153184.P14178844453753704744.f2, A153184.P14178844453753704744.a, A153309, A153309.P11630091338903611958.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A291745

/-! ## A291745.P11404104926021256871

`eq[1, A373977(n+1)]+1`
-/

namespace A291745.P11404104926021256871
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373977 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291745.P11404104926021256871

namespace A291745

/-- `eq[1, A373977(n+1)]+1` -/
def P11404104926021256871.Spec : Prop :=
  ∀ n, (P11404104926021256871.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P1543635216315512217

`filter[1+3*n, A005171(#)]`
-/

namespace A291745.P1543635216315512217
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j) = 1) n)

end

end A291745.P1543635216315512217

namespace A291745

/-- `filter[1+3*n, A005171(#)]` -/
def P1543635216315512217.Spec : Prop :=
  ∀ n, (P1543635216315512217.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P18318582734495569355

`filter[3*n+1, A373977(#)]`
-/

namespace A291745.P18318582734495569355
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A373977 (f1 j) = 1) n)

end

end A291745.P18318582734495569355

namespace A291745

/-- `filter[3*n+1, A373977(#)]` -/
def P18318582734495569355.Spec : Prop :=
  ∀ n, (P18318582734495569355.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P11881042599179459978

`3*comp[A024892(n+1)]+1`
-/

namespace A291745.P11881042599179459978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024892 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A291745.P11881042599179459978

namespace A291745

/-- `3*comp[A024892(n+1)]+1` -/
def P11881042599179459978.Spec : Prop :=
  ∀ n, (P11881042599179459978.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P2036584004666235547

`comp[∪[ceil(3*n/2), A000040(n+1)]]`
-/

namespace A291745.P2036584004666235547
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈3 * ((n : ℚ) / 2)⌉

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A291745.P2036584004666235547

namespace A291745

/-- `comp[∪[ceil(3*n/2), A000040(n+1)]]` -/
def P2036584004666235547.Spec : Prop :=
  ∀ n, (P2036584004666235547.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P1926347604027658930

`3*(lt[A020639(2*n+1+n), n+2]+1)-2`
-/

namespace A291745.P1926347604027658930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (2 * n + 1 + n)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (3 * (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1) : ℤ) - 2

end

end A291745.P1926347604027658930

namespace A291745

/-- `3*(lt[A020639(2*n+1+n), n+2]+1)-2` -/
def P1926347604027658930.Spec : Prop :=
  ∀ n, P1926347604027658930.a n = A291745 (n + 1)

end A291745

/-! ## A291745.P1123623050011830906

`∪[A016957(n), A091300(n+1)]`
-/

namespace A291745.P1123623050011830906
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016957 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091300 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P1123623050011830906

namespace A291745

/-- `∪[A016957(n), A091300(n+1)]` -/
def P1123623050011830906.Spec : Prop :=
  ∀ n, (P1123623050011830906.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P3204864972520976822

`A153309(n+1)+A153309(n+1)+A153184(n+1)`
-/

namespace A291745.P3204864972520976822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153309 (n + 1) + A153309 (n + 1) + A153184 (n + 1)

end

end A291745.P3204864972520976822

namespace A291745

/-- `A153309(n+1)+A153309(n+1)+A153184(n+1)` -/
def P3204864972520976822.Spec : Prop :=
  ∀ n, P3204864972520976822.a n = A291745 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3204864972520976822.correct : P3204864972520976822.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291745] [A291745.P3204864972520976822.a, A291745.P15561010009955465839.a] [A153184, A153184.P14178844453753704744.f1, A153184.P14178844453753704744.f2, A153184.P14178844453753704744.a, A153309, A153309.P11630091338903611958.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A291745

/-! ## A291745.P4988800699773035385

`A016777(A153309(n+1))`
-/

namespace A291745.P4988800699773035385
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 (A153309 (n + 1)).toNat

end

end A291745.P4988800699773035385

namespace A291745

/-- `A016777(A153309(n+1))` -/
def P4988800699773035385.Spec : Prop :=
  ∀ n, P4988800699773035385.a n = A291745 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4988800699773035385.correct : P4988800699773035385.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291745] [A291745.P4988800699773035385.a, A291745.P15561010009955465839.a] [A016777, A016777.P9931792138852554157.a, A153309, A153309.P11630091338903611958.a, A153184, A153184.P14178844453753704744.f1, A153184.P14178844453753704744.f2, A153184.P14178844453753704744.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A291745

/-! ## A291745.P13231440199609072927

`A008585(A153184(n+1))-2`
-/

namespace A291745.P13231440199609072927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008585 (A153184 (n + 1)).toNat - 2

end

end A291745.P13231440199609072927

namespace A291745

/-- `A008585(A153184(n+1))-2` -/
def P13231440199609072927.Spec : Prop :=
  ∀ n, P13231440199609072927.a n = A291745 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13231440199609072927.correct : P13231440199609072927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291745] [A291745.P13231440199609072927.a, A291745.P15561010009955465839.a] [A008585, A008585.P13732812384316341435.a, A153184, A153184.P14178844453753704744.f1, A153184.P14178844453753704744.f2, A153184.P14178844453753704744.a, A153309, A153309.P11630091338903611958.a, A010051, A010051.P2964579406648181973.f1, A010051.P2964579406648181973.a]

end A291745

/-! ## A291745.P4557070567721565802

`filter[A018252(1+n), #%3]`
-/

namespace A291745.P4557070567721565802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (1 + n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => Int.tmod (f1 j) 3 = 1) n)

end

end A291745.P4557070567721565802

namespace A291745

/-- `filter[A018252(1+n), #%3]` -/
def P4557070567721565802.Spec : Prop :=
  ∀ n, P4557070567721565802.a n = A291745 (n + 1)

end A291745

/-! ## A291745.P14080999661766308983

`∩[3*n+1, A018252(n+1)]`
-/

namespace A291745.P14080999661766308983
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P14080999661766308983

namespace A291745

/-- `∩[3*n+1, A018252(n+1)]` -/
def P14080999661766308983.Spec : Prop :=
  ∀ n, (P14080999661766308983.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P18291721021568983193

`∩[1+3*n, A141468(n+1)]`
-/

namespace A291745.P18291721021568983193
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + 3 * n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A141468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P18291721021568983193

namespace A291745

/-- `∩[1+3*n, A141468(n+1)]` -/
def P18291721021568983193.Spec : Prop :=
  ∀ n, (P18291721021568983193.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P17762965138077498109

`∩[A018252(n+1), A033627(n+1)]`
-/

namespace A291745.P17762965138077498109
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033627 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P17762965138077498109

namespace A291745

/-- `∩[A018252(n+1), A033627(n+1)]` -/
def P17762965138077498109.Spec : Prop :=
  ∀ n, (P17762965138077498109.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P16979643917666358150

`∩[A016777(n), A171993(n+1)]`
-/

namespace A291745.P16979643917666358150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016777 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P16979643917666358150

namespace A291745

/-- `∩[A016777(n), A171993(n+1)]` -/
def P16979643917666358150.Spec : Prop :=
  ∀ n, (P16979643917666358150.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P7694221334344196894

`∩[A026140(n+1), A171993(n+1)]`
-/

namespace A291745.P7694221334344196894
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026140 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P7694221334344196894

namespace A291745

/-- `∩[A026140(n+1), A171993(n+1)]` -/
def P7694221334344196894.Spec : Prop :=
  ∀ n, (P7694221334344196894.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P11468502315103316944

`∩[A026144(n+1), A171993(n+1)]`
-/

namespace A291745.P11468502315103316944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026144 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P11468502315103316944

namespace A291745

/-- `∩[A026144(n+1), A171993(n+1)]` -/
def P11468502315103316944.Spec : Prop :=
  ∀ n, (P11468502315103316944.a n : ℤ) = A291745 (n + 1)

end A291745

/-! ## A291745.P10566600211564867728

`∩[A026225(n+1), A171993(n+1)]`
-/

namespace A291745.P10566600211564867728
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026225 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171993 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291745.P10566600211564867728

namespace A291745

/-- `∩[A026225(n+1), A171993(n+1)]` -/
def P10566600211564867728.Spec : Prop :=
  ∀ n, (P10566600211564867728.a n : ℤ) = A291745 (n + 1)

end A291745

/-!
# A291746: Nonprimes of the form 5*k + 1.

The programs for A291746, there is no canonical definition to state claims against.
-/

/-! ## A291746.P7251148832783337752

`record[A005451(5*n+1)]`
-/

namespace A291746.P7251148832783337752
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (5 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291746.P7251148832783337752

/-! ## A291746.P14102761803748384720

`record[A191558(1+5*n)]`
-/

namespace A291746.P14102761803748384720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (1 + 5 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291746.P14102761803748384720

/-! ## A291746.P14956215210333239835

`record[A288469(5*n+1)]`
-/

namespace A291746.P14956215210333239835
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (5 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291746.P14956215210333239835

/-! ## A291746.P2564193347692091073

`record[A063928(10*n+2)]`
-/

namespace A291746.P2564193347692091073
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063928 (10 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291746.P2564193347692091073

/-! ## A291746.P4288539050196319951

`5*A153329(n+1)+1`
-/

namespace A291746.P4288539050196319951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  5 * A153329 (n + 1) + 1

end

end A291746.P4288539050196319951

/-! ## A291746.P11151168221144821463

`∩[5*n+1, A018252(n+1)]`
-/

namespace A291746.P11151168221144821463
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A291746.P11151168221144821463

/-! ## A291746.P14989229406284423096

`5*lt[A020639(5*n+1), n+2]+1`
-/

namespace A291746.P14989229406284423096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (5 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  5 * SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A291746.P14989229406284423096

/-! ## A291746.P9956048257985962643

`A016861(A153329(n+1))`
-/

namespace A291746.P9956048257985962643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 (A153329 (n + 1)).toNat

end

end A291746.P9956048257985962643

/-! ## A291746.P3986332306800490202

`filter[A016861(n), A005171(#)]`
-/

namespace A291746.P3986332306800490202
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A291746.P3986332306800490202

/-! ## A291746.P12408658588472780277

`eq[A055671(n), A152856(n)]`
-/

namespace A291746.P12408658588472780277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055671 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A152856 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A291746.P12408658588472780277

/-!
# A291747: Nonprimes of the form 7*k + 1.

The programs for A291747, there is no canonical definition to state claims against.
-/

/-! ## A291747.P1617895225487450997

`record[A005451(7*n+1)]`
-/

namespace A291747.P1617895225487450997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005451 (7 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291747.P1617895225487450997

/-! ## A291747.P12856705998075323354

`record[A135684(7*n+1)]`
-/

namespace A291747.P12856705998075323354
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A135684 (7 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291747.P12856705998075323354

/-! ## A291747.P15578696231842293608

`record[A191558(7*n+1)]`
-/

namespace A291747.P15578696231842293608
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (7 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291747.P15578696231842293608

/-! ## A291747.P10227928574550703920

`record[A288469(7*n+1)]`
-/

namespace A291747.P10227928574550703920
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (7 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291747.P10227928574550703920

/-! ## A291747.P6413694622428699096

`record[A063928(7*n+2)]`
-/

namespace A291747.P6413694622428699096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063928 (7 * n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A291747.P6413694622428699096

/-! ## A291747.P16764332990425395014

`∩[A018252(n+1), 7*n+1]`
-/

namespace A291747.P16764332990425395014
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  7 * n + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A291747.P16764332990425395014

/-! ## A291747.P15880571132645825154

`filter[A016993(n), A005171(#)]`
-/

namespace A291747.P15880571132645825154
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A291747.P15880571132645825154

/-! ## A291747.P5402313711915715094

`filter[A016993(n), A292438(#)]`
-/

namespace A291747.P5402313711915715094
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016993 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A291747.P5402313711915715094

/-! ## A291747.P9143804341845077227

`filter[A026474(n+1), A292438(#)]`
-/

namespace A291747.P9143804341845077227
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026474 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A292438 (f1 j).toNat = 1) n)

end

end A291747.P9143804341845077227

/-! ## A291747.P18263189625891835958

`filter[A304500(3*n), A005171(#)]`
-/

namespace A291747.P18263189625891835958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A304500 (3 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A005171 (f1 j).toNat = 1) n)

end

end A291747.P18263189625891835958

/-!
# A291748: Expansion of Product_{k>=1} (1 + x^(2*k^2 - 1)).

The programs for A291748, there is no canonical definition to state claims against.
-/

/-! ## A291748.P17965665856183579205

`A279280(lt[A128155(n+1), A158371(n+1)])`
-/

namespace A291748.P17965665856183579205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128155 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158371 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A279280 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291748.P17965665856183579205

/-! ## A291748.P9433171375585467871

`and(A248105(A008720(5*n+9)), A267513(3*(n+6)))`
-/

namespace A291748.P9433171375585467871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A248105 (A008720 (5 * n + 9)).toNat) (A267513 (3 * (n + 6)))

end

end A291748.P9433171375585467871

/-! ## A291748.P5926734362295839552

`abs(Δ[A079998(A117385(2*(n+2)))])`
-/

namespace A291748.P5926734362295839552
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079998 (A117385 (2 * (n + 2))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |f1 (n + 1) - f1 n|

end

end A291748.P5926734362295839552

/-!
# A291749: Expansion of Product_{k>=1} (1 + x^(2*k^2 + 1)).

The programs for A291749, there is no canonical definition to state claims against.
-/

/-! ## A291749.P1646715949444468387

`A097325(Δ[A036605(A156301(n))])`
-/

namespace A291749.P1646715949444468387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036605 (A156301 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A097325 (f1 (n + 1) - f1 n).toNat

end

end A291749.P1646715949444468387

/-! ## A291749.P6856812589977686900

`A121262(∑[A325171(2*(n+1))-A121262(n)])`
-/

namespace A291749.P6856812589977686900
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325171 (2 * (n + 1)) - A121262 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121262 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A291749.P6856812589977686900

/-! ## A291749.P3669132780713002563

`A000035(∪[2^(n+3)-A163695(n+3), A027383(n)])`
-/

namespace A291749.P3669132780713002563
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 3) : ℤ) - A163695 (n + 3)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000035 (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n)

end

end A291749.P3669132780713002563

/-! ## A291749.P3971032089455908785

`and(A024692(n+1), A128851(n))`
-/

namespace A291749.P3971032089455908785
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A024692 (n + 1)) (A128851 n)

end

end A291749.P3971032089455908785

/-! ## A291749.P7128312494501477402

`and(A024692(n+1), A108859(n+1))`
-/

namespace A291749.P7128312494501477402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A024692 (n + 1)) (A108859 (n + 1))

end

end A291749.P7128312494501477402

/-!
# A291750: a(n) = (1/2)*(2 + ((A003557(n) + A048250(n))^2) - A003557(n) - 3*A048250(n)), where A003557(n) = n divided by largest squarefree divisor of n, and A048250(n) = sum of the squarefree divisors of n.

The programs for A291750, the canonical program `A291750.P5209050474501545968` is in `Seq.B002.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291750 has offset 1).

The definition of A291750 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291750.P5209050474501545968

`1/2*(2+(A003557(n+1)+A048250(n+1))²-A003557(n+1)-3*A048250(n+1))`

The canonical program, it is in `Seq.B002.C006`.
-/

namespace A291750

/-- `1/2*(2+(A003557(n+1)+A048250(n+1))²-A003557(n+1)-3*A048250(n+1))` -/
def P5209050474501545968.Spec : Prop :=
  ∀ n, P5209050474501545968.a n = (A291750 (n + 1) : ℚ)

end A291750

/-! ## A291750.P5486515860402833846

`(2+(A003557(n+1)+A048250(n+1))²-A003557(n+1)-3*A048250(n+1))/2`
-/

namespace A291750.P5486515860402833846
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + (A003557 (n + 1) + A048250 (n + 1)) ^ 2 - A003557 (n + 1) - 3 * A048250 (n + 1) : ℚ) / 2

end

end A291750.P5486515860402833846

namespace A291750

/-- `(2+(A003557(n+1)+A048250(n+1))²-A003557(n+1)-3*A048250(n+1))/2` -/
def P5486515860402833846.Spec : Prop :=
  ∀ n, P5486515860402833846.a n = (A291750 (n + 1) : ℚ)

end A291750

/-!
# A291751: Lexicographically earliest such sequence a that a(i) = a(j) => A003557(i) = A003557(j) and A048250(i) = A048250(j), for all i, j.

The programs for A291751, there is no canonical definition to state claims against.
-/

/-! ## A291751.P10921468771505049036

`A002260(A038722(A291752(n+1)))`
-/

namespace A291751.P10921468771505049036
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (A038722 (A291752 (n + 1)).toNat).toNat

end

end A291751.P10921468771505049036

/-! ## A291751.P9353972324226723015

`A004736(A291752(1+n))`
-/

namespace A291751.P9353972324226723015
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A291752 (1 + n)).toNat

end

end A291751.P9353972324226723015

/-! ## A291751.P7867283533998033972

`A193592(A291752(n+1)-1)`
-/

namespace A291751.P7867283533998033972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193592 (A291752 (n + 1) - 1).toNat

end

end A291751.P7867283533998033972

/-! ## A291751.P13948929591392359626

`A193739(A291752(n+1)-1)`
-/

namespace A291751.P13948929591392359626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193739 (A291752 (n + 1) - 1).toNat

end

end A291751.P13948929591392359626

/-! ## A291751.P15999613785856046568

`A025581(A291752(n+1)-1)+1`
-/

namespace A291751.P15999613785856046568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025581 (A291752 (n + 1) - 1).toNat + 1

end

end A291751.P15999613785856046568

/-! ## A291751.P3171685384848102112

`A144257(A291752(n+1))+A057427(n)`
-/

namespace A291751.P3171685384848102112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144257 (A291752 (n + 1)).toNat + A057427 n

end

end A291751.P3171685384848102112

/-! ## A291751.P15351624705035785767

`A003991(A291752(n+1))/A101296(n+1)`
-/

namespace A291751.P15351624705035785767
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (A291752 (n + 1)).toNat : ℚ) / (A101296 (n + 1) : ℚ)

end

end A291751.P15351624705035785767

/-! ## A291751.P13292649883138043526

`A003991(A291752(n+1))/(A320110(2*(n+1))-1)`
-/

namespace A291751.P13292649883138043526
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (A291752 (n + 1)).toNat : ℚ) / (A320110 (2 * (n + 1)) - 1 : ℚ)

end

end A291751.P13292649883138043526

/-! ## A291751.P10164373561716701496

`A003991(A291752(n+1))/A002260(A286467(n+1))`
-/

namespace A291751.P10164373561716701496
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (A291752 (n + 1)).toNat : ℚ) / (A002260 (A286467 (n + 1)).toNat : ℚ)

end

end A291751.P10164373561716701496

/-! ## A291751.P5062874075341608602

`A003991(A291752(n+1))/A144328(A286454(n+1)+1)`
-/

namespace A291751.P5062874075341608602
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (A291752 (n + 1)).toNat : ℚ) / (A144328 (A286454 (n + 1) + 1).toNat : ℚ)

end

end A291751.P5062874075341608602

/-! ## A291751.P11379002272411706731

`A003991(A291752(n+1))/A329901(A238745(n+1))`
-/

namespace A291751.P11379002272411706731
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003991 (A291752 (n + 1)).toNat : ℚ) / (A329901 (A238745 (n + 1)).toNat : ℚ)

end

end A291751.P11379002272411706731

/-!
# A291752: Compound filter: a(n) = P(A101296(n), A291751(n)), where P(n,k) is sequence A000027 used as a pairing function.

The programs for A291752, there is no canonical definition to state claims against.
-/

/-! ## A291752.P4617896534443637477

`1/2*(2+(A101296(n+1)+A291751(n+1))²-A101296(n+1)-3*A291751(n+1))`
-/

namespace A291752.P4617896534443637477
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (2 + (A101296 (n + 1) + A291751 (n + 1)) ^ 2 - A101296 (n + 1) - 3 * A291751 (n + 1) : ℚ)

end

end A291752.P4617896534443637477

/-!
# A291753: a(n) is the length of stage n in A137843.

The programs for A291753, there is no canonical definition to state claims against.
-/

/-! ## A291753.P5911248150126350805

`2*a(n-1)+A137843(n)%2` with `a(0)=1`
-/

namespace A291753.P5911248150126350805
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + Int.tmod (A137843 n) 2

end

end A291753.P5911248150126350805

/-! ## A291753.P12433250215145011476

`A112306(n)+A044941(A020707(n))`
-/

namespace A291753.P12433250215145011476
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112306 n + A044941 (A020707 n).toNat

end

end A291753.P12433250215145011476

/-! ## A291753.P454802725454398110

`A112306(n)+A044941(A146541(n))`
-/

namespace A291753.P454802725454398110
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A112306 n + A044941 (A146541 n).toNat

end

end A291753.P454802725454398110

/-! ## A291753.P18367819430885566989

`A185036(A048311(n))+A112306(n)`
-/

namespace A291753.P18367819430885566989
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A185036 (A048311 n).toNat + A112306 n

end

end A291753.P18367819430885566989

/-! ## A291753.P13971811364920903389

`or(A068527(A011782(n)), A112306(n))`
-/

namespace A291753.P13971811364920903389
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A068527 (A011782 n).toNat) (A112306 n)

end

end A291753.P13971811364920903389

/-!
# A291754: a(n) is the length of stage n in A137844.

The programs for A291754, there is no canonical definition to state claims against.
-/

/-! ## A291754.P12489071925652393915

`2*a(n-1)+A137844(n)%2` with `a(0)=1`
-/

namespace A291754.P12489071925652393915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) + Int.tmod (A137844 n) 2

end

end A291754.P12489071925652393915

/-! ## A291754.P14953727482431823513

`or(2*a(n-1), A131719(A110519(n)))` with `a(0)=1`
-/

namespace A291754.P14953727482431823513
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A131719 (A110519 n).toNat)

end

end A291754.P14953727482431823513

/-! ## A291754.P2664493061188796814

`or(2*a(n-1), A120966(A094638(n+1)))` with `a(0)=1`
-/

namespace A291754.P2664493061188796814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  Int.lor (2 * a (n - 1)) (A120966 (A094638 (n + 1)).toNat)

end

end A291754.P2664493061188796814

/-! ## A291754.P8753085488464448545

`2*a(n-1)-A188470(n+1)/A008683(A075058(n))` with `a(0)=1`
-/

namespace A291754.P8753085488464448545
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  2 * a (n - 1) - (A188470 (n + 1) : ℚ) / (A008683 (A075058 n).toNat : ℚ)

end

end A291754.P8753085488464448545

/-! ## A291754.P9121015261907441900

`or(A000975(n), A329825(A000079(n)))`
-/

namespace A291754.P9121015261907441900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A000975 n) (A329825 (A000079 n).toNat)

end

end A291754.P9121015261907441900

/-!
# A291755: Compound filter (multiplicative order of 2 mod 2n+1 & eulerphi(2n+1)): a(n) = P(A002326(n), A037225(n)), where P(n,k) is sequence A000027 used as a pairing function.

The programs for A291755, there is no canonical definition to state claims against.
-/

/-! ## A291755.P9479204675197736389

`1/2*(2+(A002326(n)+A000010(2*n+1))²-A002326(n)-3*A000010(2*n+1))`
-/

namespace A291755.P9479204675197736389
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * (2 + (A002326 n + A000010 (2 * n + 1)) ^ 2 - A002326 n - 3 * A000010 (2 * n + 1) : ℚ)

end

end A291755.P9479204675197736389

/-!
# A291756: Compound filter: a(n) = P(A003557(n), A000010(n)), where P(n,k) is sequence A000027 used as a pairing function.

The programs for A291756, the canonical program `A291756.P7501113078620905802` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291756 has offset 1).

The definition of A291756 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291756.P7501113078620905802

`1/2*(2+(A003557(n+1)+A000010(n+1))²-A003557(n+1)-3*A000010(n+1))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A291756

/-- `1/2*(2+(A003557(n+1)+A000010(n+1))²-A003557(n+1)-3*A000010(n+1))` -/
def P7501113078620905802.Spec : Prop :=
  ∀ n, P7501113078620905802.a n = (A291756 (n + 1) : ℚ)

end A291756

/-!
# A291757: a(n) = (1/2)*(2 + ((A003557(n)+A046523(n))^2) - A003557(n) - 3*A046523(n)).

The programs for A291757, the canonical program `A291757.P8333880744549637240` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291757 has offset 1).

The definition of A291757 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291757.P8333880744549637240

`1/2*(2+(A003557(n+1)+A046523(n+1))²-A003557(n+1)-3*A046523(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A291757

/-- `1/2*(2+(A003557(n+1)+A046523(n+1))²-A003557(n+1)-3*A046523(n+1))` -/
def P8333880744549637240.Spec : Prop :=
  ∀ n, P8333880744549637240.a n = (A291757 (n + 1) : ℚ)

end A291757

/-!
# A291758: Compound filter (prime signature of n & sum of squarefree divisors of n): a(n) = P(A046523(n), A048250(n)), where P(n,k) is sequence A000027 used as a pairing function.

The programs for A291758, the canonical program `A291758.P10546400910474517383` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291758 has offset 1).

The definition of A291758 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291758.P10546400910474517383

`1/2*(2+(A046523(n+1)+A048250(n+1))²-A046523(n+1)-3*A048250(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A291758

/-- `1/2*(2+(A046523(n+1)+A048250(n+1))²-A046523(n+1)-3*A048250(n+1))` -/
def P10546400910474517383.Spec : Prop :=
  ∀ n, P10546400910474517383.a n = (A291758 (n + 1) : ℚ)

end A291758

/-! ## A291758.P17922414326885037906

`A286360(n+1)%A007947(A307888(n+1))`
-/

namespace A291758.P17922414326885037906
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286360 (n + 1)) (A007947 (A307888 (n + 1)).toNat)

end

end A291758.P17922414326885037906

namespace A291758

/-- `A286360(n+1)%A007947(A307888(n+1))` -/
def P17922414326885037906.Spec : Prop :=
  ∀ n, P17922414326885037906.a n = A291758 (n + 1)

end A291758

/-!
# A291759: Binary encoding of 2-digits in ternary representation of A048673(n).

The programs for A291759, the canonical program `A291759.P1154487178848887037` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291759 has offset 1).

The definition of A291759 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A289814, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A291759.P1154487178848887037

`A289814(A048673(n+1))`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A291759

/-- `A289814(A048673(n+1))` -/
def P1154487178848887037.Spec : Prop :=
  ∀ n, P1154487178848887037.a n = A291759 (n + 1)

theorem P1154487178848887037.correct : P1154487178848887037.Spec := by
  intro n
  simp only [A291759, Nat.add_sub_cancel]

end A291759

/-! ## A291759.P14441263431899138292

`A291760(A254115(n+1))`
-/

namespace A291759.P14441263431899138292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291760 (A254115 (n + 1)).toNat

end

end A291759.P14441263431899138292

namespace A291759

/-- `A291760(A254115(n+1))` -/
def P14441263431899138292.Spec : Prop :=
  ∀ n, P14441263431899138292.a n = A291759 (n + 1)

end A291759

/-! ## A291759.P12003098220370570118

`A291763(A243071(n+1))`
-/

namespace A291759.P12003098220370570118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291763 (A243071 (n + 1)).toNat

end

end A291759.P12003098220370570118

namespace A291759

/-- `A291763(A243071(n+1))` -/
def P12003098220370570118.Spec : Prop :=
  ∀ n, P12003098220370570118.a n = A291759 (n + 1)

end A291759

/-!
# A291760: Binary encoding of 2-digits in ternary representation of A254103(n).

The programs for A291760, there is no canonical definition to state claims against.
-/

/-! ## A291760.P4997886100208065692

`A289814(A254103(n))`
-/

namespace A291760.P4997886100208065692
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289814 (A254103 n).toNat

end

end A291760.P4997886100208065692

/-! ## A291760.P17055164033281459936

`A289831(A254103(n))-A304760(n)`
-/

namespace A291760.P17055164033281459936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289831 (A254103 n).toNat - A304760 n

end

end A291760.P17055164033281459936

/-! ## A291760.P17318406020334925997

`∑{e}[A000045(A038754(A304746(n))), #]`
-/

namespace A291760.P17318406020334925997
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (A038754 (A304746 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A291760.P17318406020334925997

/-! ## A291760.P1182273439983863005

`∑{e}[A345342(A304746(n)), #]`
-/

namespace A291760.P1182273439983863005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A345342 (A304746 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A291760.P1182273439983863005

/-! ## A291760.P16175570452181936203

`(3*n+1)%A037445(A094980(n))`
-/

namespace A291760.P16175570452181936203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (3 * n + 1 : ℤ) (A037445 (A094980 n).toNat)

end

end A291760.P16175570452181936203

/-!
# A291761: Restricted growth sequence transform of ((-1)^n)*A046523(n); filter combining the parity and the prime signature of n.

The programs for A291761, there is no canonical definition to state claims against.
-/

/-! ## A291761.P15848292906720320739

`A305891(A089247(n+1)%A319323(n+1))`
-/

namespace A291761.P15848292906720320739
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305891 (Int.tmod (A089247 (n + 1)) (A319323 (n + 1))).toNat

end

end A291761.P15848292906720320739

/-! ## A291761.P11031105790973130458

`A373250(A097272(n+1)%A279102(3*n+2))`
-/

namespace A291761.P11031105790973130458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373250 (Int.tmod (A097272 (n + 1)) (A279102 (3 * n + 2))).toNat

end

end A291761.P11031105790973130458

/-! ## A291761.P9295721835830563775

`∏{e}[record[and(-3, 2^n)], A319337(#)]`
-/

namespace A291761.P9295721835830563775
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-3) (2 ^ n : ℤ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A319337 (Nat.factorization (f1 n).natAbs p)

end

end A291761.P9295721835830563775

/-! ## A291761.P2826531291079683351

`∏{e}[Δ[A126646(n)], A319337(#)]`
-/

namespace A291761.P2826531291079683351
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, A319337 (Nat.factorization (f1 n).natAbs p)

end

end A291761.P2826531291079683351

/-!
# A291763: Binary encoding of 2-digits in ternary representation of A245612(n).

The programs for A291763, the canonical program `A291763.P8562917103276515339` is in `Seq.B008.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291763 has offset 0).

The definition of A291763 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A245612, A289814, whose definitions are only conditional or conjectured, so it is only correct if theirs are. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A291763.P8562917103276515339

`A289814(A245612(n))`

The canonical program, it is in `Seq.B008.C000`.
-/

namespace A291763

/-- `A289814(A245612(n))` -/
def P8562917103276515339.Spec : Prop :=
  ∀ n, P8562917103276515339.a n = A291763 n

theorem P8562917103276515339.correct : P8562917103276515339.Spec := by
  intro n
  simp only [A291763]

end A291763

/-! ## A291763.P13180590381165670252

`A291759(A163511(n))`
-/

namespace A291763.P13180590381165670252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291759 (A163511 n).toNat

end

end A291763.P13180590381165670252

namespace A291763

/-- `A291759(A163511(n))` -/
def P13180590381165670252.Spec : Prop :=
  ∀ n, P13180590381165670252.a n = A291763 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P13180590381165670252.correct : P13180590381165670252.Spec := by
  sequence_tactic Tactics.offset_window_closers [A291763] [A291763.P13180590381165670252.a, A291763.P8562917103276515339.a] []

end A291763

/-! ## A291763.P638486481277374795

`A328749(A245612(n))+A305295(n)`
-/

namespace A291763.P638486481277374795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328749 (A245612 n).toNat + A305295 n

end

end A291763.P638486481277374795

namespace A291763

/-- `A328749(A245612(n))+A305295(n)` -/
def P638486481277374795.Spec : Prop :=
  ∀ n, P638486481277374795.a n = A291763 n

/-- Found by the tactic `unfold_references`. -/
theorem P638486481277374795.correct : P638486481277374795.Spec := by
  intro n
  simp only [A291763, Nat.add_sub_cancel, A291763.P638486481277374795.a, A291763.P8562917103276515339.a, A245612, A245612.P9111246450174136386.a, A289814, A289814.P11371932108795153936.a, A305295, A305295.P5022715488973413442.a, A328749, A328749.P17846108739945119774.a, A048673, A048673.P12408119014961415605.a, A163511, A163511.P5635496813650871695.a, A289813, A289813.P9011554254818249259.a, A003961, A003961.P682539252440638896.f1, A003961.P682539252440638896.a, A004488, A004488.P15486159278781190577.a, A145342, A145342.P11180459690303212781.a, A253563, A253563.P8520361847049590329.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000720, A000720.P1755771944745605250.f2, A000720.P1755771944745605250.f1, A000720.P1755771944745605250.a, A003557, A003557.P6364735403900941810.a, A057335, A057335.P1378643245781663048.a, A145341, A145341.P17834554394848515737.a, A168237, A168237.P16144499980385937737.a, A300222, A300222.P16406266268068730929.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A291763

/-!
# A291764: Restricted growth sequence transform of A291784, (psi(n) + phi(n))/2.

The programs for A291764, there is no canonical definition to state claims against.
-/

/-! ## A291764.P12879972237134168277

`∑[A284490(A318795(A135587(2*(n+2))))]`
-/

namespace A291764.P12879972237134168277
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284490 (A318795 (A135587 (2 * (n + 2))).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291764.P12879972237134168277

/-! ## A291764.P13857551698327037157

`∑[A005713(A023538(n+1)-n)]`
-/

namespace A291764.P13857551698327037157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005713 (A023538 (n + 1) - (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291764.P13857551698327037157

/-! ## A291764.P14558168676703006565

`a(n-1)+A169585(n)+A005713(A023538(n+1)-n)` with `a(0)=1, a(1)=2`
-/

namespace A291764.P14558168676703006565
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  a (n - 1) + (A169585 n + A005713 (A023538 (n + 1) - (n : ℤ)).toNat)

end

end A291764.P14558168676703006565

/-! ## A291764.P15395509717877004904

`a(n-1)+A005713(A023538(n+1)-n)*A019430(2*n)` with `a(0)=1`
-/

namespace A291764.P15395509717877004904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  a (n - 1) + A005713 (A023538 (n + 1) - (n : ℤ)).toNat * A019430 (2 * n)

end

end A291764.P15395509717877004904

/-! ## A291764.P14039776898212058441

`∑[A326029(3*n+10)%2]`
-/

namespace A291764.P14039776898212058441
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A326029 (3 * n + 10)) 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291764.P14039776898212058441

/-!
# A291765: Compound filter (sum of proper divisors & prime signature): a(n) = P(A001065(n), A046523(n)), where P(n,k) is sequence A000027 used as a pairing function.

The programs for A291765, the canonical program `A291765.P1288831403050932489` is in `Seq.B007.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291765 has offset 1).

The definition of A291765 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291765.P1288831403050932489

`1/2*(2+(A001065(n+1)+A046523(n+1))²-A001065(n+1)-3*A046523(n+1))`

The canonical program, it is in `Seq.B007.C001`.
-/

namespace A291765

/-- `1/2*(2+(A001065(n+1)+A046523(n+1))²-A001065(n+1)-3*A046523(n+1))` -/
def P1288831403050932489.Spec : Prop :=
  ∀ n, P1288831403050932489.a n = (A291765 (n + 1) : ℚ)

end A291765

/-! ## A291765.P2917079938068454566

`(2+(A001065(n+1)+A046523(n+1))²-A001065(n+1)-3*A046523(n+1))/2`
-/

namespace A291765.P2917079938068454566
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 + (A001065 (n + 1) + A046523 (n + 1)) ^ 2 - A001065 (n + 1) - 3 * A046523 (n + 1) : ℚ) / 2

end

end A291765.P2917079938068454566

namespace A291765

/-- `(2+(A001065(n+1)+A046523(n+1))²-A001065(n+1)-3*A046523(n+1))/2` -/
def P2917079938068454566.Spec : Prop :=
  ∀ n, P2917079938068454566.a n = (A291765 (n + 1) : ℚ)

end A291765

/-!
# A291767: Odd bisection of A291761.

The programs for A291767, there is no canonical definition to state claims against.
-/

/-! ## A291767.P11291608403860553677

`A291761(2*n+1)`
-/

namespace A291767.P11291608403860553677
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291761 (2 * n + 1)

end

end A291767.P11291608403860553677

/-! ## A291767.P7013018632644634563

`A361430(A335850(A360908((2*n+1)²)))`
-/

namespace A291767.P7013018632644634563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A361430 (A335850 (A360908 ((2 * n + 1) ^ 2)).toNat).toNat

end

end A291767.P7013018632644634563

/-!
# A291768: Even bisection of A291761.

The programs for A291768, there is no canonical definition to state claims against.
-/

/-! ## A291768.P14026487970725055413

`A291761(2*(n+1))`
-/

namespace A291768.P14026487970725055413
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291761 (2 * (n + 1))

end

end A291768.P14026487970725055413

/-!
# A291769: Restricted growth sequence transform of A292249; filter combining multiplicative order of 2 mod 2n+1 & prime signature of 2n+1 (A002326 & A278223).

The programs for A291769, there is no canonical definition to state claims against.
-/

/-! ## A291769.P5842984211172687670

`A336934(Δ[n²])`
-/

namespace A291769.P5842984211172687670
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336934 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A291769.P5842984211172687670

/-!
# A291770: A binary encoding of the zeros in ternary representation of n.

The programs for A291770, the canonical program `A291770.P14763637493214319991` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291770 has offset 1).

The definition of A291770 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291770.P14763637493214319991

`A035327(A289831(n+1))`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A291770

/-- `A035327(A289831(n+1))` -/
def P14763637493214319991.Spec : Prop :=
  ∀ n, P14763637493214319991.a n = A291770 (n + 1)

theorem P14763637493214319991.correct : P14763637493214319991.Spec := by
  intro n
  simp only [A291770, Nat.add_sub_cancel]

end A291770

/-! ## A291770.P12103403022201845166

`A289814(A274601(n+1)-1)`
-/

namespace A291770.P12103403022201845166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289814 (A274601 (n + 1) - 1).toNat

end

end A291770.P12103403022201845166

namespace A291770

/-- `A289814(A274601(n+1)-1)` -/
def P12103403022201845166.Spec : Prop :=
  ∀ n, P12103403022201845166.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P9865273988154020251

`A289814(A274601(n+2))`
-/

namespace A291770.P9865273988154020251
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289814 (A274601 (n + 2)).toNat

end

end A291770.P9865273988154020251

namespace A291770

/-- `A289814(A274601(n+2))` -/
def P9865273988154020251.Spec : Prop :=
  ∀ n, P9865273988154020251.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P15245597330424885749

`A292250(A064216(n+1))`
-/

namespace A291770.P15245597330424885749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292250 (A064216 (n + 1)).toNat

end

end A291770.P15245597330424885749

namespace A291770

/-- `A292250(A064216(n+1))` -/
def P15245597330424885749.Spec : Prop :=
  ∀ n, P15245597330424885749.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P9101775441550813995

`A292370(A006288(n+1))`
-/

namespace A291770.P9101775441550813995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292370 (A006288 (n + 1)).toNat

end

end A291770.P9101775441550813995

namespace A291770

/-- `A292370(A006288(n+1))` -/
def P9101775441550813995.Spec : Prop :=
  ∀ n, P9101775441550813995.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P429154837427513538

`A289814(A171960(n+1))`
-/

namespace A291770.P429154837427513538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289814 (A171960 (n + 1)).toNat

end

end A291770.P429154837427513538

namespace A291770

/-- `A289814(A171960(n+1))` -/
def P429154837427513538.Spec : Prop :=
  ∀ n, P429154837427513538.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P8319688465366528106

`A289813(A256293(n+1))`
-/

namespace A291770.P8319688465366528106
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289813 (A256293 (n + 1)).toNat

end

end A291770.P8319688465366528106

namespace A291770

/-- `A289813(A256293(n+1))` -/
def P8319688465366528106.Spec : Prop :=
  ∀ n, P8319688465366528106.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P15127306754509385383

`A343230(A374363(n+1))`
-/

namespace A291770.P15127306754509385383
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343230 (A374363 (n + 1)).toNat

end

end A291770.P15127306754509385383

namespace A291770

/-- `A343230(A374363(n+1))` -/
def P15127306754509385383.Spec : Prop :=
  ∀ n, P15127306754509385383.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P3362103766955316514

`A343229(lt[A338247(n), n])`
-/

namespace A291770.P3362103766955316514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A338247 n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343229 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A291770.P3362103766955316514

namespace A291770

/-- `A343229(lt[A338247(n), n])` -/
def P3362103766955316514.Spec : Prop :=
  ∀ n, P3362103766955316514.a n = A291770 (n + 1)

end A291770

/-! ## A291770.P11294653532743465896

`A292240(A254104(n+1))`
-/

namespace A291770.P11294653532743465896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A292240 (A254104 (n + 1)).toNat

end

end A291770.P11294653532743465896

namespace A291770

/-- `A292240(A254104(n+1))` -/
def P11294653532743465896.Spec : Prop :=
  ∀ n, P11294653532743465896.a n = A291770 (n + 1)

end A291770

/-!
# A291771: Filter based on runlengths of 0-digits in base-3 expansion of n: a(n) = A278222(A291770(n)).

The programs for A291771, the canonical program `A291771.P9273662202954046865` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291771 has offset 1).

The definition of A291771 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A291770, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A291771.P9273662202954046865

`A278222(A291770(n+1))`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A291771

/-- `A278222(A291770(n+1))` -/
def P9273662202954046865.Spec : Prop :=
  ∀ n, P9273662202954046865.a n = A291771 (n + 1)

theorem P9273662202954046865.correct : P9273662202954046865.Spec := by
  intro n
  simp only [A291771, Nat.add_sub_cancel]

end A291771

/-! ## A291771.P18029092123109385862

`A290092(A171960(n+1))`
-/

namespace A291771.P18029092123109385862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290092 (A171960 (n + 1)).toNat

end

end A291771.P18029092123109385862

namespace A291771

/-- `A290092(A171960(n+1))` -/
def P18029092123109385862.Spec : Prop :=
  ∀ n, P18029092123109385862.a n = A291771 (n + 1)

end A291771

/-! ## A291771.P5924325659209366932

`A290091(A256293(1+n))`
-/

namespace A291771.P5924325659209366932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290091 (A256293 (1 + n)).toNat

end

end A291771.P5924325659209366932

namespace A291771

/-- `A290091(A256293(1+n))` -/
def P5924325659209366932.Spec : Prop :=
  ∀ n, P5924325659209366932.a n = A291771 (n + 1)

end A291771

/-! ## A291771.P12589016388041533

`A070777(A366347(n+1))`
-/

namespace A291771.P12589016388041533
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070777 (A366347 (n + 1)).toNat

end

end A291771.P12589016388041533

namespace A291771

/-- `A070777(A366347(n+1))` -/
def P12589016388041533.Spec : Prop :=
  ∀ n, P12589016388041533.a n = A291771 (n + 1)

end A291771

/-! ## A291771.P5278023602346133544

`A080100(A365279(n+1))`
-/

namespace A291771.P5278023602346133544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080100 (A365279 (n + 1)).toNat

end

end A291771.P5278023602346133544

namespace A291771

/-- `A080100(A365279(n+1))` -/
def P5278023602346133544.Spec : Prop :=
  ∀ n, P5278023602346133544.a n = A291771 (n + 1)

end A291771

/-!
# A291772: Number of minimal dominating sets in the 2n-crossed prism graph.

The programs for A291772, the canonical program `A291772.P10698749176541440147` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291772 has offset 1).

The definition of A291772 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291772.P10698749176541440147

`ogf((4-4x+21x^2+68x^3+10x^4)/(1-4x+2x^2-7x^3-17x^4-2x^5))`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291772

/-- `ogf((4-4x+21x^2+68x^3+10x^4)/(1-4x+2x^2-7x^3-17x^4-2x^5))` -/
def P10698749176541440147.Spec : Prop :=
  ∀ n, P10698749176541440147.a n = A291772 (n + 1)

theorem P10698749176541440147.correct : P10698749176541440147.Spec := by
  intro n
  simp only [A291772, Nat.add_sub_cancel]

end A291772

/-!
# A291773: Domination number of the n-Apollonian network.

The programs for A291773, the canonical program `A291773.P2027793909205803490` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291773 has offset 1).

The definition of A291773 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291773.P2408175768483950555

`ogf((1-3x+2x^2-5x^3)/(1-4x+3x^2))`
-/

namespace A291773.P2408175768483950555
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3, 2, -5] [1, -4, 3] n

end

end A291773.P2408175768483950555

namespace A291773

/-- `ogf((1-3x+2x^2-5x^3)/(1-4x+3x^2))` -/
def P2408175768483950555.Spec : Prop :=
  ∀ n, P2408175768483950555.a n = A291773 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2408175768483950555.correct : P2408175768483950555.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A291773, Nat.add_sub_cancel, A291773.P2408175768483950555.a, A291773.P2027793909205803490.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A291773

/-! ## A291773.P2027793909205803490

`4*a(n-1)-3*a(n-2)` with `a(0)=1, a(1)=1, a(2)=3, a(3)=4`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291773

/-- `4*a(n-1)-3*a(n-2)` -/
def P2027793909205803490.Spec : Prop :=
  ∀ n, P2027793909205803490.a n = A291773 (n + 1)

theorem P2027793909205803490.correct : P2027793909205803490.Spec := by
  intro n
  simp only [A291773, Nat.add_sub_cancel]

end A291773

/-! ## A291773.P6422807002163143247

`3*a(n-1)-5` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A291773.P6422807002163143247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  3 * a (n - 1) - 5

end

end A291773.P6422807002163143247

namespace A291773

/-- `3*a(n-1)-5` -/
def P6422807002163143247.Spec : Prop :=
  ∀ n, P6422807002163143247.a n = A291773 (n + 1)

/-- Found by the tactic `keepers_merged`. -/
theorem P6422807002163143247.correct : P6422807002163143247.Spec := by
  sequence_tactic Tactics.keepers_merged [A291773] [A291773.P6422807002163143247.a, A291773.P2027793909205803490.a] []

end A291773

/-! ## A291773.P7831230263994524073

`3^(n-3)+a(n-1)` with `a(0)=1, a(1)=1, a(2)=3`
-/

namespace A291773.P7831230263994524073
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 3] fun n a =>
  (3 : ℚ) ^ ((n : ℤ) - 3 : ℤ) + a (n - 1)

end

end A291773.P7831230263994524073

namespace A291773

/-- `3^(n-3)+a(n-1)` -/
def P7831230263994524073.Spec : Prop :=
  ∀ n, P7831230263994524073.a n = (A291773 (n + 1) : ℚ)

end A291773

/-! ## A291773.P1427458724946740757

`A302487(n+1)/A141044(n)`
-/

namespace A291773.P1427458724946740757
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A302487 (n + 1) : ℚ) / (A141044 n : ℚ)

end

end A291773.P1427458724946740757

namespace A291773

/-- `A302487(n+1)/A141044(n)` -/
def P1427458724946740757.Spec : Prop :=
  ∀ n, P1427458724946740757.a n = (A291773 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P1427458724946740757.correct : P1427458724946740757.Spec := by
  sequence_tactic Tactics.window7_closers_references [A291773] [A291773.P1427458724946740757.a, A291773.P2027793909205803490.a] [A141044, A141044.P12728264761853196835.a, A302487, A302487.P8084945391401743994.a]

end A291773

/-! ## A291773.P11106153804406727617

`gcd(A169585(n), A302487(n+1))`
-/

namespace A291773.P11106153804406727617
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A169585 n) (A302487 (n + 1))

end

end A291773.P11106153804406727617

namespace A291773

/-- `gcd(A169585(n), A302487(n+1))` -/
def P11106153804406727617.Spec : Prop :=
  ∀ n, (P11106153804406727617.a n : ℤ) = A291773 (n + 1)

end A291773

/-! ## A291773.P7897260421485367613

`A302487(n+1)-A019590(n+1)`
-/

namespace A291773.P7897260421485367613
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302487 (n + 1) - A019590 (n + 1)

end

end A291773.P7897260421485367613

namespace A291773

/-- `A302487(n+1)-A019590(n+1)` -/
def P7897260421485367613.Spec : Prop :=
  ∀ n, P7897260421485367613.a n = A291773 (n + 1)

end A291773

/-! ## A291773.P2036852041918574346

`A115098(n)%A052156(n)+1`
-/

namespace A291773.P2036852041918574346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A115098 n) (A052156 n) + 1

end

end A291773.P2036852041918574346

namespace A291773

/-- `A115098(n)%A052156(n)+1` -/
def P2036852041918574346.Spec : Prop :=
  ∀ n, P2036852041918574346.a n = A291773 (n + 1)

end A291773

/-! ## A291773.P7320719683897073277

`A094388(n)-A120463(A004275(n))`
-/

namespace A291773.P7320719683897073277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094388 n - A120463 (A004275 n).toNat

end

end A291773.P7320719683897073277

namespace A291773

/-- `A094388(n)-A120463(A004275(n))` -/
def P7320719683897073277.Spec : Prop :=
  ∀ n, P7320719683897073277.a n = A291773 (n + 1)

end A291773

/-! ## A291773.P4546308710021957017

`∑[a(n-1)²/a(n-2)]` with `a(0)=1, a(1)=0, a(2)=2, a(3)=1, a(4)=3`
-/

namespace A291773.P4546308710021957017
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 0, 2, 1, 3] fun n f1 =>
  f1 (n - 1) ^ 2 / f1 (n - 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291773.P4546308710021957017

namespace A291773

/-- `∑[a(n-1)²/a(n-2)]` -/
def P4546308710021957017.Spec : Prop :=
  ∀ n, P4546308710021957017.a n = (A291773 (n + 1) : ℚ)

end A291773

/-!
# A291774: Triangle read by rows: chromatic invariant T(n,m) of the complete bipartite graph K_{m,n}.

The programs for A291774, there is no canonical definition to state claims against.
-/

/-! ## A291774.P6071952495922228465

`A371761(A245300(n))`
-/

namespace A291774.P6071952495922228465
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371761 (A245300 n).toNat

end

end A291774.P6071952495922228465

/-!
# A291776: a(n) = prime that is eventually reached when x -> sigma(x)-1 is repeatedly applied to 2^n-1, or -1 if no prime is ever reached.

The programs for A291776, there is no canonical definition to state claims against.
-/

/-! ## A291776.P9031039766363449758

`A039654(2^(n+2)-1)`
-/

namespace A291776.P9031039766363449758
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039654 (2 ^ (n + 2) - 1)

end

end A291776.P9031039766363449758

/-! ## A291776.P14680933170756710658

`A326990(A171496(n))`
-/

namespace A291776.P14680933170756710658
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326990 (A171496 n).toNat

end

end A291776.P14680933170756710658

/-!
# A291777: a(n) = number of steps to reach a prime when x -> sigma(x)-1 is repeatedly applied to 2^n-1, or -1 if no prime is ever reached.

The programs for A291777, there is no canonical definition to state claims against.
-/

/-! ## A291777.P17546738530954247840

`A039655(2^(n+2)-1)`
-/

namespace A291777.P17546738530954247840
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039655 (2 ^ (n + 2) - 1)

end

end A291777.P17546738530954247840

/-! ## A291777.P3354120204760455843

`A127324(A327359(n)+A006958(n+1))`
-/

namespace A291777.P3354120204760455843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127324 (A327359 n + A006958 (n + 1)).toNat

end

end A291777.P3354120204760455843

/-! ## A291777.P93713010378850063

`xor(A007862(A098156(n)), A323169(n+1))`
-/

namespace A291777.P93713010378850063
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A007862 (A098156 n).toNat) (A323169 (n + 1))

end

end A291777.P93713010378850063

/-!
# A291778: a(n) = 2^floor(2*n/3).

The programs for A291778, the canonical program `A291778.P10198138018419453041` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291778 has offset 0).

The definition of A291778 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291778.P10198138018419453041

`2^floor(2*n/3)`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291778

/-- `2^floor(2*n/3)` -/
def P10198138018419453041.Spec : Prop :=
  ∀ n, P10198138018419453041.a n = (A291778 n : ℚ)

end A291778

/-! ## A291778.P9340250495580557524

`ogf((1+x+2x^2)/(1-4x^3))`
-/

namespace A291778.P9340250495580557524
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 1, 2] [1, 0, 0, -4] n

end

end A291778.P9340250495580557524

namespace A291778

/-- `ogf((1+x+2x^2)/(1-4x^3))` -/
def P9340250495580557524.Spec : Prop :=
  ∀ n, P9340250495580557524.a n = A291778 n

end A291778

/-! ## A291778.P10006360809922974029

`2^fp[∑[gcd(2, n)]]`
-/

namespace A291778.P10006360809922974029
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A291778.P10006360809922974029

namespace A291778

/-- `2^fp[∑[gcd(2, n)]]` -/
def P10006360809922974029.Spec : Prop :=
  ∀ n, (P10006360809922974029.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P15438114803819286162

`4*a(n-3)` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A291778.P15438114803819286162
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  4 * a (n - 3)

end

end A291778.P15438114803819286162

namespace A291778

/-- `4*a(n-3)` -/
def P15438114803819286162.Spec : Prop :=
  ∀ n, (P15438114803819286162.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P14037273980604346184

`∏[1+dr(6*n)%2]`
-/

namespace A291778.P14037273980604346184
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.digitalRoot (6 * n : ℤ) % 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A291778.P14037273980604346184

namespace A291778

/-- `∏[1+dr(6*n)%2]` -/
def P14037273980604346184.Spec : Prop :=
  ∀ n, (P14037273980604346184.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P7934382704354941336

`∏[a(n-3)!]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`
-/

namespace A291778.P7934382704354941336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  Nat.factorial (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A291778.P7934382704354941336

namespace A291778

/-- `∏[a(n-3)!]` -/
def P7934382704354941336.Spec : Prop :=
  ∀ n, (P7934382704354941336.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P9089481954592364856

`∏[floor(a(n-3))]` with `a(0)=1, a(1)=1, a(2)=2, a(3)=2`

`floor` is left out, it is the identity on integers.
-/

namespace A291778.P9089481954592364856
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2, 2] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A291778.P9089481954592364856

namespace A291778

/-- `∏[floor(a(n-3))]` -/
def P9089481954592364856.Spec : Prop :=
  ∀ n, (P9089481954592364856.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P8206512694554985700

`floor(2^(n-∑[∑[n]%3]))`
-/

namespace A291778.P8206512694554985700
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) % 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ ((n : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) : ℤ)⌋

end

end A291778.P8206512694554985700

namespace A291778

/-- `floor(2^(n-∑[∑[n]%3]))` -/
def P8206512694554985700.Spec : Prop :=
  ∀ n, P8206512694554985700.a n = A291778 n

end A291778

/-! ## A291778.P17704235041721779336

`2^fp[a(n-2)+3]` with `a(0)=2, a(1)=3`
-/

namespace A291778.P17704235041721779336
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2, 3] fun n f1 =>
  f1 (n - 2) + 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => n < f1 j) 0

end

end A291778.P17704235041721779336

namespace A291778

/-- `2^fp[a(n-2)+3]` -/
def P17704235041721779336.Spec : Prop :=
  ∀ n, (P17704235041721779336.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P3400623440040296544

`2^fp[∑[3-a(n-1)]]` with `a(0)=2`
-/

namespace A291778.P3400623440040296544
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  3 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A291778.P3400623440040296544

namespace A291778

/-- `2^fp[∑[3-a(n-1)]]` -/
def P3400623440040296544.Spec : Prop :=
  ∀ n, (P3400623440040296544.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P9699553868130435405

`a(n-3)/(1/2)²` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A291778.P9699553868130435405
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 3) / ((1 : ℚ) / 2) ^ 2

end

end A291778.P9699553868130435405

namespace A291778

/-- `a(n-3)/(1/2)²` -/
def P9699553868130435405.Spec : Prop :=
  ∀ n, P9699553868130435405.a n = (A291778 n : ℚ)

end A291778

/-! ## A291778.P10595710209129380113

`2^∑[a(n-3)²]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1`
-/

namespace A291778.P10595710209129380113
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 1] fun n f1 =>
  f1 (n - 3) ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291778.P10595710209129380113

namespace A291778

/-- `2^∑[a(n-3)²]` -/
def P10595710209129380113.Spec : Prop :=
  ∀ n, (P10595710209129380113.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P5415447820909049829

`2^∑[floor(a(n-3))]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1`

`floor` is left out, it is the identity on integers.
-/

namespace A291778.P5415447820909049829
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 1] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291778.P5415447820909049829

namespace A291778

/-- `2^∑[floor(a(n-3))]` -/
def P5415447820909049829.Spec : Prop :=
  ∀ n, (P5415447820909049829.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P9050533213959559073

`2^∑[a(n-3)^3]` with `a(0)=0, a(1)=0, a(2)=1, a(3)=1`
-/

namespace A291778.P9050533213959559073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 1, 1] fun n f1 =>
  f1 (n - 3) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291778.P9050533213959559073

namespace A291778

/-- `2^∑[a(n-3)^3]` -/
def P9050533213959559073.Spec : Prop :=
  ∀ n, (P9050533213959559073.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P11055015718695212406

`2^(n-1-val(a(n-1), 4))` with `a(0)=1`
-/

namespace A291778.P11055015718695212406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (2 : ℚ) ^ ((n : ℤ) - 1 - (SequenceMachineLib.valuation (SequenceMachineLib.roundAway (a (n - 1))).toNat 4 : ℤ) : ℤ)

end

end A291778.P11055015718695212406

namespace A291778

/-- `2^(n-1-val(a(n-1), 4))` -/
def P11055015718695212406.Spec : Prop :=
  ∀ n, P11055015718695212406.a n = (A291778 n : ℚ)

end A291778

/-! ## A291778.P3022649834542308677

`∏[(lcm(2*n+1, n-1)%3)!]`
-/

namespace A291778.P3022649834542308677
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial (Int.lcm (2 * n + 1 : ℤ) ((n : ℤ) - 1) % 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A291778.P3022649834542308677

namespace A291778

/-- `∏[(lcm(2*n+1, n-1)%3)!]` -/
def P3022649834542308677.Spec : Prop :=
  ∀ n, (P3022649834542308677.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P7571652230971224199

`a(n-3)+lcm(3, a(n-3))` with `a(0)=1, a(1)=1, a(2)=2`
-/

namespace A291778.P7571652230971224199
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1, 2] fun n a =>
  a (n - 3) + Nat.lcm 3 (a (n - 3))

end

end A291778.P7571652230971224199

namespace A291778

/-- `a(n-3)+lcm(3, a(n-3))` -/
def P7571652230971224199.Spec : Prop :=
  ∀ n, (P7571652230971224199.a n : ℤ) = A291778 n

end A291778

/-! ## A291778.P14100448660495657656

`∑[abs(A117902(n))]`
-/

namespace A291778.P14100448660495657656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A117902 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291778.P14100448660495657656

namespace A291778

/-- `∑[abs(A117902(n))]` -/
def P14100448660495657656.Spec : Prop :=
  ∀ n, P14100448660495657656.a n = A291778 n

end A291778

/-! ## A291778.P13769450397800185840

`A173862(Δ[n²])`
-/

namespace A291778.P13769450397800185840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A173862 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A291778.P13769450397800185840

namespace A291778

/-- `A173862(Δ[n²])` -/
def P13769450397800185840.Spec : Prop :=
  ∀ n, P13769450397800185840.a n = A291778 n

end A291778

/-! ## A291778.P13071861440636593095

`∏[runs[A310648(n+2)]]`
-/

namespace A291778.P13071861440636593095
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A310648 (n + 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A291778.P13071861440636593095

namespace A291778

/-- `∏[runs[A310648(n+2)]]` -/
def P13071861440636593095.Spec : Prop :=
  ∀ n, (P13071861440636593095.a n : ℤ) = A291778 n

end A291778

/-!
# A291779: a(n) = 2^n - 2^floor(2n/3).

The programs for A291779, the canonical program `A291779.P1766320799201324658` is in `Seq.B000.C044`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291779 has offset 0).

The definition of A291779 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291779.P1766320799201324658

`2^n-2^floor(2*n/3)`

The canonical program, it is in `Seq.B000.C044`.
-/

namespace A291779

/-- `2^n-2^floor(2*n/3)` -/
def P1766320799201324658.Spec : Prop :=
  ∀ n, P1766320799201324658.a n = (A291779 n : ℚ)

end A291779

/-! ## A291779.P6975578440395372664

`ogf(x/(1-2x-4x^3+8x^4))`
-/

namespace A291779.P6975578440395372664
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1] [1, -2, 0, -4, 8] n

end

end A291779.P6975578440395372664

namespace A291779

/-- `ogf(x/(1-2x-4x^3+8x^4))` -/
def P6975578440395372664.Spec : Prop :=
  ∀ n, P6975578440395372664.a n = A291779 n

end A291779

/-! ## A291779.P10705412292929106134

`4*or(a(n-2), a(n-3))` with `a(0)=0, a(1)=1, a(2)=2`
-/

namespace A291779.P10705412292929106134
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [0, 1, 2] fun n a =>
  4 * Nat.lor (a (n - 2)) (a (n - 3))

end

end A291779.P10705412292929106134

namespace A291779

/-- `4*or(a(n-2), a(n-3))` -/
def P10705412292929106134.Spec : Prop :=
  ∀ n, (P10705412292929106134.a n : ℤ) = A291779 n

end A291779

/-! ## A291779.P16215346702821357722

`lcm(A060549(n+1), A291778(n))`
-/

namespace A291779.P16215346702821357722
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A060549 (n + 1)) (A291778 n)

end

end A291779.P16215346702821357722

namespace A291779

/-- `lcm(A060549(n+1), A291778(n))` -/
def P16215346702821357722.Spec : Prop :=
  ∀ n, (P16215346702821357722.a n : ℤ) = A291779 n

end A291779

/-! ## A291779.P1608736181871668682

`∑[A011782(n)-abs(A117902(n))]`
-/

namespace A291779.P1608736181871668682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011782 n - |A117902 n|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291779.P1608736181871668682

namespace A291779

/-- `∑[A011782(n)-abs(A117902(n))]` -/
def P1608736181871668682.Spec : Prop :=
  ∀ n, P1608736181871668682.a n = A291779 n

end A291779

/-! ## A291779.P14764829272285927263

`A060549(n+1)*A158780(n+1)`
-/

namespace A291779.P14764829272285927263
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060549 (n + 1) * A158780 (n + 1)

end

end A291779.P14764829272285927263

namespace A291779

/-- `A060549(n+1)*A158780(n+1)` -/
def P14764829272285927263.Spec : Prop :=
  ∀ n, P14764829272285927263.a n = A291779 n

end A291779

/-! ## A291779.P8354337467892831351

`A060547(n+1)*A060550(2*(n+1))`
-/

namespace A291779.P8354337467892831351
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060547 (n + 1) * A060550 (2 * (n + 1))

end

end A291779.P8354337467892831351

namespace A291779

/-- `A060547(n+1)*A060550(2*(n+1))` -/
def P8354337467892831351.Spec : Prop :=
  ∀ n, P8354337467892831351.a n = A291779 n

end A291779

/-!
# A291780: Consider the Watanabe tag system defined in A291067; a(n) = number of binary words of length n which terminate at the empty word.

The programs for A291780, there is no canonical definition to state claims against.
-/

/-! ## A291780.P16019331567873412464

`2^(n+1)-A291781(n+1)`
-/

namespace A291780.P16019331567873412464
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A291781 (n + 1)

end

end A291780.P16019331567873412464

/-! ## A291780.P7501980749576602516

`A048578(n)-(A291781(n+1)+1)`
-/

namespace A291780.P7501980749576602516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048578 n - (A291781 (n + 1) + 1)

end

end A291780.P7501980749576602516

/-! ## A291780.P2522980378991542467

`A126646(n)+1-A291781(n+1)`
-/

namespace A291780.P2522980378991542467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126646 n + (1 - A291781 (n + 1))

end

end A291780.P2522980378991542467

/-! ## A291780.P5602203627291398059

`A291778(n+1)+A291779(n+1)-A291781(n+1)`
-/

namespace A291780.P5602203627291398059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291778 (n + 1) + (A291779 (n + 1) - A291781 (n + 1))

end

end A291780.P5602203627291398059

/-! ## A291780.P17299839101843780842

`A289670(n+1)+A289671(n+1)-A291781(n+1)`
-/

namespace A291780.P17299839101843780842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289670 (n + 1) + (A289671 (n + 1) - A291781 (n + 1))

end

end A291780.P17299839101843780842

/-!
# A291781: Consider the Watanabe tag system defined in A291067; a(n) = number of binary words of length n which terminate in a cycle.

The programs for A291781, there is no canonical definition to state claims against.
-/

/-! ## A291781.P1558718852403252292

`2^(n+1)-A291780(n+1)`
-/

namespace A291781.P1558718852403252292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A291780 (n + 1)

end

end A291781.P1558718852403252292

/-! ## A291781.P12590008245439984321

`and(-A291780(1+n), A126646(n))`
-/

namespace A291781.P12590008245439984321
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A291780 (1 + n)) (A126646 n)

end

end A291781.P12590008245439984321

/-! ## A291781.P5682443452136336093

`and(-A291780(n+1), A052955(2*n))`
-/

namespace A291781.P5682443452136336093
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-A291780 (n + 1)) (A052955 (2 * n))

end

end A291781.P5682443452136336093

/-! ## A291781.P6612674844027397115

`A000079(n)+A000079(n)-A291780(n+1)`
-/

namespace A291781.P6612674844027397115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n + (A000079 n - A291780 (n + 1))

end

end A291781.P6612674844027397115

/-! ## A291781.P13558155071223734914

`A291778(n+1)+A291779(n+1)-A291780(n+1)`
-/

namespace A291781.P13558155071223734914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291778 (n + 1) + (A291779 (n + 1) - A291780 (n + 1))

end

end A291781.P13558155071223734914

/-!
# A291782: Let f_k(n) be the result of applying phi (the Euler totient function A000010) k times to n; a(n) = n*Product_{k=1..oo} f_k(n).

The programs for A291782, the canonical program `A291782.P13217686668389589060` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291782 has offset 1).

The definition of A291782 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A291782.P13217686668389589060

`(n+1)*A092694(n+1)`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A291782

/-- `(n+1)*A092694(n+1)` -/
def P13217686668389589060.Spec : Prop :=
  ∀ n, P13217686668389589060.a n = A291782 (n + 1)

theorem P13217686668389589060.correct : P13217686668389589060.Spec := by
  intro n
  simp only [A291782, Nat.add_sub_cancel]

end A291782

/-! ## A291782.P16777764619319435313

`(n+1)*a((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-1)` with `a(0)=1`
-/

namespace A291782.P16777764619319435313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (SequenceMachineLib.roundAway ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) - 1)).toNat

end

end A291782.P16777764619319435313

namespace A291782

/-- `(n+1)*a((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]-1)` -/
def P16777764619319435313.Spec : Prop :=
  ∀ n, (P16777764619319435313.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P2209162188239134289

`(1+n)*a(A109606(n+1))` with `a(0)=1`
-/

namespace A291782.P2209162188239134289
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + n) * a (A109606 (n + 1)).toNat

end

end A291782.P2209162188239134289

namespace A291782

/-- `(1+n)*a(A109606(n+1))` -/
def P2209162188239134289.Spec : Prop :=
  ∀ n, (P2209162188239134289.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P4606598946783310708

`(1+n)*a(Δ[A002088(n)]-1)` with `a(0)=1`
-/

namespace A291782.P4606598946783310708
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + n) * a (f1 (n + 1) - f1 n - 1).toNat

end

end A291782.P4606598946783310708

namespace A291782

/-- `(1+n)*a(Δ[A002088(n)]-1)` -/
def P4606598946783310708.Spec : Prop :=
  ∀ n, (P4606598946783310708.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P998966237790228732

`(1+n)*a(Δ[A005728(n)]-1)` with `a(0)=1`
-/

namespace A291782.P998966237790228732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (1 + n) * a (f1 (n + 1) - f1 n - 1).toNat

end

end A291782.P998966237790228732

namespace A291782

/-- `(1+n)*a(Δ[A005728(n)]-1)` -/
def P998966237790228732.Spec : Prop :=
  ∀ n, (P998966237790228732.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P15462098157374736002

`(n+1)*a(A000010(n+1)-1)` with `a(0)=1`
-/

namespace A291782.P15462098157374736002
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (A000010 (n + 1) - 1).toNat

end

end A291782.P15462098157374736002

namespace A291782

/-- `(n+1)*a(A000010(n+1)-1)` -/
def P15462098157374736002.Spec : Prop :=
  ∀ n, (P15462098157374736002.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P6384503701085216287

`(n+1)*a(A039649(n+1)-2)` with `a(0)=1`
-/

namespace A291782.P6384503701085216287
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (A039649 (n + 1) - 2).toNat

end

end A291782.P6384503701085216287

namespace A291782

/-- `(n+1)*a(A039649(n+1)-2)` -/
def P6384503701085216287.Spec : Prop :=
  ∀ n, (P6384503701085216287.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P14526806991339257444

`(n+1)*a(n-A051953(n+1))` with `a(0)=1`
-/

namespace A291782.P14526806991339257444
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a ((n : ℤ) - A051953 (n + 1)).toNat

end

end A291782.P14526806991339257444

namespace A291782

/-- `(n+1)*a(n-A051953(n+1))` -/
def P14526806991339257444.Spec : Prop :=
  ∀ n, (P14526806991339257444.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P13915710591385096351

`(n+1)*a(A046073(n+1)*A060594(n+1)-1)` with `a(0)=1`
-/

namespace A291782.P13915710591385096351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (A046073 (n + 1) * A060594 (n + 1) - 1).toNat

end

end A291782.P13915710591385096351

namespace A291782

/-- `(n+1)*a(A046073(n+1)*A060594(n+1)-1)` -/
def P13915710591385096351.Spec : Prop :=
  ∀ n, (P13915710591385096351.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P17168643085474371105

`(n+1)*a(A049633(n)-A049632(n)-1)` with `a(0)=1`
-/

namespace A291782.P17168643085474371105
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (A049633 n - A049632 n - 1).toNat

end

end A291782.P17168643085474371105

namespace A291782

/-- `(n+1)*a(A049633(n)-A049632(n)-1)` -/
def P17168643085474371105.Spec : Prop :=
  ∀ n, (P17168643085474371105.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P14216149407345911772

`(n+1)*a(Δ[eq[1, A038566(n+1)]]-1)` with `a(0)=1`
-/

namespace A291782.P14216149407345911772
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038566 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a ((f1 (n + 1) : ℤ) - (f1 n : ℤ) - 1).toNat

end

end A291782.P14216149407345911772

namespace A291782

/-- `(n+1)*a(Δ[eq[1, A038566(n+1)]]-1)` -/
def P14216149407345911772.Spec : Prop :=
  ∀ n, (P14216149407345911772.a n : ℤ) = A291782 (n + 1)

end A291782

/-! ## A291782.P14897340246744786248

`(n+1)*a(floor(log2(A243305(n+1)))-1)` with `a(0)=1`
-/

namespace A291782.P14897340246744786248
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (n + 1) * a (Nat.log 2 (A243305 (n + 1)).toNat - 1)

end

end A291782.P14897340246744786248

namespace A291782

/-- `(n+1)*a(floor(log2(A243305(n+1)))-1)` -/
def P14897340246744786248.Spec : Prop :=
  ∀ n, (P14897340246744786248.a n : ℤ) = A291782 (n + 1)

end A291782

/-!
# A291783: Partial sums of A064415(k)^2.

The programs for A291783, the canonical program `A291783.P2620275129633692908` is in `Seq.B005.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291783 has offset 1).

The definition of A291783 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291783.P367568057302168092

`∑[A064415(1+n)²]`
-/

namespace A291783.P367568057302168092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064415 (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P367568057302168092

namespace A291783

/-- `∑[A064415(1+n)²]` -/
def P367568057302168092.Spec : Prop :=
  ∀ n, P367568057302168092.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P12796710341954803529

`∑[A064415(n+1)^2]`
-/

namespace A291783.P12796710341954803529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064415 (n + 1) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P12796710341954803529

namespace A291783

/-- `∑[A064415(n+1)^2]` -/
def P12796710341954803529.Spec : Prop :=
  ∀ n, P12796710341954803529.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P14294827604596008853

`∑[∑[A334195(1+n)]²]`
-/

namespace A291783.P14294827604596008853
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334195 (1 + n)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f2 j) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P14294827604596008853

namespace A291783

/-- `∑[∑[A334195(1+n)]²]` -/
def P14294827604596008853.Spec : Prop :=
  ∀ n, P14294827604596008853.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P5619004160907055015

`∑[A054725(1+n)²]-1`
-/

namespace A291783.P5619004160907055015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054725 (1 + n) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A291783.P5619004160907055015

namespace A291783

/-- `∑[A054725(1+n)²]-1` -/
def P5619004160907055015.Spec : Prop :=
  ∀ n, P5619004160907055015.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P17276035115458603761

`∑[val(A309243(n+1), 2)²]`
-/

namespace A291783.P17276035115458603761
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (A309243 (n + 1)).toNat 2 ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P17276035115458603761

namespace A291783

/-- `∑[val(A309243(n+1), 2)²]` -/
def P17276035115458603761.Spec : Prop :=
  ∀ n, (P17276035115458603761.a n : ℤ) = A291783 (n + 1)

end A291783

/-! ## A291783.P2620275129633692908

`∑[A003434(Δ[A049690(n)])²]`

The canonical program, it is in `Seq.B005.C002`.
-/

namespace A291783

/-- `∑[A003434(Δ[A049690(n)])²]` -/
def P2620275129633692908.Spec : Prop :=
  ∀ n, P2620275129633692908.a n = A291783 (n + 1)

theorem P2620275129633692908.correct : P2620275129633692908.Spec := by
  intro n
  simp only [A291783, Nat.add_sub_cancel]

end A291783

/-! ## A291783.P10884824998719377002

`∑[A003434(A062570(n+1))²]`
-/

namespace A291783.P10884824998719377002
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003434 (A062570 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P10884824998719377002

namespace A291783

/-- `∑[A003434(A062570(n+1))²]` -/
def P10884824998719377002.Spec : Prop :=
  ∀ n, P10884824998719377002.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P17911577780158767000

`∑[A003434(A108514(n+1))²]`
-/

namespace A291783.P17911577780158767000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003434 (A108514 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P17911577780158767000

namespace A291783

/-- `∑[A003434(A108514(n+1))²]` -/
def P17911577780158767000.Spec : Prop :=
  ∀ n, P17911577780158767000.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P11759148010187360033

`∑[A003434(A333787(n+1))²]`
-/

namespace A291783.P11759148010187360033
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003434 (A333787 (n + 1)).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P11759148010187360033

namespace A291783

/-- `∑[A003434(A333787(n+1))²]` -/
def P11759148010187360033.Spec : Prop :=
  ∀ n, P11759148010187360033.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P6675480765937802304

`∑[A003434(A000010(2*(n+1)))²]`
-/

namespace A291783.P6675480765937802304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003434 (A000010 (2 * (n + 1))).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P6675480765937802304

namespace A291783

/-- `∑[A003434(A000010(2*(n+1)))²]` -/
def P6675480765937802304.Spec : Prop :=
  ∀ n, P6675480765937802304.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P12234245482552445905

`∑[A032358(2*(n+1))²]`
-/

namespace A291783.P12234245482552445905
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032358 (2 * (n + 1)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P12234245482552445905

namespace A291783

/-- `∑[A032358(2*(n+1))²]` -/
def P12234245482552445905.Spec : Prop :=
  ∀ n, P12234245482552445905.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P501944096211557789

`∑[(1-A003434(2*(n+1)))²]`
-/

namespace A291783.P501944096211557789
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A003434 (2 * (n + 1))) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P501944096211557789

namespace A291783

/-- `∑[(1-A003434(2*(n+1)))²]` -/
def P501944096211557789.Spec : Prop :=
  ∀ n, P501944096211557789.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P15222146927404353315

`∑[(2-A049108(2*(n+1)))²]`
-/

namespace A291783.P15222146927404353315
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A049108 (2 * (n + 1))) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P15222146927404353315

namespace A291783

/-- `∑[(2-A049108(2*(n+1)))²]` -/
def P15222146927404353315.Spec : Prop :=
  ∀ n, P15222146927404353315.a n = A291783 (n + 1)

end A291783

/-! ## A291783.P11070045762218338609

`∑[A023443(A003434(2*(n+1)))²]`
-/

namespace A291783.P11070045762218338609
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A003434 (2 * (n + 1))).toNat ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A291783.P11070045762218338609

namespace A291783

/-- `∑[A023443(A003434(2*(n+1)))²]` -/
def P11070045762218338609.Spec : Prop :=
  ∀ n, P11070045762218338609.a n = A291783 (n + 1)

end A291783

/-!
# A291784: a(n) = (psi(n) + phi(n))/2.

The programs for A291784, the canonical program `A291784.P5477271466791787721` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A291784 has offset 1).

The definition of A291784 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A291784.P5477271466791787721

`∑{d}[n+1, #*A353629((n+1)/#)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A291784

/-- `∑{d}[n+1, #*A353629((n+1)/#)]` -/
def P5477271466791787721.Spec : Prop :=
  ∀ n, P5477271466791787721.a n = A291784 (n + 1)

theorem P5477271466791787721.correct : P5477271466791787721.Spec := by
  intro n
  simp only [A291784, Nat.add_sub_cancel]

end A291784

/-! ## A291784.P5803212816607578528

`(A000010(n+1)+∑{d}[∏{p}[n+1, #], (n+1)/#])/2`
-/

namespace A291784.P5803212816607578528
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), p

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A000010 (n + 1) : ℚ) + ∑ d ∈ Nat.divisors (f1 n), (n + 1 : ℚ) / (d : ℚ)) / 2

end

end A291784.P5803212816607578528

namespace A291784

/-- `(A000010(n+1)+∑{d}[∏{p}[n+1, #], (n+1)/#])/2` -/
def P5803212816607578528.Spec : Prop :=
  ∀ n, P5803212816607578528.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P2263712393028413134

`(A001615(n+1)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])/2`
-/

namespace A291784.P2263712393028413134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A001615 (n + 1) : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ)) / 2

end

end A291784.P2263712393028413134

namespace A291784

/-- `(A001615(n+1)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])/2` -/
def P2263712393028413134.Spec : Prop :=
  ∀ n, P2263712393028413134.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P12381167118690291595

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #+1]+A039649(n+1)-1)/2`
-/

namespace A291784.P12381167118690291595
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℚ) + (A039649 (n + 1) - 1 : ℚ)) / 2

end

end A291784.P12381167118690291595

namespace A291784

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #+1]+A039649(n+1)-1)/2` -/
def P12381167118690291595.Spec : Prop :=
  ∀ n, P12381167118690291595.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P3177374162570453651

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #+1]+A121048(n+1)-(n+1))/2`
-/

namespace A291784.P3177374162570453651
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℚ) + (A121048 (n + 1) - (n + 1 : ℤ) : ℚ)) / 2

end

end A291784.P3177374162570453651

namespace A291784

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #+1]+A121048(n+1)-(n+1))/2` -/
def P3177374162570453651.Spec : Prop :=
  ∀ n, P3177374162570453651.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P14259360026751140726

`(A002618(n+1)/(n+1)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #+1])/2`
-/

namespace A291784.P14259360026751140726
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((A002618 (n + 1) : ℚ) / (n + 1 : ℚ) + (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), (p + 1) : ℕ) : ℚ)) / 2

end

end A291784.P14259360026751140726

namespace A291784

/-- `(A002618(n+1)/(n+1)+(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #+1])/2` -/
def P14259360026751140726.Spec : Prop :=
  ∀ n, P14259360026751140726.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P6128387973786867053

`((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+A000082(n+1)/(n+1))/2`
-/

namespace A291784.P6128387973786867053
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ) + (A000082 (n + 1) : ℚ) / (n + 1 : ℚ)) / 2

end

end A291784.P6128387973786867053

namespace A291784

/-- `((n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1]+A000082(n+1)/(n+1))/2` -/
def P6128387973786867053.Spec : Prop :=
  ∀ n, P6128387973786867053.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P527223812878656157

`A318320(n+1)+Δ[A005728(n)]`
-/

namespace A291784.P527223812878656157
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005728 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318320 (n + 1) + (f1 (n + 1) - f1 n)

end

end A291784.P527223812878656157

namespace A291784

/-- `A318320(n+1)+Δ[A005728(n)]` -/
def P527223812878656157.Spec : Prop :=
  ∀ n, P527223812878656157.a n = A291784 (n + 1)

end A291784

/-! ## A291784.P276289914609029006

`A000010(n+1)+A318320(n+1)`
-/

namespace A291784.P276289914609029006
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (n + 1) + A318320 (n + 1)

end

end A291784.P276289914609029006

namespace A291784

/-- `A000010(n+1)+A318320(n+1)` -/
def P276289914609029006.Spec : Prop :=
  ∀ n, P276289914609029006.a n = A291784 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P276289914609029006.correct : P276289914609029006.Spec := by
  intro n
  simp only [A291784, Nat.add_sub_cancel, A291784.P276289914609029006.a, A291784.P5477271466791787721.f1, A291784.P5477271466791787721.a, A000010, A000010.P4673923239450215316.a, A318320, A318320.P3093360369618625706.a, A353629, A353629.P4050321300049934292.a, A003557, A003557.P6364735403900941810.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A173557, A173557.P308518469657070908.f1, A173557.P308518469657070908.a, A252233, A252233.P13324621536471140803.a, A007947, A007947.P6860725317735988916.f1, A007947.P6860725317735988916.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A291784

/-! ## A291784.P12941212716288298563

`A318441(1+n)+A318325(n+1)`
-/

namespace A291784.P12941212716288298563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318441 (1 + n) + A318325 (n + 1)

end

end A291784.P12941212716288298563

namespace A291784

/-- `A318441(1+n)+A318325(n+1)` -/
def P12941212716288298563.Spec : Prop :=
  ∀ n, P12941212716288298563.a n = A291784 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12941212716288298563.correct : P12941212716288298563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A291784] [A291784.P12941212716288298563.a, A291784.P5477271466791787721.f1, A291784.P5477271466791787721.a] [A318325, A318325.P6590032439412958240.f1, A318325.P6590032439412958240.a, A318441, A318441.P17763329033337270691.a, A353629, A353629.P4050321300049934292.a, A008966, A008966.P18444031257857153223.f1, A008966.P18444031257857153223.a, A057427, A057427.P17645173493419391152.a, A252233, A252233.P13324621536471140803.a, A008683, A008683.P10736294816071761024.f1, A008683.P10736294816071761024.a]

end A291784

/-! ## A291784.P17175069500172301592

`A001615(n+1)-A318320(n+1)`
-/

namespace A291784.P17175069500172301592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001615 (n + 1) - A318320 (n + 1)

end

end A291784.P17175069500172301592

namespace A291784

/-- `A001615(n+1)-A318320(n+1)` -/
def P17175069500172301592.Spec : Prop :=
  ∀ n, P17175069500172301592.a n = A291784 (n + 1)

end A291784

/-! ## A291784.P4689878400273646947

`(A001615(n+1)+Δ[A002088(n)])/2`
-/

namespace A291784.P4689878400273646947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002088 n

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001615 (n + 1) + (f1 (n + 1) - f1 n) : ℚ) / 2

end

end A291784.P4689878400273646947

namespace A291784

/-- `(A001615(n+1)+Δ[A002088(n)])/2` -/
def P4689878400273646947.Spec : Prop :=
  ∀ n, P4689878400273646947.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P10798380985178872349

`(A001615(n+1)+A000010(n+1))/2`
-/

namespace A291784.P10798380985178872349
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001615 (n + 1) + A000010 (n + 1) : ℚ) / 2

end

end A291784.P10798380985178872349

namespace A291784

/-- `(A001615(n+1)+A000010(n+1))/2` -/
def P10798380985178872349.Spec : Prop :=
  ∀ n, P10798380985178872349.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P14071006978756248191

`A000010(n+1)+A292786(n+1)/2`
-/

namespace A291784.P14071006978756248191
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000010 (n + 1) : ℚ) + (A292786 (n + 1) : ℚ) / 2

end

end A291784.P14071006978756248191

namespace A291784

/-- `A000010(n+1)+A292786(n+1)/2` -/
def P14071006978756248191.Spec : Prop :=
  ∀ n, P14071006978756248191.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P14341289216587959203

`A001615(n+1)-A292786(n+1)/2`
-/

namespace A291784.P14341289216587959203
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001615 (n + 1) : ℚ) - (A292786 (n + 1) : ℚ) / 2

end

end A291784.P14341289216587959203

namespace A291784

/-- `A001615(n+1)-A292786(n+1)/2` -/
def P14341289216587959203.Spec : Prop :=
  ∀ n, P14341289216587959203.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P16616339371956595537

`(A001615(n+1)+A039649(n+1)-1)/2`
-/

namespace A291784.P16616339371956595537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001615 (n + 1) + (A039649 (n + 1) - 1) : ℚ) / 2

end

end A291784.P16616339371956595537

namespace A291784

/-- `(A001615(n+1)+A039649(n+1)-1)/2` -/
def P16616339371956595537.Spec : Prop :=
  ∀ n, P16616339371956595537.a n = (A291784 (n + 1) : ℚ)

end A291784

/-! ## A291784.P17045127698155422591

`∑{d}[n+1, A000010(#)*A007875((n+1)/#)]`
-/

namespace A291784.P17045127698155422591
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A007875 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A291784.P17045127698155422591

namespace A291784

/-- `∑{d}[n+1, A000010(#)*A007875((n+1)/#)]` -/
def P17045127698155422591.Spec : Prop :=
  ∀ n, P17045127698155422591.a n = A291784 (n + 1)

end A291784

/-! ## A291784.P4651668213361985663

`∑{d}[n+1, A007431(#)*A018892((n+1)/#)]`
-/

namespace A291784.P4651668213361985663
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A007431 d * A018892 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A291784.P4651668213361985663

namespace A291784

/-- `∑{d}[n+1, A007431(#)*A018892((n+1)/#)]` -/
def P4651668213361985663.Spec : Prop :=
  ∀ n, P4651668213361985663.a n = A291784 (n + 1)

end A291784

/-! ## A291784.P12024698292868884054

`∑{d}[n+1, A063659(#)*A065043((n+1)/#)]`
-/

namespace A291784.P12024698292868884054
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A063659 d * A065043 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A291784.P12024698292868884054

namespace A291784

/-- `∑{d}[n+1, A063659(#)*A065043((n+1)/#)]` -/
def P12024698292868884054.Spec : Prop :=
  ∀ n, P12024698292868884054.a n = A291784 (n + 1)

end A291784

/-! ## A291784.P18155362276280350577

`∑{d}[n+1, A038548(#)*A130107((n+1)/#)]`
-/

namespace A291784.P18155362276280350577
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A038548 d * A130107 (SequenceMachineLib.roundAway ((n + 1 : ℚ) / (d : ℚ))).toNat

end

end A291784.P18155362276280350577

namespace A291784

/-- `∑{d}[n+1, A038548(#)*A130107((n+1)/#)]` -/
def P18155362276280350577.Spec : Prop :=
  ∀ n, P18155362276280350577.a n = A291784 (n + 1)

end A291784

/-!
# A291785: Iterate the map A291784: k -> (psi(k)+phi(k))/2, starting with n, until a power of a prime (A000961) is reached, or -1 if that never happens.

The programs for A291785, there is no canonical definition to state claims against.
-/

/-! ## A291785.P12882288671816825809

`A000015(A306369(n+1))%A102454(3*n+5)`
-/

namespace A291785.P12882288671816825809
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000015 (A306369 (n + 1)).toNat) (A102454 (3 * n + 5))

end

end A291785.P12882288671816825809

/-! ## A291785.P10846175376701120991

`A000015(A291786(A000961(n+9))+A291784(n+1))`
-/

namespace A291785.P10846175376701120991
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000015 (A291786 (A000961 (n + 9)).toNat + A291784 (n + 1)).toNat

end

end A291785.P10846175376701120991

/-! ## A291785.P10993368564962661398

`A291934(A291784(n+1))%A290447(A291787(n))`
-/

namespace A291785.P10993368564962661398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291934 (A291784 (n + 1)).toNat) (A290447 (A291787 n).toNat)

end

end A291785.P10993368564962661398

/-! ## A291785.P14394785473946478646

`A291934(A000005(2^n))`
-/

namespace A291785.P14394785473946478646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291934 (A000005 (2 ^ n)).toNat

end

end A291785.P14394785473946478646

/-! ## A291785.P15329757897414173047

`A291934(n+1)%A128344(n+1)`
-/

namespace A291785.P15329757897414173047
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A291934 (n + 1)) (A128344 (n + 1))

end

end A291785.P15329757897414173047

/-!
# A291786: a(n) = number of iterations of k -> (psi(k)+phi(k))/2 (A291784) needed to reach a prime or a power of a prime or 1, or -1 if that doesn't happen.

The programs for A291786, there is no canonical definition to state claims against.
-/

/-! ## A291786.P3667860753478611404

`A035232(A042965(n+1)^A281116(n+1))`
-/

namespace A291786.P3667860753478611404
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035232 (SequenceMachineLib.roundAway ((A042965 (n + 1) : ℚ) ^ (A281116 (n + 1) : ℤ))).toNat

end

end A291786.P3667860753478611404

/-! ## A291786.P380390069493355641

`A000961(n+1)%A092791(A254578(n+1))`
-/

namespace A291786.P380390069493355641
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000961 (n + 1)) (A092791 (A254578 (n + 1)).toNat)

end

end A291786.P380390069493355641

/-! ## A291786.P10431263890954318722

`(C(A380803(n)-n, 2)-n)%A377071(n+1)`
-/

namespace A291786.P10431263890954318722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod ((Nat.choose (A380803 n - (n : ℤ)).toNat 2 : ℤ) - (n : ℤ)) (A377071 (n + 1))

end

end A291786.P10431263890954318722

/-! ## A291786.P11540478584670044973

`A001221(A344314(n+1)^A243055(n+1))`
-/

namespace A291786.P11540478584670044973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (SequenceMachineLib.roundAway ((A344314 (n + 1) : ℚ) ^ (A243055 (n + 1) : ℤ))).toNat

end

end A291786.P11540478584670044973

/-! ## A291786.P9434593412430550554

`A293429(A293460(n)^A205117(n+1))`
-/

namespace A291786.P9434593412430550554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293429 (SequenceMachineLib.roundAway ((A293460 n : ℚ) ^ (A205117 (n + 1) : ℤ))).toNat

end

end A291786.P9434593412430550554

/-!
# A291787: Trajectory of 45 under repeated application of the map k -> A291784(k).

The programs for A291787, there is no canonical definition to state claims against.
-/

/-! ## A291787.P524783782658330084

`A291784(a(n-1))` with `a(0)=45`
-/

namespace A291787.P524783782658330084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [45] fun n a =>
  A291784 (a (n - 1)).toNat

end

end A291787.P524783782658330084

/-!
# A291788: Numbers n whose trajectory under the map k -> (psi(k)+phi(k))/2 (A291784) grows without limit.

The programs for A291788, there is no canonical definition to state claims against.
-/

/-! ## A291788.P11084103772329675845

`lt[A291785(n+1), 0]+1`
-/

namespace A291788.P11084103772329675845
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291785 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A291788.P11084103772329675845

/-! ## A291788.P13395694330646710840

`lt[A291786(n+1), 0]+1`
-/

namespace A291788.P13395694330646710840
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291786 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1

end

end A291788.P13395694330646710840

/-! ## A291788.P11298022781917658636

`lt[A291785(A028310(n)), 0]`
-/

namespace A291788.P11298022781917658636
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291785 (A028310 n).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A291788.P11298022781917658636

/-! ## A291788.P18083339735456413646

`lt[A291785(A233583(n+1)), 1]`
-/

namespace A291788.P18083339735456413646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291785 (A233583 (n + 1)).toNat

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n

end

end A291788.P18083339735456413646

/-! ## A291788.P11194202114097805815

`eq[0, A254667(A291785(n+1)+1)]+1`
-/

namespace A291788.P11194202114097805815
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254667 (A291785 (n + 1) + 1).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291788.P11194202114097805815

/-!
# A291790: Numbers whose trajectory under iteration of the map k -> (sigma(k)+phi(k))/2 consists only of integers and is unbounded.

The programs for A291790, there is no canonical definition to state claims against.
-/

/-! ## A291790.P490173261396886847

`lt[A002265(n), A291914(A028310(n))]`
-/

namespace A291790.P490173261396886847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002265 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A291790.P490173261396886847

/-! ## A291790.P12029650462404950045

`lt[A123108(n), A291914(A028310(n))]`
-/

namespace A291790.P12029650462404950045
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A291790.P12029650462404950045

/-!
# A291791: Numbers n whose trajectory under the iteration of k -> (sigma(k)+phi(k))/2 reaches a fraction.

The programs for A291791, there is no canonical definition to state claims against.
-/

/-! ## A291791.P2277281810063594416

`lt[-1, A291914(n+2)]+2`
-/

namespace A291791.P2277281810063594416
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (n + 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 2

end

end A291791.P2277281810063594416

/-! ## A291791.P5517902288034653725

`lt[1, or(n, A291914(n+1))]+1`
-/

namespace A291791.P5517902288034653725
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (A291914 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A291791.P5517902288034653725

/-! ## A291791.P8600707479309825982

`lt[-1, A291914(A233583(n+1))]`
-/

namespace A291791.P8600707479309825982
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A291791.P8600707479309825982

/-! ## A291791.P8089985391364035952

`lt[1, A291914(A233583(1+n))+2]`
-/

namespace A291791.P8089985391364035952
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (A233583 (1 + n)).toNat + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n

end

end A291791.P8089985391364035952

/-! ## A291791.P5093378254339164396

`∪[A290001(n+1), A371013(n+1)]`
-/

namespace A291791.P5093378254339164396
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371013 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A291791.P5093378254339164396

/-! ## A291791.P16517159670476500112

`∪[A290001(n+1), A028982(n+3)]`
-/

namespace A291791.P16517159670476500112
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290001 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028982 (n + 3)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A291791.P16517159670476500112

/-! ## A291791.P3978153816323153440

`A020725(lt[A057428(n), A291914(n+1)])`
-/

namespace A291791.P3978153816323153440
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291791.P3978153816323153440

/-! ## A291791.P7162712190213499549

`A065475(lt[A057428(n), A291914(n+1)])`
-/

namespace A291791.P7162712190213499549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057428 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A291791.P7162712190213499549

/-! ## A291791.P2400821926486901437

`A065475(lt[A159075(n)-1, A291914(n+3)]+1)+1`
-/

namespace A291791.P2400821926486901437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 n - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291914 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1) + 1

end

end A291791.P2400821926486901437

/-! ## A291791.P17740818629117956311

`lt[2, A000005(A291934(n+1))]+1`
-/

namespace A291791.P17740818629117956311
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A291934 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A291791.P17740818629117956311

/-!
# A291792: Numbers m such that Post's tag system started at the word (100)^m eventually dies (i.e., reaches the empty string).

The programs for A291792, there is no canonical definition to state claims against.
-/

/-! ## A291792.P12364314529519685457

`eq[0, A291793(n+1)]+1`
-/

namespace A291792.P12364314529519685457
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291793 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291792.P12364314529519685457

/-! ## A291792.P13966953557449850866

`eq[0, A291794(n+1)]+1`
-/

namespace A291792.P13966953557449850866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291794 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291792.P13966953557449850866

/-! ## A291792.P7297597920177831557

`eq[1, A284121(n+1)]+1`
-/

namespace A291792.P7297597920177831557
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284121 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A291792.P7297597920177831557

/-! ## A291792.P8065228923560028524

`eq[0, A291793(A028310(n))]`
-/

namespace A291792.P8065228923560028524
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  0

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291793 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A291792.P8065228923560028524

/-! ## A291792.P837844572453239522

`eq[1, A284121(A008619(A004273(n)))]`
-/

namespace A291792.P837844572453239522
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284121 (A008619 (A004273 n).toNat).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A291792.P837844572453239522

/-! ## A291792.P10047993450486339753

`eq[1, A284121(A233583(n+1))]`
-/

namespace A291792.P10047993450486339753
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284121 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A291792.P10047993450486339753

/-!
# A291793: Period of orbit of Post's tag system applied to the word (100)^n (version 2), or -1 if the orbit increases without limit.

The programs for A291793, there is no canonical definition to state claims against.
-/

/-! ## A291793.P6055180997714021604

`xor(A166586(A284121(n+1)), A284121(n+1))`
-/

namespace A291793.P6055180997714021604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A166586 (A284121 (n + 1)).toNat) (A284121 (n + 1))

end

end A291793.P6055180997714021604

/-! ## A291793.P2093137879466567567

`A131209(A284121(n+1))-1`
-/

namespace A291793.P2093137879466567567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131209 (A284121 (n + 1)).toNat - 1

end

end A291793.P2093137879466567567

/-! ## A291793.P7676521960857374433

`A130758(or(1, A284121(1+n)))`
-/

namespace A291793.P7676521960857374433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130758 (Int.lor 1 (A284121 (1 + n))).toNat

end

end A291793.P7676521960857374433

/-! ## A291793.P8323458890962250032

`A075423(or(1, A284121(n+1))²)`
-/

namespace A291793.P8323458890962250032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075423 (Int.lor 1 (A284121 (n + 1)) ^ 2).toNat

end

end A291793.P8323458890962250032

/-! ## A291793.P1099512762465600545

`and(-2, A019554(A284121(n+1)²))`
-/

namespace A291793.P1099512762465600545
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (-2) (A019554 (A284121 (n + 1) ^ 2).toNat)

end

end A291793.P1099512762465600545

/-! ## A291793.P8115536895336670496

`A052928(A019554(A284121(n+1)²))`
-/

namespace A291793.P8115536895336670496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052928 (A019554 (A284121 (n + 1) ^ 2).toNat).toNat

end

end A291793.P8115536895336670496

/-! ## A291793.P14442636169228406584

`A284121(n+1)-A166586(A284121(n+1)²)`
-/

namespace A291793.P14442636169228406584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284121 (n + 1) - A166586 (A284121 (n + 1) ^ 2).toNat

end

end A291793.P14442636169228406584

/-! ## A291793.P10774750221150191670

`A284121(n+1)-A178225(A284121(n+1)²)`
-/

namespace A291793.P10774750221150191670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284121 (n + 1) - A178225 (A284121 (n + 1) ^ 2).toNat

end

end A291793.P10774750221150191670

/-! ## A291793.P9417140909871988761

`A055396(A284121(n+1)²)*A284121(n+1)`
-/

namespace A291793.P9417140909871988761
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055396 (A284121 (n + 1) ^ 2).toNat * A284121 (n + 1)

end

end A291793.P9417140909871988761

/-! ## A291793.P5542960756123677067

`A052928(A284121(n+1)²)/A284121(n+1)`
-/

namespace A291793.P5542960756123677067
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052928 (A284121 (n + 1) ^ 2).toNat : ℚ) / (A284121 (n + 1) : ℚ)

end

end A291793.P5542960756123677067

/-! ## A291793.P1148773636423238231

`A158377(A284121(n+1)²)/A284121(n+1)`
-/

namespace A291793.P1148773636423238231
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A158377 (A284121 (n + 1) ^ 2).toNat : ℚ) / (A284121 (n + 1) : ℚ)

end

end A291793.P1148773636423238231

/-! ## A291793.P8889587449082527341

`A284121(n+1)%A000961(A284121(n+1)²)`
-/

namespace A291793.P8889587449082527341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A284121 (n + 1)) (A000961 (A284121 (n + 1) ^ 2).toNat)

end

end A291793.P8889587449082527341

/-! ## A291793.P10816028320362980999

`and(2-A305265(n)², A284121(n+1))`
-/

namespace A291793.P10816028320362980999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (2 - A305265 n ^ 2) (A284121 (n + 1))

end

end A291793.P10816028320362980999

/-! ## A291793.P15418916989284265924

`and(A224077(A017137(n)), A284121(n+1))`
-/

namespace A291793.P15418916989284265924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A224077 (A017137 n).toNat) (A284121 (n + 1))

end

end A291793.P15418916989284265924

/-! ## A291793.P10551422770050150863

`and(A040930(n²), A284121(n+1))`
-/

namespace A291793.P10551422770050150863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A040930 (n ^ 2)) (A284121 (n + 1))

end

end A291793.P10551422770050150863

/-!
# A291794: Consider Post's tag system applied to the word (100)^n; a(n) = length of first word we see that is in the cycle, if the orbit cycles, or 0 if the orbit reaches the empty string, or -1 if the orbit is unbounded.

The programs for A291794, there is no canonical definition to state claims against.
-/

/-! ## A291794.P3734072898990479798

`A291800(∑[2^(n+1)])`
-/

namespace A291794.P3734072898990479798
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291800 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291794.P3734072898990479798

/-!
# A291795: Consider Post's tag system applied to the word (100)^n; a(n) = length of the longest word in the orbit, or -1 if the orbit is unbounded.

The programs for A291795, there is no canonical definition to state claims against.
-/

/-! ## A291795.P16010515457611355962

`A291801(∑[2^(n+1)])`
-/

namespace A291795.P16010515457611355962
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291801 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291795.P16010515457611355962

/-!
# A291796: Consider Post's tag system applied to the word (100)^n; a(n) = position of the longest word in the orbit, or -1 if the orbit is unbounded.

The programs for A291796, there is no canonical definition to state claims against.
-/

/-! ## A291796.P3116164639196387669

`A291802(∑[2^(n+1)])`
-/

namespace A291796.P3116164639196387669
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A291802 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A291796.P3116164639196387669

/-!
# A291799: Take n-th word over {1,2} listed in A291797 and apply the Post tag system described in A284116 (but adapted to the alphabet {1,2}); a(n) = period of orbit of that word, or 0 if the orbit ends at the empty word.

The programs for A291799, there is no canonical definition to state claims against.
-/

/-! ## A291799.P5292136174790186256

`A057354(A291800(n+1))%A290441(n+1)`
-/

namespace A291799.P5292136174790186256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A057354 (A291800 (n + 1)).toNat) (A290441 (n + 1))

end

end A291799.P5292136174790186256

/-! ## A291799.P3772929999204947386

`A057354(A291800(n+1)%A290439(n+2))`
-/

namespace A291799.P3772929999204947386
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057354 (Int.tmod (A291800 (n + 1)) (A290439 (n + 2))).toNat

end

end A291799.P3772929999204947386

