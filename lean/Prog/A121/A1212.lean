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
import Seq.B000.C026
import Seq.B000.C027
import Seq.B000.C028
import Seq.B000.C029
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C034
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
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
import Seq.B002.C006
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C002
import Seq.B003.C003
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B006.C001
import Seq.B008.C000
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
import Tactics.offset_window_closers_references
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A121200: a(n) = 2*n + 7^n + 5^n.

The programs for A121200, the canonical program `A121200.P3738993836091328120` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121200 has offset 0).

The definition of A121200 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n+7^n+5^n` (program `A121200.P3738993836091328120`, by `A121200.P3738993836091328120.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121200.P3738993836091328120

`2*n+7^n+5^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121200

/-- `2*n+7^n+5^n` -/
def P3738993836091328120.Spec : Prop :=
  ∀ n, (P3738993836091328120.a n : ℤ) = A121200 n

theorem P3738993836091328120.correct : P3738993836091328120.Spec := by
  intro n
  simp only [A121200]

end A121200

/-! ## A121200.P8977048707770651240

`ogf((2-14x+2x^2+58x^3)/(1-14x+60x^2-82x^3+35x^4))`
-/

namespace A121200.P8977048707770651240
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -14, 2, 58] [1, -14, 60, -82, 35] n

end

end A121200.P8977048707770651240

namespace A121200

/-- `ogf((2-14x+2x^2+58x^3)/(1-14x+60x^2-82x^3+35x^4))` -/
def P8977048707770651240.Spec : Prop :=
  ∀ n, P8977048707770651240.a n = A121200 n

/-- Found by the tactic `generating_function`. -/
theorem P8977048707770651240.correct : P8977048707770651240.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121200, Nat.add_sub_cancel, A121200.P8977048707770651240.a, A121200.P3738993836091328120.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121200

/-! ## A121200.P6066102770712607694

`2*(A081188(n)+n)`
-/

namespace A121200.P6066102770712607694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A081188 n + (n : ℤ))

end

end A121200.P6066102770712607694

namespace A121200

/-- `2*(A081188(n)+n)` -/
def P6066102770712607694.Spec : Prop :=
  ∀ n, P6066102770712607694.a n = A121200 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6066102770712607694.correct : P6066102770712607694.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121200] [A121200.P6066102770712607694.a, A121200.P3738993836091328120.a] [A081188, A081188.P13598452653354748795.a]

end A121200

/-! ## A121200.P3022594154926547049

`-xor(A155634(n)+2*n, -1)`
-/

namespace A121200.P3022594154926547049
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor (A155634 n + (2 * n : ℤ)) (-1)

end

end A121200.P3022594154926547049

namespace A121200

/-- `-xor(A155634(n)+2*n, -1)` -/
def P3022594154926547049.Spec : Prop :=
  ∀ n, P3022594154926547049.a n = A121200 n

end A121200

/-! ## A121200.P10197634563009495158

`xor(1, A074616(n)+2*n+1)`
-/

namespace A121200.P10197634563009495158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A074616 n + (2 * n + 1 : ℤ))

end

end A121200.P10197634563009495158

namespace A121200

/-- `xor(1, A074616(n)+2*n+1)` -/
def P10197634563009495158.Spec : Prop :=
  ∀ n, P10197634563009495158.a n = A121200 n

end A121200

/-! ## A121200.P9268671152155951914

`2*(A104745(n)+A081200(n))`
-/

namespace A121200.P9268671152155951914
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A104745 n + A081200 n)

end

end A121200.P9268671152155951914

namespace A121200

/-- `2*(A104745(n)+A081200(n))` -/
def P9268671152155951914.Spec : Prop :=
  ∀ n, P9268671152155951914.a n = A121200 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9268671152155951914.correct : P9268671152155951914.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121200] [A121200.P9268671152155951914.a, A121200.P3738993836091328120.a] [A081200, A081200.P10632035818669258062.a, A104745, A104745.P954463826829694829.a]

end A121200

/-! ## A121200.P13421728263322781724

`xor(1, A176972(n)+A107585(n))`
-/

namespace A121200.P13421728263322781724
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A176972 n + A107585 n)

end

end A121200.P13421728263322781724

namespace A121200

/-- `xor(1, A176972(n)+A107585(n))` -/
def P13421728263322781724.Spec : Prop :=
  ∀ n, P13421728263322781724.a n = A121200 n

end A121200

/-!
# A121201: a(n) = 7^n+5^n-2n.

The programs for A121201, the canonical program `A121201.P2699179684705439182` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121201 has offset 0).

The definition of A121201 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n+5^n-2*n` (program `A121201.P2699179684705439182`, by `A121201.P2699179684705439182.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121201.P2699179684705439182

`7^n+5^n-2*n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121201

/-- `7^n+5^n-2*n` -/
def P2699179684705439182.Spec : Prop :=
  ∀ n, P2699179684705439182.a n = A121201 n

theorem P2699179684705439182.correct : P2699179684705439182.Spec := by
  intro n
  simp only [A121201]

end A121201

/-! ## A121201.P4084840226323732222

`ogf((2-18x+50x^2-82x^3)/(1-14x+60x^2-82x^3+35x^4))`
-/

namespace A121201.P4084840226323732222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [2, -18, 50, -82] [1, -14, 60, -82, 35] n

end

end A121201.P4084840226323732222

namespace A121201

/-- `ogf((2-18x+50x^2-82x^3)/(1-14x+60x^2-82x^3+35x^4))` -/
def P4084840226323732222.Spec : Prop :=
  ∀ n, P4084840226323732222.a n = A121201 n

/-- Found by the tactic `generating_function`. -/
theorem P4084840226323732222.correct : P4084840226323732222.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121201, Nat.add_sub_cancel, A121201.P4084840226323732222.a, A121201.P2699179684705439182.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121201

/-! ## A121201.P12790323300116781043

`14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` with `a(0)=2, a(1)=10, a(2)=70, a(3)=462`
-/

namespace A121201.P12790323300116781043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 10, 70, 462] fun n a =>
  14 * a (n - 1) - 60 * a (n - 2) + 82 * a (n - 3) - 35 * a (n - 4)

end

end A121201.P12790323300116781043

namespace A121201

/-- `14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` -/
def P12790323300116781043.Spec : Prop :=
  ∀ n, P12790323300116781043.a n = A121201 n

/-- Found by the tactic `recursion_induction`. -/
theorem P12790323300116781043.correct : P12790323300116781043.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A121201, Nat.add_sub_cancel, A121201.P12790323300116781043.a, A121201.P2699179684705439182.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A121201, Nat.add_sub_cancel, A121201.P12790323300116781043.a, A121201.P2699179684705439182.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A121201

/-! ## A121201.P14703024571686966402

`2*(A081188(n)-n)`
-/

namespace A121201.P14703024571686966402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A081188 n - (n : ℤ))

end

end A121201.P14703024571686966402

namespace A121201

/-- `2*(A081188(n)-n)` -/
def P14703024571686966402.Spec : Prop :=
  ∀ n, P14703024571686966402.a n = A121201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14703024571686966402.correct : P14703024571686966402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121201] [A121201.P14703024571686966402.a, A121201.P2699179684705439182.a] [A081188, A081188.P13598452653354748795.a]

end A121201

/-! ## A121201.P1088936701813715783

`abs(2*n-A074616(n))`
-/

namespace A121201.P1088936701813715783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A074616 n|

end

end A121201.P1088936701813715783

namespace A121201

/-- `abs(2*n-A074616(n))` -/
def P1088936701813715783.Spec : Prop :=
  ∀ n, P1088936701813715783.a n = A121201 n

end A121201

/-! ## A121201.P13328707872625663048

`gcd(2*n-A074616(n), A000038(n))`
-/

namespace A121201.P13328707872625663048
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((2 * n : ℤ) - A074616 n) (A000038 n)

end

end A121201.P13328707872625663048

namespace A121201

/-- `gcd(2*n-A074616(n), A000038(n))` -/
def P13328707872625663048.Spec : Prop :=
  ∀ n, (P13328707872625663048.a n : ℤ) = A121201 n

end A121201

/-!
# A121202: a(n) = 12*n + 7^n - 5^n.

The programs for A121202, the canonical program `A121202.P17255747412819128300` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121202 has offset 0).

The definition of A121202 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `12*n+7^n-5^n` (program `A121202.P17255747412819128300`, by `A121202.P17255747412819128300.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121202.P12193148674715432450

`7^n-5^n+12*n`
-/

namespace A121202.P12193148674715432450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (7 ^ n : ℤ) - (5 ^ n : ℤ) + (12 * n : ℤ)

end

end A121202.P12193148674715432450

namespace A121202

/-- `7^n-5^n+12*n` -/
def P12193148674715432450.Spec : Prop :=
  ∀ n, P12193148674715432450.a n = A121202 n

/-- Found by the tactic `unfold_ring`. -/
theorem P12193148674715432450.correct : P12193148674715432450.Spec := by
  intro n
  simp only [A121202, Nat.add_sub_cancel, A121202.P12193148674715432450.a, A121202.P17255747412819128300.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A121202

/-! ## A121202.P17255747412819128300

`12*n+7^n-5^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121202

/-- `12*n+7^n-5^n` -/
def P17255747412819128300.Spec : Prop :=
  ∀ n, P17255747412819128300.a n = A121202 n

theorem P17255747412819128300.correct : P17255747412819128300.Spec := by
  intro n
  simp only [A121202]

end A121202

/-! ## A121202.P13701179507811526203

`ogf((14x-148x^2+422x^3)/(1-14x+60x^2-82x^3+35x^4))`
-/

namespace A121202.P13701179507811526203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 14, -148, 422] [1, -14, 60, -82, 35] n

end

end A121202.P13701179507811526203

namespace A121202

/-- `ogf((14x-148x^2+422x^3)/(1-14x+60x^2-82x^3+35x^4))` -/
def P13701179507811526203.Spec : Prop :=
  ∀ n, P13701179507811526203.a n = A121202 n

/-- Found by the tactic `generating_function`. -/
theorem P13701179507811526203.correct : P13701179507811526203.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121202, Nat.add_sub_cancel, A121202.P13701179507811526203.a, A121202.P17255747412819128300.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121202

/-! ## A121202.P17106320024323261822

`14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` with `a(0)=0, a(1)=14, a(2)=48, a(3)=254`
-/

namespace A121202.P17106320024323261822
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 14, 48, 254] fun n a =>
  14 * a (n - 1) - 60 * a (n - 2) + 82 * a (n - 3) - 35 * a (n - 4)

end

end A121202.P17106320024323261822

namespace A121202

/-- `14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` -/
def P17106320024323261822.Spec : Prop :=
  ∀ n, P17106320024323261822.a n = A121202 n

/-- Found by the tactic `recursion_induction`. -/
theorem P17106320024323261822.correct : P17106320024323261822.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A121202, Nat.add_sub_cancel, A121202.P17106320024323261822.a, A121202.P17255747412819128300.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A121202, Nat.add_sub_cancel, A121202.P17106320024323261822.a, A121202.P17255747412819128300.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A121202

/-! ## A121202.P7001903339301213032

`abs(A107585(n)-A221909(n))`
-/

namespace A121202.P7001903339301213032
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A107585 n - A221909 n|

end

end A121202.P7001903339301213032

namespace A121202

/-- `abs(A107585(n)-A221909(n))` -/
def P7001903339301213032.Spec : Prop :=
  ∀ n, P7001903339301213032.a n = A121202 n

end A121202

/-! ## A121202.P46578770670883624

`xor(1, A176972(n)-A107585(n))`
-/

namespace A121202.P46578770670883624
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A176972 n - A107585 n)

end

end A121202.P46578770670883624

namespace A121202

/-- `xor(1, A176972(n)-A107585(n))` -/
def P46578770670883624.Spec : Prop :=
  ∀ n, P46578770670883624.a n = A121202 n

end A121202

/-! ## A121202.P10703148423159761141

`(A107585(n)-A221909(n))*A057428(n)`
-/

namespace A121202.P10703148423159761141
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A107585 n - A221909 n) * A057428 n

end

end A121202.P10703148423159761141

namespace A121202

/-- `(A107585(n)-A221909(n))*A057428(n)` -/
def P10703148423159761141.Spec : Prop :=
  ∀ n, P10703148423159761141.a n = A121202 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10703148423159761141.correct : P10703148423159761141.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121202] [A121202.P10703148423159761141.a, A121202.P17255747412819128300.a] [A057428, A057428.P8574537373872850588.a, A107585, A107585.P17396423444312881632.a, A221909, A221909.P4452540716785545212.a]

end A121202

/-!
# A121203: a(n) = 2n+7^n-5^n.

The programs for A121203, the canonical program `A121203.P12453466661429367012` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121203 has offset 0).

The definition of A121203 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*n+7^n-5^n` (program `A121203.P12453466661429367012`, by `A121203.P12453466661429367012.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121203.P12453466661429367012

`2*n+7^n-5^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121203

/-- `2*n+7^n-5^n` -/
def P12453466661429367012.Spec : Prop :=
  ∀ n, P12453466661429367012.a n = A121203 n

theorem P12453466661429367012.correct : P12453466661429367012.Spec := by
  intro n
  simp only [A121203]

end A121203

/-! ## A121203.P1138506540860289826

`ogf((4x-28x^2+72x^3)/(1-14x+60x^2-82x^3+35x^4))`
-/

namespace A121203.P1138506540860289826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 4, -28, 72] [1, -14, 60, -82, 35] n

end

end A121203.P1138506540860289826

namespace A121203

/-- `ogf((4x-28x^2+72x^3)/(1-14x+60x^2-82x^3+35x^4))` -/
def P1138506540860289826.Spec : Prop :=
  ∀ n, P1138506540860289826.a n = A121203 n

/-- Found by the tactic `generating_function`. -/
theorem P1138506540860289826.correct : P1138506540860289826.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121203, Nat.add_sub_cancel, A121203.P1138506540860289826.a, A121203.P12453466661429367012.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121203

/-! ## A121203.P13339155036580925575

`14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` with `a(0)=0, a(1)=4, a(2)=28, a(3)=224`
-/

namespace A121203.P13339155036580925575
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 4, 28, 224] fun n a =>
  14 * a (n - 1) - 60 * a (n - 2) + 82 * a (n - 3) - 35 * a (n - 4)

end

end A121203.P13339155036580925575

namespace A121203

/-- `14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` -/
def P13339155036580925575.Spec : Prop :=
  ∀ n, P13339155036580925575.a n = A121203 n

/-- Found by the tactic `recursion_induction`. -/
theorem P13339155036580925575.correct : P13339155036580925575.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A121203, Nat.add_sub_cancel, A121203.P13339155036580925575.a, A121203.P12453466661429367012.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A121203, Nat.add_sub_cancel, A121203.P13339155036580925575.a, A121203.P12453466661429367012.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A121203

/-! ## A121203.P10354847329417406750

`2*(A081200(n)+n)`
-/

namespace A121203.P10354847329417406750
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A081200 n + (n : ℤ))

end

end A121203.P10354847329417406750

namespace A121203

/-- `2*(A081200(n)+n)` -/
def P10354847329417406750.Spec : Prop :=
  ∀ n, P10354847329417406750.a n = A121203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10354847329417406750.correct : P10354847329417406750.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121203] [A121203.P10354847329417406750.a, A121203.P12453466661429367012.a] [A081200, A081200.P10632035818669258062.a]

end A121203

/-! ## A121203.P347337459572895429

`abs(A008592(n)-A121202(n))`
-/

namespace A121203.P347337459572895429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A008592 n - A121202 n|

end

end A121203.P347337459572895429

namespace A121203

/-- `abs(A008592(n)-A121202(n))` -/
def P347337459572895429.Spec : Prop :=
  ∀ n, P347337459572895429.a n = A121203 n

end A121203

/-! ## A121203.P12047031856015761475

`abs(A024050(n)-A226199(n))`
-/

namespace A121203.P12047031856015761475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024050 n - A226199 n|

end

end A121203.P12047031856015761475

namespace A121203

/-- `abs(A024050(n)-A226199(n))` -/
def P12047031856015761475.Spec : Prop :=
  ∀ n, P12047031856015761475.a n = A121203 n

end A121203

/-! ## A121203.P4145323408332135792

`abs(A221907(n)-A221909(n))`
-/

namespace A121203.P4145323408332135792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A221907 n - A221909 n|

end

end A121203.P4145323408332135792

namespace A121203

/-- `abs(A221907(n)-A221909(n))` -/
def P4145323408332135792.Spec : Prop :=
  ∀ n, P4145323408332135792.a n = A121203 n

end A121203

/-! ## A121203.P3685625669068759411

`(2*A221909(n))%A121199(n)`
-/

namespace A121203.P3685625669068759411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (2 * A221909 n) (A121199 n)

end

end A121203.P3685625669068759411

namespace A121203

/-- `(2*A221909(n))%A121199(n)` -/
def P3685625669068759411.Spec : Prop :=
  ∀ n, P3685625669068759411.a n = A121203 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3685625669068759411.correct : P3685625669068759411.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121203] [A121203.P3685625669068759411.a, A121203.P12453466661429367012.a] [A121199, A121199.P12153966077494428858.a, A221909, A221909.P4452540716785545212.a]

end A121203

/-! ## A121203.P7139344423584033043

`(A155640(n)+A004273(n))%A155625(n)`
-/

namespace A121203.P7139344423584033043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A155640 n + A004273 n) (A155625 n)

end

end A121203.P7139344423584033043

namespace A121203

/-- `(A155640(n)+A004273(n))%A155625(n)` -/
def P7139344423584033043.Spec : Prop :=
  ∀ n, P7139344423584033043.a n = A121203 n

end A121203

/-!
# A121204: a(n) = -2*n + 7^n - 5^n.

The programs for A121204, the canonical program `A121204.P1203383832111083492` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121204 has offset 0).

The definition of A121204 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-2*n+7^n-5^n` (program `A121204.P1203383832111083492`, by `A121204.P1203383832111083492.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121204.P4406824244346908650

`ogf((20x^2-68x^3)/(1-14x+60x^2-82x^3+35x^4))`
-/

namespace A121204.P4406824244346908650
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 20, -68] [1, -14, 60, -82, 35] n

end

end A121204.P4406824244346908650

namespace A121204

/-- `ogf((20x^2-68x^3)/(1-14x+60x^2-82x^3+35x^4))` -/
def P4406824244346908650.Spec : Prop :=
  ∀ n, P4406824244346908650.a n = A121204 n

/-- Found by the tactic `generating_function`. -/
theorem P4406824244346908650.correct : P4406824244346908650.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121204, Nat.add_sub_cancel, A121204.P4406824244346908650.a, A121204.P1203383832111083492.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121204

/-! ## A121204.P1203383832111083492

`-2*n+7^n-5^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121204

/-- `-2*n+7^n-5^n` -/
def P1203383832111083492.Spec : Prop :=
  ∀ n, P1203383832111083492.a n = A121204 n

theorem P1203383832111083492.correct : P1203383832111083492.Spec := by
  intro n
  simp only [A121204]

end A121204

/-! ## A121204.P11586706910752550752

`14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` with `a(0)=0, a(1)=0, a(2)=20, a(3)=212`
-/

namespace A121204.P11586706910752550752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 20, 212] fun n a =>
  14 * a (n - 1) - 60 * a (n - 2) + 82 * a (n - 3) - 35 * a (n - 4)

end

end A121204.P11586706910752550752

namespace A121204

/-- `14*a(n-1)-60*a(n-2)+82*a(n-3)-35*a(n-4)` -/
def P11586706910752550752.Spec : Prop :=
  ∀ n, P11586706910752550752.a n = A121204 n

/-- Found by the tactic `recursion_induction`. -/
theorem P11586706910752550752.correct : P11586706910752550752.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A121204, Nat.add_sub_cancel, A121204.P11586706910752550752.a, A121204.P1203383832111083492.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A121204, Nat.add_sub_cancel, A121204.P11586706910752550752.a, A121204.P1203383832111083492.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A121204

/-! ## A121204.P18199379937333842037

`2*(A081200(n)-n)`
-/

namespace A121204.P18199379937333842037
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A081200 n - (n : ℤ))

end

end A121204.P18199379937333842037

namespace A121204

/-- `2*(A081200(n)-n)` -/
def P18199379937333842037.Spec : Prop :=
  ∀ n, P18199379937333842037.a n = A121204 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18199379937333842037.correct : P18199379937333842037.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121204] [A121204.P18199379937333842037.a, A121204.P1203383832111083492.a] [A081200, A081200.P10632035818669258062.a]

end A121204

/-! ## A121204.P15085710833600843070

`abs(2*n-A121213(n))`
-/

namespace A121204.P15085710833600843070
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A121213 n|

end

end A121204.P15085710833600843070

namespace A121204

/-- `abs(2*n-A121213(n))` -/
def P15085710833600843070.Spec : Prop :=
  ∀ n, P15085710833600843070.a n = A121204 n

end A121204

/-! ## A121204.P5979324044983942185

`abs(4*n-A121203(n))`
-/

namespace A121204.P5979324044983942185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(4 * n : ℤ) - A121203 n|

end

end A121204.P5979324044983942185

namespace A121204

/-- `abs(4*n-A121203(n))` -/
def P5979324044983942185.Spec : Prop :=
  ∀ n, P5979324044983942185.a n = A121204 n

end A121204

/-! ## A121204.P13976626638861090774

`abs(2*n+1-A155640(n))`
-/

namespace A121204.P13976626638861090774
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n + 1 : ℤ) - A155640 n|

end

end A121204.P13976626638861090774

namespace A121204

/-- `abs(2*n+1-A155640(n))` -/
def P13976626638861090774.Spec : Prop :=
  ∀ n, P13976626638861090774.a n = A121204 n

end A121204

/-!
# A121205: "666" in bases 7 and higher rewritten in base 10.

The programs for A121205, the canonical program `A121205.P10727869559218402705` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121205 has offset 7).

The definition of A121205 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121205.P10727869559218402705

`a(n-1)+12*(n+7)` with `a(0)=342`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121205

/-- `a(n-1)+12*(n+7)` -/
def P10727869559218402705.Spec : Prop :=
  ∀ n, (P10727869559218402705.a n : ℤ) = A121205 (n + 7)

theorem P10727869559218402705.correct : P10727869559218402705.Spec := by
  intro n
  simp only [A121205, Nat.add_sub_cancel]

end A121205

/-! ## A121205.P5961318330465767769

`6*((n+7)²+n+7+1)`
-/

namespace A121205.P5961318330465767769
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 * ((n + 7) ^ 2 + (n + 7) + 1)

end

end A121205.P5961318330465767769

namespace A121205

/-- `6*((n+7)²+n+7+1)` -/
def P5961318330465767769.Spec : Prop :=
  ∀ n, (P5961318330465767769.a n : ℤ) = A121205 (n + 7)

/-- Found by the tactic `induction_first_order`. -/
theorem P5961318330465767769.correct : P5961318330465767769.Spec := by
  intro n
  induction n with
  | zero => simp [A121205, A121205.P5961318330465767769.a, A121205.P10727869559218402705.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
  | succ m ih =>
    simp only [A121205, Nat.add_sub_cancel, A121205.P5961318330465767769.a, A121205.P10727869559218402705.a, SequenceMachineLib.memo_apply] at ih ⊢
    rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
    try simp only [Nat.add_sub_cancel, Nat.lt_add_one, ↓reduceIte]
    try push_cast at ih ⊢
    try linarith

end A121205

/-! ## A121205.P3271067835645300710

`floor(6/Δ[atan(n+7)])`
-/

namespace A121205.P3271067835645300710
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n + 7 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊6 / (f1 (n + 1) - f1 n)⌋

end

end A121205.P3271067835645300710

namespace A121205

/-- `floor(6/Δ[atan(n+7)])` -/
def P3271067835645300710.Spec : Prop :=
  ∀ n, P3271067835645300710.a n = A121205 (n + 7)

end A121205

/-! ## A121205.P6852638639278804549

`round(6/Δ[atan(n+7)])`
-/

namespace A121205.P6852638639278804549
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n + 7 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (6 / (f1 (n + 1) - f1 n))

end

end A121205.P6852638639278804549

namespace A121205

/-- `round(6/Δ[atan(n+7)])` -/
def P6852638639278804549.Spec : Prop :=
  ∀ n, P6852638639278804549.a n = A121205 (n + 7)

end A121205

/-! ## A121205.P2268139266983942331

`6+12*C(n+8, 2)`
-/

namespace A121205.P2268139266983942331
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  6 + 12 * Nat.choose (n + 8) 2

end

end A121205.P2268139266983942331

namespace A121205

/-- `6+12*C(n+8, 2)` -/
def P2268139266983942331.Spec : Prop :=
  ∀ n, (P2268139266983942331.a n : ℤ) = A121205 (n + 7)

/-- Found by the tactic `keepers_merged`. -/
theorem P2268139266983942331.correct : P2268139266983942331.Spec := by
  sequence_tactic Tactics.keepers_merged [A121205] [A121205.P2268139266983942331.a, A121205.P10727869559218402705.a] []

end A121205

/-! ## A121205.P6828604339175547720

`∑{#}[2, 6*(7+n)^#]`
-/

namespace A121205.P6828604339175547720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 6 * (7 + n) ^ k

end

end A121205.P6828604339175547720

namespace A121205

/-- `∑{#}[2, 6*(7+n)^#]` -/
def P6828604339175547720.Spec : Prop :=
  ∀ n, (P6828604339175547720.a n : ℤ) = A121205 (n + 7)

/-- Found by the tactic `keepers_merged`. -/
theorem P6828604339175547720.correct : P6828604339175547720.Spec := by
  sequence_tactic Tactics.keepers_merged [A121205] [A121205.P6828604339175547720.f1, A121205.P6828604339175547720.a, A121205.P10727869559218402705.a] []

end A121205

/-! ## A121205.P15546480593491056749

`ceil(6/Δ[atan(n+7)])-1`
-/

namespace A121205.P15546480593491056749
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n + 7 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈6 / (f1 (n + 1) - f1 n)⌉ - 1

end

end A121205.P15546480593491056749

namespace A121205

/-- `ceil(6/Δ[atan(n+7)])-1` -/
def P15546480593491056749.Spec : Prop :=
  ∀ n, P15546480593491056749.a n = A121205 (n + 7)

end A121205

/-! ## A121205.P2493380790691633061

`xor(1, ceil(6/Δ[atan(n+7)]))`
-/

namespace A121205.P2493380790691633061
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (n + 7 : ℝ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 ⌈6 / (f1 (n + 1) - f1 n)⌉

end

end A121205.P2493380790691633061

namespace A121205

/-- `xor(1, ceil(6/Δ[atan(n+7)]))` -/
def P2493380790691633061.Spec : Prop :=
  ∀ n, P2493380790691633061.a n = A121205 (n + 7)

end A121205

/-! ## A121205.P7211690996481317457

`Δ[3*A202440(n+3)]`
-/

namespace A121205.P7211690996481317457
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A202440 (n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121205.P7211690996481317457

namespace A121205

/-- `Δ[3*A202440(n+3)]` -/
def P7211690996481317457.Spec : Prop :=
  ∀ n, P7211690996481317457.a n = A121205 (n + 7)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7211690996481317457.correct : P7211690996481317457.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121205] [A121205.P7211690996481317457.f1, A121205.P7211690996481317457.a, A121205.P10727869559218402705.a] [A202440, A202440.P13954623535123565726.a]

end A121205

/-! ## A121205.P2976995096164828475

`A004277(A003215(n+7))+4`
-/

namespace A121205.P2976995096164828475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A003215 (n + 7)).toNat + 4

end

end A121205.P2976995096164828475

namespace A121205

/-- `A004277(A003215(n+7))+4` -/
def P2976995096164828475.Spec : Prop :=
  ∀ n, P2976995096164828475.a n = A121205 (n + 7)

end A121205

/-!
# A121206: a(n) = (2n)! mod n(2n+1).

The programs for A121206, the canonical program `A121206.P857648089124675638` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121206 has offset 1).

The definition of A121206 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121206.P857648089124675638

`C(∏{p}[2*(n+1)+1, #-1], 2*n+1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121206

/-- `C(∏{p}[2*(n+1)+1, #-1], 2*n+1)` -/
def P857648089124675638.Spec : Prop :=
  ∀ n, (P857648089124675638.a n : ℤ) = A121206 (n + 1)

theorem P857648089124675638.correct : P857648089124675638.Spec := by
  intro n
  simp only [A121206, Nat.add_sub_cancel]

end A121206

/-! ## A121206.P14828278907646778866

`∏{p}[2*n+3, C(#, #%(n+1))]+or(1, -n)%2`
-/

namespace A121206.P14828278907646778866
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∏ p ∈ Nat.primeFactors (f1 n), Nat.choose p (p % (n + 1)) : ℕ) : ℤ) + Int.tmod (Int.lor 1 (-(n : ℤ))) 2

end

end A121206.P14828278907646778866

namespace A121206

/-- `∏{p}[2*n+3, C(#, #%(n+1))]+or(1, -n)%2` -/
def P14828278907646778866.Spec : Prop :=
  ∀ n, P14828278907646778866.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P4886862606319499649

`A369033(2*n+3)-1`
-/

namespace A121206.P4886862606319499649
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A369033 (2 * n + 3) - 1

end

end A121206.P4886862606319499649

namespace A121206

/-- `A369033(2*n+3)-1` -/
def P4886862606319499649.Spec : Prop :=
  ∀ n, P4886862606319499649.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P866500005927189542

`2*C(A307865(n+1), n)`
-/

namespace A121206.P866500005927189542
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * Nat.choose (A307865 (n + 1)).toNat n

end

end A121206.P866500005927189542

namespace A121206

/-- `2*C(A307865(n+1), n)` -/
def P866500005927189542.Spec : Prop :=
  ∀ n, (P866500005927189542.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P4361149557253946791

`2*(n+1)*A101264(n+1)`
-/

namespace A121206.P4361149557253946791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A101264 (n + 1))

end

end A121206.P4361149557253946791

namespace A121206

/-- `2*(n+1)*A101264(n+1)` -/
def P4361149557253946791.Spec : Prop :=
  ∀ n, P4361149557253946791.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P5026924067774095718

`C(A037225(n+1), 2*n+1)`
-/

namespace A121206.P5026924067774095718
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A037225 (n + 1)).toNat (2 * n + 1)

end

end A121206.P5026924067774095718

namespace A121206

/-- `C(A037225(n+1), 2*n+1)` -/
def P5026924067774095718.Spec : Prop :=
  ∀ n, (P5026924067774095718.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P18204199032538375203

`C(A060684(n+1), 2*n+1)`
-/

namespace A121206.P18204199032538375203
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A060684 (n + 1)).toNat (2 * n + 1)

end

end A121206.P18204199032538375203

namespace A121206

/-- `C(A060684(n+1), 2*n+1)` -/
def P18204199032538375203.Spec : Prop :=
  ∀ n, (P18204199032538375203.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P17355560231587550874

`C(A060685(n+1), 2*n+1)`
-/

namespace A121206.P17355560231587550874
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A060685 (n + 1)).toNat (2 * n + 1)

end

end A121206.P17355560231587550874

namespace A121206

/-- `C(A060685(n+1), 2*n+1)` -/
def P17355560231587550874.Spec : Prop :=
  ∀ n, (P17355560231587550874.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P9341199229818317329

`C(A071294(n+1), 2*n+1)`
-/

namespace A121206.P9341199229818317329
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A071294 (n + 1)).toNat (2 * n + 1)

end

end A121206.P9341199229818317329

namespace A121206

/-- `C(A071294(n+1), 2*n+1)` -/
def P9341199229818317329.Spec : Prop :=
  ∀ n, (P9341199229818317329.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P1125544665177589351

`C(A329726(n+1), 2*n+1)`
-/

namespace A121206.P1125544665177589351
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A329726 (n + 1)).toNat (2 * n + 1)

end

end A121206.P1125544665177589351

namespace A121206

/-- `C(A329726(n+1), 2*n+1)` -/
def P1125544665177589351.Spec : Prop :=
  ∀ n, (P1125544665177589351.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P10843656657335079776

`A145737(n+1)-A158388(n)`
-/

namespace A121206.P10843656657335079776
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145737 (n + 1) - A158388 n

end

end A121206.P10843656657335079776

namespace A121206

/-- `A145737(n+1)-A158388(n)` -/
def P10843656657335079776.Spec : Prop :=
  ∀ n, P10843656657335079776.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P11782321327466901273

`Δ[A101301(A000720(2*(n+1)))]`
-/

namespace A121206.P11782321327466901273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101301 (A000720 (2 * (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121206.P11782321327466901273

namespace A121206

/-- `Δ[A101301(A000720(2*(n+1)))]` -/
def P11782321327466901273.Spec : Prop :=
  ∀ n, P11782321327466901273.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P12128483764570588136

`A153881(n+1)+A145737(n+1)`
-/

namespace A121206.P12128483764570588136
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153881 (n + 1) + A145737 (n + 1)

end

end A121206.P12128483764570588136

namespace A121206

/-- `A153881(n+1)+A145737(n+1)` -/
def P12128483764570588136.Spec : Prop :=
  ∀ n, P12128483764570588136.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P11869278580094012441

`A005843(n+1)*A101264(n+1)`
-/

namespace A121206.P11869278580094012441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005843 (n + 1) * A101264 (n + 1)

end

end A121206.P11869278580094012441

namespace A121206

/-- `A005843(n+1)*A101264(n+1)` -/
def P11869278580094012441.Spec : Prop :=
  ∀ n, P11869278580094012441.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P3099413112857086961

`lcm(A060684(n+1), A156707(n+1))`
-/

namespace A121206.P3099413112857086961
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A060684 (n + 1)) (A156707 (n + 1))

end

end A121206.P3099413112857086961

namespace A121206

/-- `lcm(A060684(n+1), A156707(n+1))` -/
def P3099413112857086961.Spec : Prop :=
  ∀ n, (P3099413112857086961.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P10938811099429286972

`A156707(n+1)²*A317440(n+1)`
-/

namespace A121206.P10938811099429286972
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156707 (n + 1) ^ 2 * A317440 (n + 1)

end

end A121206.P10938811099429286972

namespace A121206

/-- `A156707(n+1)²*A317440(n+1)` -/
def P10938811099429286972.Spec : Prop :=
  ∀ n, P10938811099429286972.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P9986104464407125849

`C(A057063(n+2), 2*n+1)`
-/

namespace A121206.P9986104464407125849
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A057063 (n + 2)).toNat (2 * n + 1)

end

end A121206.P9986104464407125849

namespace A121206

/-- `C(A057063(n+2), 2*n+1)` -/
def P9986104464407125849.Spec : Prop :=
  ∀ n, (P9986104464407125849.a n : ℤ) = A121206 (n + 1)

end A121206

/-! ## A121206.P5680636592539098209

`A085090(n+2)-A101264(n+1)`
-/

namespace A121206.P5680636592539098209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A085090 (n + 2) - A101264 (n + 1)

end

end A121206.P5680636592539098209

namespace A121206

/-- `A085090(n+2)-A101264(n+1)` -/
def P5680636592539098209.Spec : Prop :=
  ∀ n, P5680636592539098209.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P2097026867819565700

`A063524(n+1)+A085090(n+2)-A101808(n+1)`
-/

namespace A121206.P2097026867819565700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063524 (n + 1) + (A085090 (n + 2) - A101808 (n + 1))

end

end A121206.P2097026867819565700

namespace A121206

/-- `A063524(n+1)+A085090(n+2)-A101808(n+1)` -/
def P2097026867819565700.Spec : Prop :=
  ∀ n, P2097026867819565700.a n = A121206 (n + 1)

end A121206

/-! ## A121206.P4161891048317760835

`A305818(n+1)+A085090(n+2)-A086668(n+1)`
-/

namespace A121206.P4161891048317760835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A305818 (n + 1) + (A085090 (n + 2) - A086668 (n + 1))

end

end A121206.P4161891048317760835

namespace A121206

/-- `A305818(n+1)+A085090(n+2)-A086668(n+1)` -/
def P4161891048317760835.Spec : Prop :=
  ∀ n, P4161891048317760835.a n = A121206 (n + 1)

end A121206

/-!
# A121207: Triangle read by rows. The definition is by diagonals. The r-th diagonal from the right, for r >= 0, is given by b(0) = b(1) = 1; b(n+1) = Sum_{k=0..n} binomial(n+2,k+r)*a(k).

The programs for A121207, there is no canonical definition to state claims against.
-/

/-! ## A121207.P12445194778077814968

`A186020(A061579(n))`
-/

namespace A121207.P12445194778077814968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A186020 (A061579 n).toNat

end

end A121207.P12445194778077814968

/-! ## A121207.P17266210809028667962

`A373178(A363007(n))`
-/

namespace A121207.P17266210809028667962
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373178 (A363007 n).toNat

end

end A121207.P17266210809028667962

/-!
# A121210: Number of free hexagonal polygons of symmetry class C_(2h) and area n.

The programs for A121210, there is no canonical definition to state claims against.
-/

/-! ## A121210.P1519736148798033664

`∑[A059906(A316631(n)!)]`
-/

namespace A121210.P1519736148798033664
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059906 (Nat.factorial (A316631 n).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121210.P1519736148798033664

/-! ## A121210.P4812271641066558743

`A302867(A015623(n+2)+1)`
-/

namespace A121210.P4812271641066558743
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A302867 (A015623 (n + 2) + 1).toNat

end

end A121210.P4812271641066558743

/-! ## A121210.P908852437845129404

`∑[A059906(A322993(n+1)!)]`
-/

namespace A121210.P908852437845129404
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059906 (Nat.factorial (A322993 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121210.P908852437845129404

/-! ## A121210.P5599756853490380897

`∑[A145395(A246277(n+1)!)]`
-/

namespace A121210.P5599756853490380897
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145395 (Nat.factorial (A246277 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121210.P5599756853490380897

/-! ## A121210.P14833115262218424024

`∑[A059906(A346468(n+1)!)]`
-/

namespace A121210.P14833115262218424024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059906 (Nat.factorial (A346468 (n + 1)).toNat)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121210.P14833115262218424024

/-!
# A121213: a(n) = 7^n - 5^n.

The programs for A121213, the canonical program `A121213.P12174951734277892704` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121213 has offset 0).

The definition of A121213 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `7^n-5^n` (program `A121213.P12174951734277892704`, by `A121213.P12174951734277892704.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121213.P12174951734277892704

`7^n-5^n`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121213

/-- `7^n-5^n` -/
def P12174951734277892704.Spec : Prop :=
  ∀ n, P12174951734277892704.a n = A121213 n

theorem P12174951734277892704.correct : P12174951734277892704.Spec := by
  intro n
  simp only [A121213]

end A121213

/-! ## A121213.P13184717365737981289

`ogf(2x/(1-12x+35x^2))`
-/

namespace A121213.P13184717365737981289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -12, 35] n

end

end A121213.P13184717365737981289

namespace A121213

/-- `ogf(2x/(1-12x+35x^2))` -/
def P13184717365737981289.Spec : Prop :=
  ∀ n, P13184717365737981289.a n = A121213 n

/-- Found by the tactic `generating_function`. -/
theorem P13184717365737981289.correct : P13184717365737981289.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121213, Nat.add_sub_cancel, A121213.P13184717365737981289.a, A121213.P12174951734277892704.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121213

/-! ## A121213.P8184770731155316544

`12*a(n-1)-35*a(n-2)` with `a(0)=0, a(1)=2`
-/

namespace A121213.P8184770731155316544
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  12 * a (n - 1) - 35 * a (n - 2)

end

end A121213.P8184770731155316544

namespace A121213

/-- `12*a(n-1)-35*a(n-2)` -/
def P8184770731155316544.Spec : Prop :=
  ∀ n, P8184770731155316544.a n = A121213 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8184770731155316544.correct : P8184770731155316544.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 =>
      simp [A121213, Nat.add_sub_cancel, A121213.P8184770731155316544.a, A121213.P12174951734277892704.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h2 := ih m (by omega)
      simp only [A121213, Nat.add_sub_cancel, A121213.P8184770731155316544.a, A121213.P12174951734277892704.a, SequenceMachineLib.memo_apply] at h1 h2 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega, show m + 1 < m + 2 by omega, show m < m + 2 by omega, ↓reduceIte]
      push_cast at h1 h2 ⊢
      rw [h1, h2]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A121213

/-! ## A121213.P8375894419366545880

`2*A081200(n)`
-/

namespace A121213.P8375894419366545880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A081200 n

end

end A121213.P8375894419366545880

namespace A121213

/-- `2*A081200(n)` -/
def P8375894419366545880.Spec : Prop :=
  ∀ n, P8375894419366545880.a n = A121213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8375894419366545880.correct : P8375894419366545880.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121213] [A121213.P8375894419366545880.a, A121213.P12174951734277892704.a] [A081200, A081200.P10632035818669258062.a]

end A121213

/-! ## A121213.P17118370950001742862

`xor(1, A155640(n))`
-/

namespace A121213.P17118370950001742862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A155640 n)

end

end A121213.P17118370950001742862

namespace A121213

/-- `xor(1, A155640(n))` -/
def P17118370950001742862.Spec : Prop :=
  ∀ n, P17118370950001742862.a n = A121213 n

end A121213

/-! ## A121213.P13264170576545941947

`record[A155640(col(n))-1]`
-/

namespace A121213.P13264170576545941947
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155640 (SequenceMachineLib.triCol n) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121213.P13264170576545941947

namespace A121213

/-- `record[A155640(col(n))-1]` -/
def P13264170576545941947.Spec : Prop :=
  ∀ n, P13264170576545941947.a n = A121213 n

end A121213

/-! ## A121213.P9638960254121824818

`abs(2*n-A121203(n))`
-/

namespace A121213.P9638960254121824818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(2 * n : ℤ) - A121203 n|

end

end A121213.P9638960254121824818

namespace A121213

/-- `abs(2*n-A121203(n))` -/
def P9638960254121824818.Spec : Prop :=
  ∀ n, P9638960254121824818.a n = A121213 n

end A121213

/-! ## A121213.P17917915338447221877

`2*(A121204(n)/2+n)`
-/

namespace A121213.P17917915338447221877
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  2 * ((A121204 n : ℚ) / 2 + (n : ℚ))

end

end A121213.P17917915338447221877

namespace A121213

/-- `2*(A121204(n)/2+n)` -/
def P17917915338447221877.Spec : Prop :=
  ∀ n, P17917915338447221877.a n = (A121213 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P17917915338447221877.correct : P17917915338447221877.Spec := by
  intro n
  simp only [A121213, Nat.add_sub_cancel, A121213.P17917915338447221877.a, A121213.P12174951734277892704.a, A121204, A121204.P1203383832111083492.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A121213

/-! ## A121213.P9145354332572184117

`∑{#}[n, C(n, #)*A248337(#)]`
-/

namespace A121213.P9145354332572184117
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A248337 k

end

end A121213.P9145354332572184117

namespace A121213

/-- `∑{#}[n, C(n, #)*A248337(#)]` -/
def P9145354332572184117.Spec : Prop :=
  ∀ n, P9145354332572184117.a n = A121213 n

end A121213

/-! ## A121213.P11423182802395420133

`abs(A000351(n)-A000420(n))`
-/

namespace A121213.P11423182802395420133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A000351 n - A000420 n|

end

end A121213.P11423182802395420133

namespace A121213

/-- `abs(A000351(n)-A000420(n))` -/
def P11423182802395420133.Spec : Prop :=
  ∀ n, P11423182802395420133.a n = A121213 n

end A121213

/-! ## A121213.P12612075404047752487

`abs(A024051(n)-A024077(n))`
-/

namespace A121213.P12612075404047752487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A024051 n - A024077 n|

end

end A121213.P12612075404047752487

namespace A121213

/-- `abs(A024051(n)-A024077(n))` -/
def P12612075404047752487.Spec : Prop :=
  ∀ n, P12612075404047752487.a n = A121213 n

end A121213

/-! ## A121213.P11740406152757712346

`abs(A034474(n)-A034491(n))`
-/

namespace A121213.P11740406152757712346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A034474 n - A034491 n|

end

end A121213.P11740406152757712346

namespace A121213

/-- `abs(A034474(n)-A034491(n))` -/
def P11740406152757712346.Spec : Prop :=
  ∀ n, P11740406152757712346.a n = A121213 n

end A121213

/-! ## A121213.P7406636443019811548

`abs(A001047(n)-A135163(n))`
-/

namespace A121213.P7406636443019811548
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A001047 n - A135163 n|

end

end A121213.P7406636443019811548

namespace A121213

/-- `abs(A001047(n)-A135163(n))` -/
def P7406636443019811548.Spec : Prop :=
  ∀ n, P7406636443019811548.a n = A121213 n

end A121213

/-! ## A121213.P6637909846028735316

`abs(A155588(n)-A155590(n))`
-/

namespace A121213.P6637909846028735316
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A155588 n - A155590 n|

end

end A121213.P6637909846028735316

namespace A121213

/-- `abs(A155588(n)-A155590(n))` -/
def P6637909846028735316.Spec : Prop :=
  ∀ n, P6637909846028735316.a n = A121213 n

end A121213

/-! ## A121213.P13937013740835956419

`∑[A055272(n)-A005054(n)]`
-/

namespace A121213.P13937013740835956419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055272 n - A005054 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121213.P13937013740835956419

namespace A121213

/-- `∑[A055272(n)-A005054(n)]` -/
def P13937013740835956419.Spec : Prop :=
  ∀ n, P13937013740835956419.a n = A121213 n

end A121213

/-! ## A121213.P12097347274714359118

`Δ[A023000(n)-A003463(n)]`
-/

namespace A121213.P12097347274714359118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023000 n - A003463 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A121213.P12097347274714359118

namespace A121213

/-- `Δ[A023000(n)-A003463(n)]` -/
def P12097347274714359118.Spec : Prop :=
  ∀ n, P12097347274714359118.a n = A121213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12097347274714359118.correct : P12097347274714359118.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121213] [A121213.P12097347274714359118.f1, A121213.P12097347274714359118.a, A121213.P12174951734277892704.a] [A003463, A003463.P9179413395597355560.a, A023000, A023000.P211291010459174643.a]

end A121213

/-! ## A121213.P11199670978201802540

`2*(A034494(n)-A034478(n))`
-/

namespace A121213.P11199670978201802540
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A034494 n - A034478 n)

end

end A121213.P11199670978201802540

namespace A121213

/-- `2*(A034494(n)-A034478(n))` -/
def P11199670978201802540.Spec : Prop :=
  ∀ n, P11199670978201802540.a n = A121213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11199670978201802540.correct : P11199670978201802540.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121213] [A121213.P11199670978201802540.a, A121213.P12174951734277892704.a] [A034478, A034478.P14299507060647208907.a, A034494, A034494.P6152540667453221608.a]

end A121213

/-! ## A121213.P9303346166456354254

`A074616(n+1)%A074616(n)`
-/

namespace A121213.P9303346166456354254
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074616 (n + 1)) (A074616 n)

end

end A121213.P9303346166456354254

namespace A121213

/-- `A074616(n+1)%A074616(n)` -/
def P9303346166456354254.Spec : Prop :=
  ∀ n, P9303346166456354254.a n = A121213 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9303346166456354254.correct : P9303346166456354254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121213] [A121213.P9303346166456354254.a, A121213.P12174951734277892704.a] [A074616, A074616.P1217150069312467191.a]

end A121213

/-! ## A121213.P1457851988422506852

`A074544(n)%A074539(n)`
-/

namespace A121213.P1457851988422506852
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A074544 n) (A074539 n)

end

end A121213.P1457851988422506852

namespace A121213

/-- `A074544(n)%A074539(n)` -/
def P1457851988422506852.Spec : Prop :=
  ∀ n, P1457851988422506852.a n = A121213 n

end A121213

/-! ## A121213.P2506833481620236924

`abs(A074563(n)-A074568(n))`
-/

namespace A121213.P2506833481620236924
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A074563 n - A074568 n|

end

end A121213.P2506833481620236924

namespace A121213

/-- `abs(A074563(n)-A074568(n))` -/
def P2506833481620236924.Spec : Prop :=
  ∀ n, P2506833481620236924.a n = A121213 n

end A121213

/-!
# A121214: Dimensions of the irreducible representations of the algebraic group SL4 (equivalently, simple Lie algebra of type A3) over the complex numbers, listed in increasing order.

The programs for A121214, there is no canonical definition to state claims against.
-/

/-! ## A121214.P13450996931835200701

`record[C(A334671(n+1), A054899(n))]`
-/

namespace A121214.P13450996931835200701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A334671 (n + 1)).toNat (A054899 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121214.P13450996931835200701

/-! ## A121214.P970448531895888661

`eq[A060862(A289832(n+1)), A308680(n)]`
-/

namespace A121214.P970448531895888661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060862 (A289832 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A308680 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A121214.P970448531895888661

/-! ## A121214.P18424736691492083861

`eq[A057077(A343297(n+4)), A070914(n)]`
-/

namespace A121214.P18424736691492083861
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (A343297 (n + 4)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070914 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A121214.P18424736691492083861

/-!
# A121216: a(1)=1, a(2) = 2; thereafter a(n) = the smallest positive integer which does not occur earlier in the sequence and which is coprime to a(n-2).

The programs for A121216, there is no canonical definition to state claims against.
-/

/-! ## A121216.P16553863903491364698

`A352935(1+n)+1+n`
-/

namespace A121216.P16553863903491364698
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352935 (1 + n) + 1 + (n : ℤ)

end

end A121216.P16553863903491364698

/-! ## A121216.P15064334340148167155

`A352933(n)+a(n-1)` with `a(0)=1`
-/

namespace A121216.P15064334340148167155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A352933 n + a (n - 1)

end

end A121216.P15064334340148167155

/-! ## A121216.P7085057431487271349

`∑[A352933(A028310(n))]`
-/

namespace A121216.P7085057431487271349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352933 (A028310 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121216.P7085057431487271349

/-! ## A121216.P14831549710171508964

`∑[a(A141747(n))*A352933(n)]` with `a(0)=1`
-/

namespace A121216.P14831549710171508964
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  f1 (A141747 n).toNat * A352933 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121216.P14831549710171508964

/-! ## A121216.P9113119644942398745

`∑[A352933(n+1)]+1-A352933(n+1)`
-/

namespace A121216.P9113119644942398745
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352933 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (1 - A352933 (n + 1))

end

end A121216.P9113119644942398745

/-! ## A121216.P11632371276214302099

`fo[A225047(n+1)-1]+1`
-/

namespace A121216.P11632371276214302099
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225047 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A121216.P11632371276214302099

/-! ## A121216.P10765549833322808896

`∑[A352933(A233583(n+1))]`
-/

namespace A121216.P10765549833322808896
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352933 (A233583 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121216.P10765549833322808896

/-!
# A121217: a(1)=1, a(2)=2, a(3)=3; for n > 3, a(n) is the smallest positive integer which does not occur earlier in the sequence and which is not coprime to a(n-2).

The programs for A121217, there is no canonical definition to state claims against.
-/

/-! ## A121217.P3409955838161843046

`fo[A256618(n+1)-1]+1`
-/

namespace A121217.P3409955838161843046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A256618 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A121217.P3409955838161843046

/-!
# A121218: a(n) = (n-th prime)th positive integer which is coprime to n.

The programs for A121218, there is no canonical definition to state claims against.
-/

/-! ## A121218.P6208637092885111257

`A126571(A072205(n+1)+n)`
-/

namespace A121218.P6208637092885111257
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A126571 (A072205 (n + 1) + (n : ℤ)).toNat

end

end A121218.P6208637092885111257

/-!
# A121220: Number of fixed hexagonal polygons (or benzenoids) with n cells.

The programs for A121220, there is no canonical definition to state claims against.
-/

/-! ## A121220.P13109717267065680646

`A001207(n+1)-A389191(n+1)`
-/

namespace A121220.P13109717267065680646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001207 (n + 1) - A389191 (n + 1)

end

end A121220.P13109717267065680646

/-! ## A121220.P1409176772038770994

`A094165(n+1)/(n+1)-A389191(n+1)`
-/

namespace A121220.P1409176772038770994
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A094165 (n + 1) : ℚ) / (n + 1 : ℚ) - (A389191 (n + 1) : ℚ)

end

end A121220.P1409176772038770994

/-! ## A121220.P7985250858839212361

`2*A212086(n+1)-A197958(n+1)-A389191(n+1)`
-/

namespace A121220.P7985250858839212361
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A212086 (n + 1) - A197958 (n + 1) - A389191 (n + 1)

end

end A121220.P7985250858839212361

/-!
# A121221: Number of degeneracies on the sets of N ordinary trees with p vertices.

The programs for A121221, there is no canonical definition to state claims against.
-/

/-! ## A121221.P13624953925093008670

`A331835(A000096(n!))`
-/

namespace A121221.P13624953925093008670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331835 (A000096 (Nat.factorial n)).toNat

end

end A121221.P13624953925093008670

/-! ## A121221.P16931123020655289324

`A316468(2*A316697(n+1))`
-/

namespace A121221.P16931123020655289324
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316468 (2 * A316697 (n + 1)).toNat

end

end A121221.P16931123020655289324

/-!
# A121222: Number of degeneracies on the sets of N ordinary trees with p vertices.

The programs for A121222, there is no canonical definition to state claims against.
-/

/-! ## A121222.P18099848102994796237

`A277945(n+1)+A125067(A095296(n+1))`
-/

namespace A121222.P18099848102994796237
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277945 (n + 1) + A125067 ((A095296 (n + 1)).toNat + 10)

end

end A121222.P18099848102994796237

/-!
# A121227: Number of labeled multigraphs with loops and with n edges and no vertex of degree 0.

The programs for A121227, there is no canonical definition to state claims against.
-/

/-! ## A121227.P6477557051642489784

`(ceil(sin(n)²)+1)*A121316(n)`
-/

namespace A121227.P6477557051642489784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (⌈Real.sin (n : ℝ) ^ 2⌉ + 1) * A121316 n

end

end A121227.P6477557051642489784

/-! ## A121227.P5810680737856341374

`(2-A000007(n))*A121316(n)`
-/

namespace A121227.P5810680737856341374
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A000007 n) * A121316 n

end

end A121227.P5810680737856341374

/-! ## A121227.P12875054914131911434

`2*A121316(n)-A063524(3*n+1)`
-/

namespace A121227.P12875054914131911434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A121316 n - A063524 (3 * n + 1)

end

end A121227.P12875054914131911434

/-! ## A121227.P6778869876215365452

`(2-C(n, xor(3, A037790(n+1))))*A121316(n)`
-/

namespace A121227.P6778869876215365452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - (Nat.choose n (Int.xor 3 (A037790 (n + 1))).toNat : ℤ)) * A121316 n

end

end A121227.P6778869876215365452

/-! ## A121227.P3943044621203157462

`A014963(A001316(n))*A121316(n)`
-/

namespace A121227.P3943044621203157462
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001316 n).toNat * A121316 n

end

end A121227.P3943044621203157462

/-! ## A121227.P11918362686372773628

`A020639(A004277(n))*A121316(n)`
-/

namespace A121227.P11918362686372773628
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A004277 n).toNat * A121316 n

end

end A121227.P11918362686372773628

/-! ## A121227.P9033280521524777051

`A020639(A008574(n))*A121316(n)`
-/

namespace A121227.P9033280521524777051
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008574 n).toNat * A121316 n

end

end A121227.P9033280521524777051

/-! ## A121227.P17851801617905796941

`A020639(A046109(n))*A121316(n)`
-/

namespace A121227.P17851801617905796941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A046109 n).toNat * A121316 n

end

end A121227.P17851801617905796941

/-! ## A121227.P2115101787301513071

`A020639(A103517(n))*A121316(n)`
-/

namespace A121227.P2115101787301513071
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A103517 n).toNat * A121316 n

end

end A121227.P2115101787301513071

/-! ## A121227.P2752464098061642474

`A121316(n)*A173677(A077107(n))`
-/

namespace A121227.P2752464098061642474
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121316 n * A173677 (A077107 n).toNat

end

end A121227.P2752464098061642474

/-!
# A121228: Number of ways to write the numbers 1 through 3n on the faces of three n-sided dice, so that the 1st die beats the 2nd with probability > 1/2, the 2nd beats the 3rd with probability > 1/2 and the 3rd beats the 1st with probability > 1/2, and the first die contains the number 1.

The programs for A121228, there is no canonical definition to state claims against.
-/

/-! ## A121228.P6962968102817283235

`A003415(n)*A213407(A000262(n))`
-/

namespace A121228.P6962968102817283235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003415 n * A213407 (A000262 n).toNat

end

end A121228.P6962968102817283235

/-!
# A121229: Beginning with a(1) = 1 and a(2) = 2, a(n) is not equal to the product of two consecutive (distinct) earlier terms.

The programs for A121229, there is no canonical definition to state claims against.
-/

/-! ## A121229.P3671325405496869878

`floor(sqrt(A286290(n+1)))`
-/

namespace A121229.P3671325405496869878
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A286290 (n + 1))

end

end A121229.P3671325405496869878

/-! ## A121229.P14265706077924771298

`A286290(n)/a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A121229.P14265706077924771298
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n a =>
  (A286290 n : ℚ) / a (n - 1)

end

end A121229.P14265706077924771298

/-! ## A121229.P11818810618062926473

`comp[A286290(ceil(n/6)+2)-1]+1`
-/

namespace A121229.P11818810618062926473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286290 (⌈(n : ℚ) / 6⌉ + 2).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A121229.P11818810618062926473

/-! ## A121229.P4506383900846822674

`ceil(A286290(n+1)/A286291(n+1))`
-/

namespace A121229.P4506383900846822674
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A286290 (n + 1) : ℚ) / (A286291 (n + 1) : ℚ)⌉

end

end A121229.P4506383900846822674

/-! ## A121229.P13084278765190905882

`comp[A286290(n+1)%A286304(3*n+1)]`
-/

namespace A121229.P13084278765190905882
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A286290 (n + 1)) (A286304 (3 * n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A121229.P13084278765190905882

/-! ## A121229.P11326439047502717488

`A286291(n-gcd(a(n-1), A000040(n))+1)` with `a(0)=1`
-/

namespace A121229.P11326439047502717488
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A286291 ((n : ℤ) - (Int.gcd (a (n - 1)) (A000040 n) : ℤ) + 1).toNat

end

end A121229.P11326439047502717488

/-! ## A121229.P9120265525889992697

`lt[n, A064745(n+1)]+1`
-/

namespace A121229.P9120265525889992697
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064745 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1

end

end A121229.P9120265525889992697

/-! ## A121229.P16886600458116181660

`A064736(A004277(n))`
-/

namespace A121229.P16886600458116181660
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064736 (A004277 n).toNat

end

end A121229.P16886600458116181660

/-! ## A121229.P14556336245736868287

`floor(sqrt(A064736(Δ[n²])))`
-/

namespace A121229.P14556336245736868287
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A064736 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A121229.P14556336245736868287

/-! ## A121229.P14054971765113339142

`record[floor(sqrt(A064736(n+1)))]`
-/

namespace A121229.P14054971765113339142
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A064736 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121229.P14054971765113339142

/-! ## A121229.P14398583590044571968

`floor(sqrt(A064736(2*n+1)-n))`
-/

namespace A121229.P14398583590044571968
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A064736 (2 * n + 1) - (n : ℤ))

end

end A121229.P14398583590044571968

/-! ## A121229.P8217796628681746904

`record[A064736(n+2)]/A064736(2*(n+1))`
-/

namespace A121229.P8217796628681746904
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064736 (n + 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) : ℚ) / (A064736 (2 * (n + 1)) : ℚ)

end

end A121229.P8217796628681746904

/-! ## A121229.P12898738596294095625

`record[A064736(A093178(n))/A064736(n+1)]`
-/

namespace A121229.P12898738596294095625
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A064736 (A093178 n).toNat : ℚ) / (A064736 (n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121229.P12898738596294095625

/-!
# A121230: First Hadamard-Sylvester matrix self -similar matrix based on the Padovan/ Minimal Pisot 3 X 3 matrix as an 9 X 9 matrix: Characteristic Polynomial:1 - x - x^3 - x^4 - x^5 + 3 x^6 + 2 x^7 - x^9.

The programs for A121230, the canonical program `A121230.P14265443088859899044` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121230 has offset 1).

The definition of A121230 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121230.P2136870103760049930

`ogf((13x-8x^2+4x^3+2x^4-2x^5)/(1-x-x^2-x^3+x^4-x^5+x^6))`
-/

namespace A121230.P2136870103760049930
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 13, -8, 4, 2, -2] [1, -1, -1, -1, 1, -1, 1] n

end

end A121230.P2136870103760049930

namespace A121230

/-- `ogf((13x-8x^2+4x^3+2x^4-2x^5)/(1-x-x^2-x^3+x^4-x^5+x^6))` -/
def P2136870103760049930.Spec : Prop :=
  ∀ n, P2136870103760049930.a n = A121230 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P2136870103760049930.correct : P2136870103760049930.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121230, Nat.add_sub_cancel, A121230.P2136870103760049930.a, A121230.P14265443088859899044.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 6) _ _ (by simp)]
        simp only [show m + 6 - 1 = m + 5 by omega, show m + 5 < m + 6 by omega, show m + 6 - 2 = m + 4 by omega, show m + 4 < m + 6 by omega, show m + 6 - 3 = m + 3 by omega, show m + 3 < m + 6 by omega, show m + 6 - 4 = m + 2 by omega, show m + 2 < m + 6 by omega, show m + 6 - 5 = m + 1 by omega, show m + 1 < m + 6 by omega, show m + 6 - 6 = m by omega, show m < m + 6 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121230

/-! ## A121230.P14265443088859899044

`a(n-1)+a(n-2)+a(n-3)-a(n-4)+a(n-5)-a(n-6)` with `a(0)=0, a(1)=13, a(2)=5, a(3)=22, a(4)=42, a(5)=54`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121230

/-- `a(n-1)+a(n-2)+a(n-3)-a(n-4)+a(n-5)-a(n-6)` -/
def P14265443088859899044.Spec : Prop :=
  ∀ n, P14265443088859899044.a n = A121230 (n + 1)

theorem P14265443088859899044.correct : P14265443088859899044.Spec := by
  intro n
  simp only [A121230, Nat.add_sub_cancel]

end A121230

/-!
# A121231: Number of n X n binary matrices M (that is, real matrices with entries 0 and 1) such that M^2 is also a binary matrix.

The programs for A121231, there is no canonical definition to state claims against.
-/

/-! ## A121231.P14472850369137541861

`A213990(A179865(n+1))-floor(acot(n))`
-/

namespace A121231.P14472850369137541861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213990 (A179865 (n + 1)).toNat - ⌊SequenceMachineLib.acot (n : ℝ)⌋

end

end A121231.P14472850369137541861

/-! ## A121231.P11344312537570382860

`record[gcd(A144225(n+1), A213990(n+1))]`
-/

namespace A121231.P11344312537570382860
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A144225 (n + 1)) (A213990 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121231.P11344312537570382860

/-! ## A121231.P13691780911217509604

`A213990(A179865(n+1))-A058348(n)`
-/

namespace A121231.P13691780911217509604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A213990 (A179865 (n + 1)).toNat - A058348 n

end

end A121231.P13691780911217509604

/-! ## A121231.P6932334310167718571

`A213990(A179865(n+1))^A178487(n)`
-/

namespace A121231.P6932334310167718571
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A213990 (A179865 (n + 1)).toNat : ℚ) ^ (A178487 n : ℤ)

end

end A121231.P6932334310167718571

/-!
# A121233: Palindromes whose ten's complements are squares.

The programs for A121233, there is no canonical definition to state claims against.
-/

/-! ## A121233.P4792439549443668978

`filter[A051221(n+2), A136522(#)]`
-/

namespace A121233.P4792439549443668978
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051221 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A136522 (f1 j).toNat = 1) n)

end

end A121233.P4792439549443668978

/-! ## A121233.P1059686871150310389

`∩[A051221(n+1), A110751(n+1)]`
-/

namespace A121233.P1059686871150310389
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110751 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121233.P1059686871150310389

/-! ## A121233.P14077441426275840590

`∩[A051221(n+1), A147882(n+1)]`
-/

namespace A121233.P14077441426275840590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A147882 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121233.P14077441426275840590

/-! ## A121233.P13669265118177403813

`∩[A051221(n+1), A324988(n+1)]`
-/

namespace A121233.P13669265118177403813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051221 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A121233.P13669265118177403813

/-!
# A121235: Multiply-Add Recurrence Invariant (MARI) numbers.

The programs for A121235, there is no canonical definition to state claims against.
-/

/-! ## A121235.P6268441394463137971

`A007629(n+1)-A034336(A034336(n))`
-/

namespace A121235.P6268441394463137971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007629 (n + 1) - A034336 (A034336 n).toNat

end

end A121235.P6268441394463137971

/-! ## A121235.P17567929914330046367

`A007629(n+1)-A071648(A132105(n))`
-/

namespace A121235.P17567929914330046367
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007629 (n + 1) - A071648 (A132105 n).toNat

end

end A121235.P17567929914330046367

/-! ## A121235.P1470774377755707291

`A007629(n+1)-A325226(A000312(n))`
-/

namespace A121235.P1470774377755707291
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007629 (n + 1) - A325226 (A000312 n).toNat

end

end A121235.P1470774377755707291

/-!
# A121237: Partial sums of n^(n^3).

The programs for A121237, there is no canonical definition to state claims against.
-/

/-! ## A121237.P10293202216072150294

`∑[(n+1)^Δ[∑[n]²]]`
-/

namespace A121237.P10293202216072150294
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ 2

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ ((f2 (n + 1) : ℤ) - (f2 n : ℤ) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121237.P10293202216072150294

/-!
# A121238: a(n) = (-1)^(1+n+A088585(n)).

The programs for A121238, the canonical program `A121238.P10938906385621132598` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121238 has offset 0).

The definition of A121238 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088585, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A121238.P10938906385621132598

`(-1)^(1+n+A088585(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121238

/-- `(-1)^(1+n+A088585(n))` -/
def P10938906385621132598.Spec : Prop :=
  ∀ n, P10938906385621132598.a n = (A121238 n : ℚ)

end A121238

/-! ## A121238.P4447292549220474699

`Δ[xor(2*n-1, n)]%2`
-/

namespace A121238.P4447292549220474699
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor ((2 * n : ℤ) - 1) (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2

end

end A121238.P4447292549220474699

namespace A121238

/-- `Δ[xor(2*n-1, n)]%2` -/
def P4447292549220474699.Spec : Prop :=
  ∀ n, P4447292549220474699.a n = A121238 n

end A121238

/-! ## A121238.P8977511941034359914

`Δ[or(n, -(2*n))²]%2`
-/

namespace A121238.P8977511941034359914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (n : ℤ) (-(2 * n : ℤ)) ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) 2

end

end A121238.P8977511941034359914

namespace A121238

/-- `Δ[or(n, -(2*n))²]%2` -/
def P8977511941034359914.Spec : Prop :=
  ∀ n, P8977511941034359914.a n = A121238 n

end A121238

/-! ## A121238.P6064286923555910709

`-Δ[xor(n, -(2*n))]%2`
-/

namespace A121238.P6064286923555910709
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (n : ℤ) (-(2 * n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (-(f1 (n + 1) - f1 n)) 2

end

end A121238.P6064286923555910709

namespace A121238

/-- `-Δ[xor(n, -(2*n))]%2` -/
def P6064286923555910709.Spec : Prop :=
  ∀ n, P6064286923555910709.a n = A121238 n

end A121238

/-! ## A121238.P2439948137481489651

`(Δ[and(n, -(2*n))]+1)%2`
-/

namespace A121238.P2439948137481489651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) (-(2 * n : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n + 1) 2

end

end A121238.P2439948137481489651

namespace A121238

/-- `(Δ[and(n, -(2*n))]+1)%2` -/
def P2439948137481489651.Spec : Prop :=
  ∀ n, P2439948137481489651.a n = A121238 n

end A121238

/-! ## A121238.P15048391438094413490

`2*char[and(n, n-1)+n]-1`
-/

namespace A121238.P15048391438094413490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) ((n : ℤ) - 1) + (n : ℤ)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ) - 1

end

end A121238.P15048391438094413490

namespace A121238

/-- `2*char[and(n, n-1)+n]-1` -/
def P15048391438094413490.Spec : Prop :=
  ∀ n, P15048391438094413490.a n = A121238 n

end A121238

/-! ## A121238.P9609995272248417273

`or(1, -char[comp[and(n, n-1)+n]])`
-/

namespace A121238.P9609995272248417273
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (n : ℤ) ((n : ℤ) - 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A121238.P9609995272248417273

namespace A121238

/-- `or(1, -char[comp[and(n, n-1)+n]])` -/
def P9609995272248417273.Spec : Prop :=
  ∀ n, P9609995272248417273.a n = A121238 n

end A121238

/-! ## A121238.P7339249336631674735

`or(1, -char[or(n, n+1)+2+n])`
-/

namespace A121238.P7339249336631674735
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor n (n + 1) + 2 + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (-((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ))

end

end A121238.P7339249336631674735

namespace A121238

/-- `or(1, -char[or(n, n+1)+2+n])` -/
def P7339249336631674735.Spec : Prop :=
  ∀ n, P7339249336631674735.a n = A121238 n

end A121238

/-! ## A121238.P8516198287898041025

`∏[A121241(n)]`
-/

namespace A121238.P8516198287898041025
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121241 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A121238.P8516198287898041025

namespace A121238

/-- `∏[A121241(n)]` -/
def P8516198287898041025.Spec : Prop :=
  ∀ n, P8516198287898041025.a n = A121238 n

end A121238

/-! ## A121238.P4304850026512949597

`or(1, A112347(n))`
-/

namespace A121238.P4304850026512949597
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (A112347 n)

end

end A121238.P4304850026512949597

namespace A121238

/-- `or(1, A112347(n))` -/
def P4304850026512949597.Spec : Prop :=
  ∀ n, P4304850026512949597.a n = A121238 n

end A121238

/-! ## A121238.P7675963050662645829

`1-2*A038189(n)`
-/

namespace A121238.P7675963050662645829
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 2 * A038189 n

end

end A121238.P7675963050662645829

namespace A121238

/-- `1-2*A038189(n)` -/
def P7675963050662645829.Spec : Prop :=
  ∀ n, P7675963050662645829.a n = A121238 n

end A121238

/-! ## A121238.P12603800148656390204

`1-and(2, A300867(n))`
-/

namespace A121238.P12603800148656390204
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - Int.land 2 (A300867 n)

end

end A121238.P12603800148656390204

namespace A121238

/-- `1-and(2, A300867(n))` -/
def P12603800148656390204.Spec : Prop :=
  ∀ n, P12603800148656390204.a n = A121238 n

end A121238

/-! ## A121238.P8166001986912800417

`A034947(char[n²]+n)`
-/

namespace A121238.P8166001986912800417
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 ((if ∃ j, f1 j = n then 1 else 0) + n)

end

end A121238.P8166001986912800417

namespace A121238

/-- `A034947(char[n²]+n)` -/
def P8166001986912800417.Spec : Prop :=
  ∀ n, P8166001986912800417.a n = A121238 n

end A121238

/-! ## A121238.P3004199221944018027

`or(1, 2-A125047(n+1))`
-/

namespace A121238.P3004199221944018027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (2 - A125047 (n + 1))

end

end A121238.P3004199221944018027

namespace A121238

/-- `or(1, 2-A125047(n+1))` -/
def P3004199221944018027.Spec : Prop :=
  ∀ n, P3004199221944018027.a n = A121238 n

end A121238

/-! ## A121238.P12221117732524226878

`A034947(n)^a(n-1)` with `a(0)=1`
-/

namespace A121238.P12221117732524226878
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.rec [1] fun n a =>
  (A034947 n : ℝ) ^ (a (n - 1))

end

end A121238.P12221117732524226878

namespace A121238

/-- `A034947(n)^a(n-1)` -/
def P12221117732524226878.Spec : Prop :=
  ∀ n, P12221117732524226878.a n = (A121238 n : ℝ)

end A121238

/-! ## A121238.P13407043005250177659

`1-2*char[A091067(n+1)]`
-/

namespace A121238.P13407043005250177659
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091067 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ)

end

end A121238.P13407043005250177659

namespace A121238

/-- `1-2*char[A091067(n+1)]` -/
def P13407043005250177659.Spec : Prop :=
  ∀ n, P13407043005250177659.a n = A121238 n

end A121238

/-! ## A121238.P11867055779310820393

`1-2*char[A269363(n+1)]`
-/

namespace A121238.P11867055779310820393
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A269363 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - ((2 * (if ∃ j, f1 j = (n : ℤ) then 1 else 0) : ℕ) : ℤ)

end

end A121238.P11867055779310820393

namespace A121238

/-- `1-2*char[A269363(n+1)]` -/
def P11867055779310820393.Spec : Prop :=
  ∀ n, P11867055779310820393.a n = A121238 n

end A121238

/-! ## A121238.P17886540860058455607

`A112347(n*a(n-1)²)` with `a(0)=1`
-/

namespace A121238.P17886540860058455607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A112347 ((n : ℤ) * a (n - 1) ^ 2).toNat

end

end A121238.P17886540860058455607

namespace A121238

/-- `A112347(n*a(n-1)²)` -/
def P17886540860058455607.Spec : Prop :=
  ∀ n, P17886540860058455607.a n = A121238 n

end A121238

/-! ## A121238.P6440625222762031299

`A009531(A300867(n))`
-/

namespace A121238.P6440625222762031299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009531 (A300867 n).toNat

end

end A121238.P6440625222762031299

namespace A121238

/-- `A009531(A300867(n))` -/
def P6440625222762031299.Spec : Prop :=
  ∀ n, P6440625222762031299.a n = A121238 n

end A121238

/-! ## A121238.P6290683247999737068

`A400531(A245474(n))`
-/

namespace A121238.P6290683247999737068
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400531 (A245474 n).toNat

end

end A121238.P6290683247999737068

namespace A121238

/-- `A400531(A245474(n))` -/
def P6290683247999737068.Spec : Prop :=
  ∀ n, P6290683247999737068.a n = A121238 n

end A121238

/-!
# A121239: Decimal expansion of 10-e.

The programs for A121239, there is no canonical definition to state claims against.
-/

/-! ## A121239.P11210305165396324279

`9-A001113(n)`
-/

namespace A121239.P11210305165396324279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A001113 (n + 1)

end

end A121239.P11210305165396324279

/-! ## A121239.P5395983120391310322

`A187747(n)+A030644(n)`
-/

namespace A121239.P5395983120391310322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187747 n + A030644 (n + 1)

end

end A121239.P5395983120391310322

/-! ## A121239.P7594582223656332182

`A153805(n)+Δ[A001113(n)]`
-/

namespace A121239.P7594582223656332182
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001113 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153805 n + (f1 (n + 1) - f1 n)

end

end A121239.P7594582223656332182

/-! ## A121239.P4932212973111687546

`A000796(n)+9-A073212(n)`
-/

namespace A121239.P4932212973111687546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1) + (9 - A073212 n)

end

end A121239.P4932212973111687546

/-! ## A121239.P2047234402953346375

`9-(A091131(n)+A000007(n))`
-/

namespace A121239.P2047234402953346375
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - (A091131 (n + 1) + A000007 n)

end

end A121239.P2047234402953346375

/-! ## A121239.P2548406391669886523

`7-A023444(A000796(n)-A187747(n))`
-/

namespace A121239.P2548406391669886523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  7 - A023444 (A000796 (n + 1) - A187747 n).toNat

end

end A121239.P2548406391669886523

/-! ## A121239.P6386236137116696183

`A153805(n)+Δ[A000796(n)-A187747(n)]`
-/

namespace A121239.P6386236137116696183
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000796 (n + 1) - A187747 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153805 n + (f1 (n + 1) - f1 n)

end

end A121239.P6386236137116696183

/-! ## A121239.P2683852952784389502

`9-(A228239(n+1)+A231325(n+1)-A000796(n))`
-/

namespace A121239.P2683852952784389502
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - (A228239 (n + 1) + (A231325 (n + 1) - A000796 (n + 1)))

end

end A121239.P2683852952784389502

/-! ## A121239.P744840340110401894

`9-A110779(Δ[n²])`
-/

namespace A121239.P744840340110401894
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A110779 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A121239.P744840340110401894

/-! ## A121239.P5240803980614224170

`9-A001355(2*(1+n))`
-/

namespace A121239.P5240803980614224170
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A001355 (2 * (1 + n))

end

end A121239.P5240803980614224170

/-! ## A121239.P18056341128366302993

`dr(A110779(2*n+1)-9)`
-/

namespace A121239.P18056341128366302993
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A110779 (2 * n + 1) - 9)

end

end A121239.P18056341128366302993

/-! ## A121239.P15937820179889015437

`9-A001355(n+2+n)%17`
-/

namespace A121239.P15937820179889015437
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - Int.tmod (A001355 (n + 2 + n)) 17

end

end A121239.P15937820179889015437

/-! ## A121239.P15788899417670167892

`9-A078424(2+3*n)`
-/

namespace A121239.P15788899417670167892
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  9 - A078424 (2 + 3 * n)

end

end A121239.P15788899417670167892

/-! ## A121239.P10951032873914104278

`a(n-1)-A095942(n)` with `a(0)=7`
-/

namespace A121239.P10951032873914104278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [7] fun n a =>
  a (n - 1) - A095942 n

end

end A121239.P10951032873914104278

/-! ## A121239.P16388219110281687443

`A153805(n)+A095942(n+1)`
-/

namespace A121239.P16388219110281687443
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153805 n + A095942 (n + 1)

end

end A121239.P16388219110281687443

/-!
# A121240: Numerator of sum_{k=1..n} 1/2^prime(k).

The programs for A121240, the canonical program `A121240.P5910405895771289228` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121240 has offset 1).

The definition of A121240 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121240.P5910405895771289228

`A072762(A000040(n+1))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A121240

/-- `A072762(A000040(n+1))` -/
def P5910405895771289228.Spec : Prop :=
  ∀ n, P5910405895771289228.a n = A121240 (n + 1)

theorem P5910405895771289228.correct : P5910405895771289228.Spec := by
  intro n
  simp only [A121240, Nat.add_sub_cancel]

end A121240

/-! ## A121240.P1758003692117560855

`A072762(p?[comp[n²]])`
-/

namespace A121240.P1758003692117560855
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A072762 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A121240.P1758003692117560855

namespace A121240

/-- `A072762(p?[comp[n²]])` -/
def P1758003692117560855.Spec : Prop :=
  ∀ n, P1758003692117560855.a n = A121240 (n + 1)

end A121240

/-! ## A121240.P17736748116483005583

`1/2*(n+1+∑{#}[A000040(n+1)-1, 2^(A000040(n+1)-(#+1))*A000720(#+1)])`
-/

namespace A121240.P17736748116483005583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (1 : ℚ) / 2 * ((n + 1 : ℚ) + ∑ k ∈ Finset.range (f1 n + 1).toNat, (2 : ℚ) ^ (A000040 (n + 1) - (k + 1 : ℤ) : ℤ) * (A000720 (k + 1) : ℚ))

end

end A121240.P17736748116483005583

namespace A121240

/-- `1/2*(n+1+∑{#}[A000040(n+1)-1, 2^(A000040(n+1)-(#+1))*A000720(#+1)])` -/
def P17736748116483005583.Spec : Prop :=
  ∀ n, P17736748116483005583.a n = (A121240 (n + 1) : ℚ)

end A121240

/-!
# A121241: Change 0 to -1 in A090678.

The programs for A121241, the canonical program `A121241.P15878834596494796512` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121241 has offset 0).

The definition of A121241 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A088567, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A121241.P15878834596494796512

`(-1)^(1+A088567(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121241

/-- `(-1)^(1+A088567(n))` -/
def P15878834596494796512.Spec : Prop :=
  ∀ n, P15878834596494796512.a n = (A121241 n : ℚ)

end A121241

/-! ## A121241.P6243191667268632949

`-(a(n-2)*a(floor(n/2)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A121241.P6243191667268632949
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  -(a (n - 2) * a ⌊(n : ℚ) / 2⌋.toNat)

end

end A121241.P6243191667268632949

namespace A121241

/-- `-(a(n-2)*a(floor(n/2)))` -/
def P6243191667268632949.Spec : Prop :=
  ∀ n, P6243191667268632949.a n = A121241 n

end A121241

/-! ## A121241.P10804986482604553510

`1-abs(a(n-2)+a(floor(n/2)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A121241.P10804986482604553510
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  1 - |a (n - 2) + a ⌊(n : ℚ) / 2⌋.toNat|

end

end A121241.P10804986482604553510

namespace A121241

/-- `1-abs(a(n-2)+a(floor(n/2)))` -/
def P10804986482604553510.Spec : Prop :=
  ∀ n, P10804986482604553510.a n = A121241 n

end A121241

/-! ## A121241.P460427581008018469

`1-dr(a(n-2)+a(floor(n/2)))` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A121241.P460427581008018469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  1 - (SequenceMachineLib.digitalRoot (a (n - 2) + a ⌊(n : ℚ) / 2⌋.toNat) : ℤ)

end

end A121241.P460427581008018469

namespace A121241

/-- `1-dr(a(n-2)+a(floor(n/2)))` -/
def P460427581008018469.Spec : Prop :=
  ∀ n, P460427581008018469.a n = A121241 n

end A121241

/-! ## A121241.P12973129722229208927

`char[1]-a(floor(n/2))*a(n-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A121241.P12973129722229208927
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ) - a ⌊(n : ℚ) / 2⌋.toNat * a (n - 2)

end

end A121241.P12973129722229208927

namespace A121241

/-- `char[1]-a(floor(n/2))*a(n-2)` -/
def P12973129722229208927.Spec : Prop :=
  ∀ n, P12973129722229208927.a n = A121241 n

end A121241

/-! ## A121241.P3491171796809986804

`a(∑[n]%n)*a(n-1)/(-1)^n` with `a(0)=1, a(1)=1`
-/

namespace A121241.P3491171796809986804
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 1] fun n a =>
  a ((∑ j ∈ Finset.range (n + 1), f1 j) % n) * a (n - 1) / ((-1) ^ n : ℚ)

end

end A121241.P3491171796809986804

namespace A121241

/-- `a(∑[n]%n)*a(n-1)/(-1)^n` -/
def P3491171796809986804.Spec : Prop :=
  ∀ n, P3491171796809986804.a n = (A121241 n : ℚ)

end A121241

/-! ## A121241.P14557701896940684024

`(1-(a(n-2)+a(floor(n/2)))^4)%2` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A121241.P14557701896940684024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  Int.tmod (1 - (a (n - 2) + a ⌊(n : ℚ) / 2⌋.toNat) ^ 4) 2

end

end A121241.P14557701896940684024

namespace A121241

/-- `(1-(a(n-2)+a(floor(n/2)))^4)%2` -/
def P14557701896940684024.Spec : Prop :=
  ∀ n, P14557701896940684024.a n = A121241 n

end A121241

/-! ## A121241.P8968026857206845387

`1-(a(n-2)+a(floor(n/2)))*a(n-2)` with `a(0)=1, a(1)=1, a(2)=1`
-/

namespace A121241.P8968026857206845387
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1] fun n a =>
  1 - (a (n - 2) + a ⌊(n : ℚ) / 2⌋.toNat) * a (n - 2)

end

end A121241.P8968026857206845387

namespace A121241

/-- `1-(a(n-2)+a(floor(n/2)))*a(n-2)` -/
def P8968026857206845387.Spec : Prop :=
  ∀ n, P8968026857206845387.a n = A121241 n

end A121241

/-! ## A121241.P12801913844780273672

`round(sin(exp(A006464(n))))`
-/

namespace A121241.P12801913844780273672
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sin (Real.exp (A006464 n : ℝ)))

end

end A121241.P12801913844780273672

namespace A121241

/-- `round(sin(exp(A006464(n))))` -/
def P12801913844780273672.Spec : Prop :=
  ∀ n, P12801913844780273672.a n = A121241 n

end A121241

/-! ## A121241.P17052693453875430715

`2*A090678(n)-1`
-/

namespace A121241.P17052693453875430715
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090678 n - 1

end

end A121241.P17052693453875430715

namespace A121241

/-- `2*A090678(n)-1` -/
def P17052693453875430715.Spec : Prop :=
  ∀ n, P17052693453875430715.a n = A121241 n

end A121241

/-! ## A121241.P8839775198075619151

`-(-1)^A298414(n)`
-/

namespace A121241.P8839775198075619151
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  -((-1 : ℚ) ^ (A298414 n : ℤ))

end

end A121241.P8839775198075619151

namespace A121241

/-- `-(-1)^A298414(n)` -/
def P8839775198075619151.Spec : Prop :=
  ∀ n, P8839775198075619151.a n = (A121241 n : ℚ)

end A121241

/-! ## A121241.P2978345227687034865

`ratio[A121238(abs(1-n))]`
-/

namespace A121241.P2978345227687034865
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121238 |1 - (n : ℤ)|.toNat

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℚ) / (f1 n : ℚ)

end

end A121241.P2978345227687034865

namespace A121241

/-- `ratio[A121238(abs(1-n))]` -/
def P2978345227687034865.Spec : Prop :=
  ∀ n, P2978345227687034865.a n = (A121241 n : ℚ)

end A121241

/-! ## A121241.P13460171644071424242

`round(cos((A004200(n)/2)²))`
-/

namespace A121241.P13460171644071424242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.cos (((A004200 n : ℚ) / 2) ^ 2 : ℝ))

end

end A121241.P13460171644071424242

namespace A121241

/-- `round(cos((A004200(n)/2)²))` -/
def P13460171644071424242.Spec : Prop :=
  ∀ n, P13460171644071424242.a n = A121241 n

end A121241

/-! ## A121241.P7551490495983569255

`A121238(C(n, 2))`
-/

namespace A121241.P7551490495983569255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121238 (Nat.choose n 2)

end

end A121241.P7551490495983569255

namespace A121241

/-- `A121238(C(n, 2))` -/
def P7551490495983569255.Spec : Prop :=
  ∀ n, P7551490495983569255.a n = A121241 n

end A121241

/-! ## A121241.P12494859571396080967

`1-2*A038189(C(n, 2))`
-/

namespace A121241.P12494859571396080967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - 2 * A038189 (Nat.choose n 2)

end

end A121241.P12494859571396080967

namespace A121241

/-- `1-2*A038189(C(n, 2))` -/
def P12494859571396080967.Spec : Prop :=
  ∀ n, P12494859571396080967.a n = A121241 n

end A121241

/-! ## A121241.P16595675233992811941

`2-A099545(abs(∑[1-n])+1)`
-/

namespace A121241.P16595675233992811941
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 - A099545 (|∑ j ∈ Finset.range (n + 1), f1 j| + 1).toNat

end

end A121241.P16595675233992811941

namespace A121241

/-- `2-A099545(abs(∑[1-n])+1)` -/
def P16595675233992811941.Spec : Prop :=
  ∀ n, P16595675233992811941.a n = A121241 n

end A121241

/-! ## A121241.P11067487526608308907

`lcm(2, A110036(n))-1`
-/

namespace A121241.P11067487526608308907
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Int.lcm 2 (A110036 n) : ℤ) - 1

end

end A121241.P11067487526608308907

namespace A121241

/-- `lcm(2, A110036(n))-1` -/
def P11067487526608308907.Spec : Prop :=
  ∀ n, P11067487526608308907.a n = A121241 n

end A121241

/-! ## A121241.P8789642578663976144

`A062157(A088567(n))`
-/

namespace A121241.P8789642578663976144
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062157 (A088567 n).toNat

end

end A121241.P8789642578663976144

namespace A121241

/-- `A062157(A088567(n))` -/
def P8789642578663976144.Spec : Prop :=
  ∀ n, P8789642578663976144.a n = A121241 n

end A121241

/-! ## A121241.P17464152378476734042

`A165326(A242634(n))`
-/

namespace A121241.P17464152378476734042
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165326 (A242634 n).toNat

end

end A121241.P17464152378476734042

namespace A121241

/-- `A165326(A242634(n))` -/
def P17464152378476734042.Spec : Prop :=
  ∀ n, P17464152378476734042.a n = A121241 n

end A121241

/-! ## A121241.P6615959301397373153

`A034947(A103505(n))`
-/

namespace A121241.P6615959301397373153
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034947 (A103505 n).toNat

end

end A121241.P6615959301397373153

namespace A121241

/-- `A034947(A103505(n))` -/
def P6615959301397373153.Spec : Prop :=
  ∀ n, P6615959301397373153.a n = A121241 n

end A121241

/-!
# A121242: Number of 2's in first n primes.

The programs for A121242, the canonical program `A121242.P521193072759192962` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121242 has offset 1).

The definition of A121242 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121242.P521193072759192962

`∑[A085976(1+n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A121242

/-- `∑[A085976(1+n)]` -/
def P521193072759192962.Spec : Prop :=
  ∀ n, P521193072759192962.a n = A121242 (n + 1)

theorem P521193072759192962.correct : P521193072759192962.Spec := by
  intro n
  simp only [A121242, Nat.add_sub_cancel]

end A121242

/-! ## A121242.P861635586148535891

`A085976(n+1)+a(n-1)` with `a(0)=1`
-/

namespace A121242.P861635586148535891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A085976 (n + 1) + a (n - 1)

end

end A121242.P861635586148535891

namespace A121242

/-- `A085976(n+1)+a(n-1)` -/
def P861635586148535891.Spec : Prop :=
  ∀ n, P861635586148535891.a n = A121242 (n + 1)

end A121242

/-! ## A121242.P3121596194836789031

`∑[∑{digits}[A000040(n+1), val(#+6, 8)]]`
-/

namespace A121242.P3121596194836789031
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => SequenceMachineLib.valuation (x + 6) 8).sum

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121242.P3121596194836789031

namespace A121242

/-- `∑[∑{digits}[A000040(n+1), val(#+6, 8)]]` -/
def P3121596194836789031.Spec : Prop :=
  ∀ n, (P3121596194836789031.a n : ℤ) = A121242 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3121596194836789031.correct : P3121596194836789031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121242] [A121242.P3121596194836789031.f2, A121242.P3121596194836789031.f1, A121242.P3121596194836789031.a, A121242.P521193072759192962.f1, A121242.P521193072759192962.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A085976, A085976.P1251456992592572292.f1, A085976.P1251456992592572292.a]

end A121242

/-! ## A121242.P8242447128354204136

`∑[A316863(Δ[A007504(n)])]`
-/

namespace A121242.P8242447128354204136
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121242.P8242447128354204136

namespace A121242

/-- `∑[A316863(Δ[A007504(n)])]` -/
def P8242447128354204136.Spec : Prop :=
  ∀ n, P8242447128354204136.a n = A121242 (n + 1)

end A121242

/-! ## A121242.P15820793137108014703

`∑[A102683(A171051(n+1))]`
-/

namespace A121242.P15820793137108014703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102683 (A171051 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121242.P15820793137108014703

namespace A121242

/-- `∑[A102683(A171051(n+1))]` -/
def P15820793137108014703.Spec : Prop :=
  ∀ n, P15820793137108014703.a n = A121242 (n + 1)

end A121242

/-! ## A121242.P1637444254978034937

`∑[A316863(A000040(1+n))]`
-/

namespace A121242.P1637444254978034937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (A000040 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121242.P1637444254978034937

namespace A121242

/-- `∑[A316863(A000040(1+n))]` -/
def P1637444254978034937.Spec : Prop :=
  ∀ n, P1637444254978034937.a n = A121242 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1637444254978034937.correct : P1637444254978034937.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121242] [A121242.P1637444254978034937.f1, A121242.P1637444254978034937.a, A121242.P521193072759192962.f1, A121242.P521193072759192962.a] [A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A085976, A085976.P1251456992592572292.f1, A085976.P1251456992592572292.a, A316863, A316863.P15105122366995460425.f1, A316863.P15105122366995460425.a]

end A121242

/-! ## A121242.P7686808559478552584

`∑[A316863(p?[A091203(n)])]`
-/

namespace A121242.P7686808559478552584
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091203 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316863 (f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121242.P7686808559478552584

namespace A121242

/-- `∑[A316863(p?[A091203(n)])]` -/
def P7686808559478552584.Spec : Prop :=
  ∀ n, P7686808559478552584.a n = A121242 (n + 1)

end A121242

/-!
# A121243: Primes of the form 4*x^2 + 4*x*y + 9*y^2.

The programs for A121243, there is no canonical definition to state claims against.
-/

/-! ## A121243.P4269912993088448565

`p?[A004768(eq[1, A286813(n)])]`
-/

namespace A121243.P4269912993088448565
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286813 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004768 (SequenceMachineLib.nth (fun j => (f2 j : ℤ) = f3 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A121243.P4269912993088448565

/-! ## A121243.P16990806524933393419

`p?[A004768(n)*A286813(n)]`
-/

namespace A121243.P16990806524933393419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004768 n * A286813 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A121243.P16990806524933393419

/-! ## A121243.P7389294025341095445

`eq[A028597(n), A048785(n)]`
-/

namespace A121243.P7389294025341095445
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028597 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048785 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A121243.P7389294025341095445

/-! ## A121243.P4805458120470889543

`p?[A014681(A004768(n)+A286813(n)%3)]`
-/

namespace A121243.P4805458120470889543
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014681 (A004768 n + Int.tmod (A286813 n) 3).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A121243.P4805458120470889543

/-! ## A121243.P8373221480787810819

`∪[A325068(n+1), A325070(n+1)]`
-/

namespace A121243.P8373221480787810819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325068 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325070 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A121243.P8373221480787810819

/-!
# A121244: Number of score vectors for tournaments on n nodes that do not determine the tournament uniquely.

The programs for A121244, there is no canonical definition to state claims against.
-/

/-! ## A121244.P16592295673393801451

`A000571(n+1)-A000570(n+1)`
-/

namespace A121244.P16592295673393801451
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1) - A000570 (n + 1)

end

end A121244.P16592295673393801451

/-! ## A121244.P7707406057583815543

`A000571(n+1)+A121272(n+1)-A000568(n+1)`
-/

namespace A121244.P7707406057583815543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1) + (A121272 (n + 1) - A000568 (n + 1))

end

end A121244.P7707406057583815543

/-! ## A121244.P12384507506480841711

`A000571(n+1)-(A350912(A179865(n+2))-A121272(n+1))`
-/

namespace A121244.P12384507506480841711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1) - (A350912 (A179865 (n + 2)).toNat - A121272 (n + 1))

end

end A121244.P12384507506480841711

/-! ## A121244.P16642346899076466441

`A000571(n+1)-A216256(A159035(n)+n%3*floor(n/3))`
-/

namespace A121244.P16642346899076466441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1) - A216256 (A159035 n + ((n % 3 : ℕ) : ℤ) * ⌊(n : ℚ) / 3⌋).toNat

end

end A121244.P16642346899076466441

/-! ## A121244.P13741472705311454607

`A000571(n+1)-A000194(A121832(3*n+1))`
-/

namespace A121244.P13741472705311454607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000571 (n + 1) - A000194 (A121832 (3 * n + 1)).toNat

end

end A121244.P13741472705311454607

/-!
# A121245: (Floor(n*Pi))^n.

The programs for A121245, the canonical program `A121245.P458030698565162847` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121245 has offset 1).

The definition of A121245 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor((n+1)*π)^(n+1)` (program `A121245.P458030698565162847`, by `A121245.P458030698565162847.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121245.P458030698565162847

`floor((n+1)*π)^(n+1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121245

/-- `floor((n+1)*π)^(n+1)` -/
def P458030698565162847.Spec : Prop :=
  ∀ n, P458030698565162847.a n = A121245 (n + 1)

theorem P458030698565162847.correct : P458030698565162847.Spec := by
  intro n
  simp only [A121245, Nat.add_sub_cancel]

end A121245

/-! ## A121245.P12726900464377796630

`A022844(n+1)^n*A022844(n+1)`
-/

namespace A121245.P12726900464377796630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022844 (n + 1) ^ n * A022844 (n + 1)

end

end A121245.P12726900464377796630

namespace A121245

/-- `A022844(n+1)^n*A022844(n+1)` -/
def P12726900464377796630.Spec : Prop :=
  ∀ n, P12726900464377796630.a n = A121245 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12726900464377796630.correct : P12726900464377796630.Spec := by
  intro n
  simp only [A121245, Nat.add_sub_cancel, A121245.P12726900464377796630.a, A121245.P458030698565162847.a, A022844, A022844.P11976428228251050705.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A121245

/-! ## A121245.P5768104108776924635

`A127451(n+1)*A127451(n+1)^n`
-/

namespace A121245.P5768104108776924635
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127451 (n + 1) * A127451 (n + 1) ^ n

end

end A121245.P5768104108776924635

namespace A121245

/-- `A127451(n+1)*A127451(n+1)^n` -/
def P5768104108776924635.Spec : Prop :=
  ∀ n, P5768104108776924635.a n = A121245 (n + 1)

end A121245

/-!
# A121246: a(n) = ceiling((Pi^n)*(e^n)).

The programs for A121246, the canonical program `A121246.P2904966610793274833` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121246 has offset 1).

The definition of A121246 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 107 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121246.P15116356691357612447

`ceil((π*e)^(n+1))`
-/

namespace A121246.P15116356691357612447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.pi * Real.exp 1) ^ (n + 1)⌉

end

end A121246.P15116356691357612447

namespace A121246

/-- `ceil((π*e)^(n+1))` -/
def P15116356691357612447.Spec : Prop :=
  ∀ n, P15116356691357612447.a n = A121246 (n + 1)

end A121246

/-! ## A121246.P2904966610793274833

`A062541(1+n)+1`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121246

/-- `A062541(1+n)+1` -/
def P2904966610793274833.Spec : Prop :=
  ∀ n, P2904966610793274833.a n = A121246 (n + 1)

theorem P2904966610793274833.correct : P2904966610793274833.Spec := by
  intro n
  simp only [A121246, Nat.add_sub_cancel]

end A121246

/-!
# A121247: Floor((Pi*n)^n).

The programs for A121247, there is no canonical definition to state claims against.
-/

/-! ## A121247.P16087743105134865028

`floor((π*(n+1))^(n+1))`
-/

namespace A121247.P16087743105134865028
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.pi * (n + 1 : ℝ)) ^ (n + 1)⌋

end

end A121247.P16087743105134865028

/-! ## A121247.P316313354687239439

`A121276(1+n)-1`
-/

namespace A121247.P316313354687239439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121276 (1 + n) - 1

end

end A121247.P316313354687239439

/-! ## A121247.P17187260752979885685

`record[A121276(A133310(n))-1]`
-/

namespace A121247.P17187260752979885685
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121276 (A133310 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121247.P17187260752979885685

/-!
# A121248: Numbers k such that the sum of the first 2^k primes is a prime.

The programs for A121248, there is no canonical definition to state claims against.
-/

/-! ## A121248.P5410804719416268178

`record[and(A009994(3*n+1), A101200(n+1))]`
-/

namespace A121248.P5410804719416268178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A009994 (3 * n + 1)) (A101200 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121248.P5410804719416268178

/-! ## A121248.P1525091357614826629

`(A052938(A060142(2*n+1))²+n+1)%A299995(2*(n+1))`
-/

namespace A121248.P1525091357614826629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A052938 (A060142 (2 * n + 1)).toNat ^ 2 + (n + 1 : ℤ)) (A299995 (2 * (n + 1)))

end

end A121248.P1525091357614826629

/-!
# A121250: Numbers n such that n^2 + 14 is prime.

The programs for A121250, there is no canonical definition to state claims against.
-/

/-! ## A121250.P14536017803548417280

`sqrt(A243449(1+n)-14)`
-/

namespace A121250.P14536017803548417280
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A243449 (1 + n) - 14 : ℝ)

end

end A121250.P14536017803548417280

/-! ## A121250.P17997005681173196978

`root(A243449(n+1)-14, 2)`
-/

namespace A121250.P17997005681173196978
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A243449 (n + 1) - 14 : ℝ) ^ (1 / (2 : ℝ))

end

end A121250.P17997005681173196978

/-! ## A121250.P13693495071080411158

`A159075(n+1)+floor(sqrt(A243449(n+1)))`
-/

namespace A121250.P13693495071080411158
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A159075 (n + 1) + Int.sqrt (A243449 (n + 1))

end

end A121250.P13693495071080411158

/-! ## A121250.P10251853781298636598

`A016945(A121817(n+1))`
-/

namespace A121250.P10251853781298636598
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016945 (A121817 (n + 1)).toNat

end

end A121250.P10251853781298636598

/-! ## A121250.P1015975468455718455

`A079945(A079945(3*A121817(n+1)))`
-/

namespace A121250.P1015975468455718455
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079945 (A079945 (3 * A121817 (n + 1)).toNat).toNat

end

end A121250.P1015975468455718455

/-! ## A121250.P1585555674845992259

`A029579(floor(sqrt(A243449(n+1))))`
-/

namespace A121250.P1585555674845992259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029579 (Int.sqrt (A243449 (n + 1))).toNat

end

end A121250.P1585555674845992259

/-!
# A121251: Number of labeled graphs without isolated vertices and with n edges.

The programs for A121251, there is no canonical definition to state claims against.
-/

/-! ## A121251.P5476799676206777694

`ceil(A173219(n)/2)`
-/

namespace A121251.P5476799676206777694
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A173219 n : ℚ) / 2⌉

end

end A121251.P5476799676206777694

/-! ## A121251.P5495047823662000029

`ceil(A265937(n)/4)`
-/

namespace A121251.P5495047823662000029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A265937 n : ℚ) / 4⌉

end

end A121251.P5495047823662000029

/-! ## A121251.P13688845008290005094

`A331277(∑[n+2]+3)`
-/

namespace A121251.P13688845008290005094
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331277 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A121251.P13688845008290005094

/-! ## A121251.P16925058090225485760

`A173219(A028310(n))/2`
-/

namespace A121251.P16925058090225485760
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173219 (A028310 n).toNat : ℚ) / 2

end

end A121251.P16925058090225485760

/-! ## A121251.P17293985967902075080

`A173219(n)/(A057427(n)+1)`
-/

namespace A121251.P17293985967902075080
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173219 n : ℚ) / (A057427 n + 1 : ℚ)

end

end A121251.P17293985967902075080

/-!
# A121252: Number of labeled digraphs without isolated vertices and with n arcs.

The programs for A121252, there is no canonical definition to state claims against.
-/

/-! ## A121252.P10814176519667187088

`ceil(A173218(n)/2)`
-/

namespace A121252.P10814176519667187088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A173218 n : ℚ) / 2⌉

end

end A121252.P10814176519667187088

/-! ## A121252.P14157132689490605178

`A173218(n)/A040000(n)`
-/

namespace A121252.P14157132689490605178
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173218 n : ℚ) / (A040000 n : ℚ)

end

end A121252.P14157132689490605178

/-! ## A121252.P1407917914042515647

`A173218(n)/A029653(A000217(n))`
-/

namespace A121252.P1407917914042515647
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173218 n : ℚ) / (A029653 (A000217 n).toNat : ℚ)

end

end A121252.P1407917914042515647

/-! ## A121252.P13710407759325645964

`A173218(n)/A014963(A062383(n))`
-/

namespace A121252.P13710407759325645964
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A173218 n : ℚ) / (A014963 (A062383 n).toNat : ℚ)

end

end A121252.P13710407759325645964

/-!
# A121253: a(n) = a(n-1)*a(n-3)+1 with a(0)=a(1)=a(2)=0.

The programs for A121253, the canonical program `A121253.P13329130382805795486` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121253 has offset 0).

The definition of A121253 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(n-3)+1` (program `A121253.P13329130382805795486`, by `A121253.P13329130382805795486.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121253.P13329130382805795486

`a(n-1)*a(n-3)+1` with `a(0)=0, a(1)=0, a(2)=0`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121253

/-- `a(n-1)*a(n-3)+1` -/
def P13329130382805795486.Spec : Prop :=
  ∀ n, (P13329130382805795486.a n : ℤ) = A121253 n

theorem P13329130382805795486.correct : P13329130382805795486.Spec := by
  intro n
  simp only [A121253]

end A121253

/-! ## A121253.P15016961950440952954

`1-floor(-a(n-1))*a(n-3)` with `a(0)=0, a(1)=0, a(2)=0`

`floor` is left out, it is the identity on integers.
-/

namespace A121253.P15016961950440952954
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  1 - (-a (n - 1)) * a (n - 3)

end

end A121253.P15016961950440952954

namespace A121253

/-- `1-floor(-a(n-1))*a(n-3)` -/
def P15016961950440952954.Spec : Prop :=
  ∀ n, P15016961950440952954.a n = A121253 n

end A121253

/-! ## A121253.P17472902958553288522

`1-round(-a(n-1))*a(n-3)` with `a(0)=0, a(1)=0, a(2)=0`

`round` is left out, it is the identity on integers.
-/

namespace A121253.P17472902958553288522
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  1 - (-a (n - 1)) * a (n - 3)

end

end A121253.P17472902958553288522

namespace A121253

/-- `1-round(-a(n-1))*a(n-3)` -/
def P17472902958553288522.Spec : Prop :=
  ∀ n, P17472902958553288522.a n = A121253 n

end A121253

/-! ## A121253.P8954861437826653357

`-xor(a(n-3)*a(n-1), -1)` with `a(0)=0, a(1)=0, a(2)=0`
-/

namespace A121253.P8954861437826653357
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 0, 0] fun n a =>
  -Int.xor (a (n - 3) * a (n - 1)) (-1)

end

end A121253.P8954861437826653357

namespace A121253

/-- `-xor(a(n-3)*a(n-1), -1)` -/
def P8954861437826653357.Spec : Prop :=
  ∀ n, P8954861437826653357.a n = A121253 n

end A121253

/-!
# A121254: Number of conjugated cycles composed of six carbons in (n,n)-nanotubes in terms of the number of naphthalene units.

The programs for A121254, the canonical program `A121254.P5244395454280561087` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121254 has offset 1).

The definition of A121254 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121254.P5244395454280561087

`ogf((4-8x+8x^2)/(1-6x+11x^2-6x^3+x^4))`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121254

/-- `ogf((4-8x+8x^2)/(1-6x+11x^2-6x^3+x^4))` -/
def P5244395454280561087.Spec : Prop :=
  ∀ n, P5244395454280561087.a n = A121254 (n + 1)

theorem P5244395454280561087.correct : P5244395454280561087.Spec := by
  intro n
  simp only [A121254, Nat.add_sub_cancel]

end A121254

/-! ## A121254.P16208038616091930799

`4*A117202(n+1)`
-/

namespace A121254.P16208038616091930799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A117202 (n + 1)

end

end A121254.P16208038616091930799

namespace A121254

/-- `4*A117202(n+1)` -/
def P16208038616091930799.Spec : Prop :=
  ∀ n, P16208038616091930799.a n = A121254 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P16208038616091930799.correct : P16208038616091930799.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121254, Nat.add_sub_cancel, A121254.P16208038616091930799.a, A121254.P5244395454280561087.a, A117202, A117202.P118908068388569557.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [4, -8, 8] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A121254

/-! ## A121254.P12668269059636158382

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=4, a(1)=16, a(2)=60, a(3)=208`
-/

namespace A121254.P12668269059636158382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 16, 60, 208] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4)

end

end A121254.P12668269059636158382

namespace A121254

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P12668269059636158382.Spec : Prop :=
  ∀ n, P12668269059636158382.a n = A121254 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P12668269059636158382.correct : P12668269059636158382.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121254, Nat.add_sub_cancel, A121254.P12668269059636158382.a, A121254.P5244395454280561087.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ← ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 4 =>
      first
      | rw [SequenceMachineLib.ogf_eq_lags (n := m + 4) _ _ (by simp) (by simp)]
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A121254

/-! ## A121254.P14623141692929521905

`4*A128620(2*n)`
-/

namespace A121254.P14623141692929521905
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A128620 (2 * n)

end

end A121254.P14623141692929521905

namespace A121254

/-- `4*A128620(2*n)` -/
def P14623141692929521905.Spec : Prop :=
  ∀ n, P14623141692929521905.a n = A121254 (n + 1)

end A121254

/-! ## A121254.P13498131303373349676

`2*A099920(Δ[n²])`
-/

namespace A121254.P13498131303373349676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A099920 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A121254.P13498131303373349676

namespace A121254

/-- `2*A099920(Δ[n²])` -/
def P13498131303373349676.Spec : Prop :=
  ∀ n, P13498131303373349676.a n = A121254 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13498131303373349676.correct : P13498131303373349676.Spec := by
  sequence_tactic Tactics.window7_closers_references [A121254] [A121254.P13498131303373349676.f1, A121254.P13498131303373349676.a, A121254.P5244395454280561087.a] [A099920, A099920.P14828643535484264746.a, A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P9186070970186956017

`(n+1)/2*A155110(n)`
-/

namespace A121254.P9186070970186956017
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A155110 n : ℚ)

end

end A121254.P9186070970186956017

namespace A121254

/-- `(n+1)/2*A155110(n)` -/
def P9186070970186956017.Spec : Prop :=
  ∀ n, P9186070970186956017.a n = (A121254 (n + 1) : ℚ)

end A121254

/-! ## A121254.P13766958981054513964

`(n+1)*A022087(Δ[n²])`
-/

namespace A121254.P13766958981054513964
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A022087 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A121254.P13766958981054513964

namespace A121254

/-- `(n+1)*A022087(Δ[n²])` -/
def P13766958981054513964.Spec : Prop :=
  ∀ n, P13766958981054513964.a n = A121254 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P13766958981054513964.correct : P13766958981054513964.Spec := by
  sequence_tactic Tactics.window7_closers_references [A121254] [A121254.P13766958981054513964.f1, A121254.P13766958981054513964.a, A121254.P5244395454280561087.a] [A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P8438535823434378554

`2*(n+1)*A052995(n+1)`
-/

namespace A121254.P8438535823434378554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A052995 (n + 1))

end

end A121254.P8438535823434378554

namespace A121254

/-- `2*(n+1)*A052995(n+1)` -/
def P8438535823434378554.Spec : Prop :=
  ∀ n, P8438535823434378554.a n = A121254 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8438535823434378554.correct : P8438535823434378554.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121254] [A121254.P8438535823434378554.a, A121254.P5244395454280561087.a] [A052995, A052995.P10505697446290579928.a]

end A121254

/-! ## A121254.P13366606037436372901

`2*(n+1)*A055819(n+1)`
-/

namespace A121254.P13366606037436372901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℤ) * A055819 (n + 1))

end

end A121254.P13366606037436372901

namespace A121254

/-- `2*(n+1)*A055819(n+1)` -/
def P13366606037436372901.Spec : Prop :=
  ∀ n, P13366606037436372901.a n = A121254 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13366606037436372901.correct : P13366606037436372901.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121254] [A121254.P13366606037436372901.a, A121254.P5244395454280561087.a] [A055819, A055819.P12981652433304694164.a]

end A121254

/-! ## A121254.P10525848334476653559

`4*(n+1)*A001519(n+1)`
-/

namespace A121254.P10525848334476653559
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) * A001519 (n + 1)

end

end A121254.P10525848334476653559

namespace A121254

/-- `4*(n+1)*A001519(n+1)` -/
def P10525848334476653559.Spec : Prop :=
  ∀ n, P10525848334476653559.a n = A121254 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10525848334476653559.correct : P10525848334476653559.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121254] [A121254.P10525848334476653559.a, A121254.P5244395454280561087.a] [A001519, A001519.P3024448327137573148.a]

end A121254

/-! ## A121254.P8479800512433720487

`4*(n+1)*A000045(Δ[n²])`
-/

namespace A121254.P8479800512433720487
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A000045 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A121254.P8479800512433720487

namespace A121254

/-- `4*(n+1)*A000045(Δ[n²])` -/
def P8479800512433720487.Spec : Prop :=
  ∀ n, P8479800512433720487.a n = A121254 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P8479800512433720487.correct : P8479800512433720487.Spec := by
  sequence_tactic Tactics.window7_closers_references [A121254] [A121254.P8479800512433720487.f1, A121254.P8479800512433720487.a, A121254.P5244395454280561087.a] [A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P1065238415645987080

`4*(n+1)*Δ[A000045(2*n)]`
-/

namespace A121254.P1065238415645987080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * (f1 (n + 1) - f1 n))

end

end A121254.P1065238415645987080

namespace A121254

/-- `4*(n+1)*Δ[A000045(2*n)]` -/
def P1065238415645987080.Spec : Prop :=
  ∀ n, P1065238415645987080.a n = A121254 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1065238415645987080.correct : P1065238415645987080.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121254] [A121254.P1065238415645987080.f1, A121254.P1065238415645987080.a, A121254.P5244395454280561087.a] [A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P10907186487532978454

`4*(n+1)*Δ[A001611(2*n)]`
-/

namespace A121254.P10907186487532978454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001611 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) * (f1 (n + 1) - f1 n)

end

end A121254.P10907186487532978454

namespace A121254

/-- `4*(n+1)*Δ[A001611(2*n)]` -/
def P10907186487532978454.Spec : Prop :=
  ∀ n, P10907186487532978454.a n = A121254 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10907186487532978454.correct : P10907186487532978454.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121254] [A121254.P10907186487532978454.f1, A121254.P10907186487532978454.a, A121254.P5244395454280561087.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P8665042520775754968

`4*(n+1)*A000045(record[xor(1, n)])`
-/

namespace A121254.P8665042520775754968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) * A000045 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n))

end

end A121254.P8665042520775754968

namespace A121254

/-- `4*(n+1)*A000045(record[xor(1, n)])` -/
def P8665042520775754968.Spec : Prop :=
  ∀ n, P8665042520775754968.a n = A121254 (n + 1)

end A121254

/-! ## A121254.P14648262348844966556

`4*(n+1)*A000045(2*n+1)`
-/

namespace A121254.P14648262348844966556
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (4 * (n + 1) : ℤ) * A000045 (2 * n + 1)

end

end A121254.P14648262348844966556

namespace A121254

/-- `4*(n+1)*A000045(2*n+1)` -/
def P14648262348844966556.Spec : Prop :=
  ∀ n, P14648262348844966556.a n = A121254 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P14648262348844966556.correct : P14648262348844966556.Spec := by
  sequence_tactic Tactics.window7_closers_references [A121254] [A121254.P14648262348844966556.a, A121254.P5244395454280561087.a] [A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P8559150000501306885

`A059558(n+1)*A122367(n)`
-/

namespace A121254.P8559150000501306885
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059558 (n + 1) * A122367 n

end

end A121254.P8559150000501306885

namespace A121254

/-- `A059558(n+1)*A122367(n)` -/
def P8559150000501306885.Spec : Prop :=
  ∀ n, P8559150000501306885.a n = A121254 (n + 1)

end A121254

/-! ## A121254.P13036693108040579525

`2*(A054444(n)+A027989(n))`
-/

namespace A121254.P13036693108040579525
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A054444 n + A027989 n)

end

end A121254.P13036693108040579525

namespace A121254

/-- `2*(A054444(n)+A027989(n))` -/
def P13036693108040579525.Spec : Prop :=
  ∀ n, P13036693108040579525.a n = A121254 (n + 1)

end A121254

/-! ## A121254.P4749011813313945863

`A203573(n)+A099920(2*n)`
-/

namespace A121254.P4749011813313945863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A203573 n + A099920 (2 * n)

end

end A121254.P4749011813313945863

namespace A121254

/-- `A203573(n)+A099920(2*n)` -/
def P4749011813313945863.Spec : Prop :=
  ∀ n, P4749011813313945863.a n = A121254 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P4749011813313945863.correct : P4749011813313945863.Spec := by
  sequence_tactic Tactics.window7_closers_references [A121254] [A121254.P4749011813313945863.a, A121254.P5244395454280561087.a] [A099920, A099920.P14828643535484264746.a, A203573, A203573.P10381722598306334564.a, A000045, A000045.P11838749114346432762.a]

end A121254

/-! ## A121254.P1098812612581884969

`A008586(n+1)*A127968(2*n)`
-/

namespace A121254.P1098812612581884969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008586 (n + 1) * A127968 (2 * n)

end

end A121254.P1098812612581884969

namespace A121254

/-- `A008586(n+1)*A127968(2*n)` -/
def P1098812612581884969.Spec : Prop :=
  ∀ n, P1098812612581884969.a n = A121254 (n + 1)

end A121254

/-! ## A121254.P18267743653360916441

`A099924(2*n)+A099920(2*n)`
-/

namespace A121254.P18267743653360916441
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099924 (2 * n) + A099920 (2 * n)

end

end A121254.P18267743653360916441

namespace A121254

/-- `A099924(2*n)+A099920(2*n)` -/
def P18267743653360916441.Spec : Prop :=
  ∀ n, P18267743653360916441.a n = A121254 (n + 1)

end A121254

/-!
# A121255: Number of conjugated cycles composed of ten carbons in (n,n)-nanotubes in terms of the number of naphthalene units.

The programs for A121255, the canonical program `A121255.P2170403274723306593` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121255 has offset 1).

The definition of A121255 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 233 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121255.P1644013322218322566

`ogf((8x-12x^2)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A121255.P1644013322218322566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 8, -12] [1, -6, 11, -6, 1] n

end

end A121255.P1644013322218322566

namespace A121255

/-- `ogf((8x-12x^2)/(1-6x+11x^2-6x^3+x^4))` -/
def P1644013322218322566.Spec : Prop :=
  ∀ n, P1644013322218322566.a n = A121255 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P1644013322218322566.correct : P1644013322218322566.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121255, Nat.add_sub_cancel, A121255.P1644013322218322566.a, A121255.P2170403274723306593.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A121255

/-! ## A121255.P2170403274723306593

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=0, a(1)=8, a(2)=36, a(3)=128`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121255

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P2170403274723306593.Spec : Prop :=
  ∀ n, P2170403274723306593.a n = A121255 (n + 1)

theorem P2170403274723306593.correct : P2170403274723306593.Spec := by
  intro n
  simp only [A121255, Nat.add_sub_cancel]

end A121255

/-! ## A121255.P17992223855221930089

`A309874(2*(1+n))-2`
-/

namespace A121255.P17992223855221930089
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A309874 (2 * (1 + n)) - 2

end

end A121255.P17992223855221930089

namespace A121255

/-- `A309874(2*(1+n))-2` -/
def P17992223855221930089.Spec : Prop :=
  ∀ n, P17992223855221930089.a n = A121255 (n + 1)

end A121255

/-! ## A121255.P9917706019991557439

`2*A006490(2*(1+n))`
-/

namespace A121255.P9917706019991557439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A006490 (2 * (1 + n))

end

end A121255.P9917706019991557439

namespace A121255

/-- `2*A006490(2*(1+n))` -/
def P9917706019991557439.Spec : Prop :=
  ∀ n, P9917706019991557439.a n = A121255 (n + 1)

end A121255

/-! ## A121255.P3769783327786837891

`xor(2, A309874(2*n+2))`
-/

namespace A121255.P3769783327786837891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (A309874 (2 * n + 2))

end

end A121255.P3769783327786837891

namespace A121255

/-- `xor(2, A309874(2*n+2))` -/
def P3769783327786837891.Spec : Prop :=
  ∀ n, P3769783327786837891.a n = A121255 (n + 1)

end A121255

/-! ## A121255.P14408568026451679607

`(n+1)*A022087(2*n)`
-/

namespace A121255.P14408568026451679607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A022087 (2 * n)

end

end A121255.P14408568026451679607

namespace A121255

/-- `(n+1)*A022087(2*n)` -/
def P14408568026451679607.Spec : Prop :=
  ∀ n, P14408568026451679607.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14408568026451679607.correct : P14408568026451679607.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P14408568026451679607.a, A121255.P2170403274723306593.a] [A022087, A022087.P15759272974687768527.a, A000045, A000045.P11838749114346432762.a]

end A121255

/-! ## A121255.P17830250927613176402

`4*(n+1)*A001906(n)`
-/

namespace A121255.P17830250927613176402
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A001906 n)

end

end A121255.P17830250927613176402

namespace A121255

/-- `4*(n+1)*A001906(n)` -/
def P17830250927613176402.Spec : Prop :=
  ∀ n, P17830250927613176402.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17830250927613176402.correct : P17830250927613176402.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P17830250927613176402.a, A121255.P2170403274723306593.a] [A001906, A001906.P15149022156944616941.a]

end A121255

/-! ## A121255.P1571284416049118836

`Δ[A032908(n)]*4*(n+1)`
-/

namespace A121255.P1571284416049118836
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032908 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * (4 * (n + 1) : ℤ)

end

end A121255.P1571284416049118836

namespace A121255

/-- `Δ[A032908(n)]*4*(n+1)` -/
def P1571284416049118836.Spec : Prop :=
  ∀ n, P1571284416049118836.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1571284416049118836.correct : P1571284416049118836.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P1571284416049118836.f1, A121255.P1571284416049118836.a, A121255.P2170403274723306593.a] [A032908, A032908.P15819255478356776617.a]

end A121255

/-! ## A121255.P15739087674912404643

`2*(n+1)*A062114(2*n)`
-/

namespace A121255.P15739087674912404643
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (n + 1) : ℤ) * A062114 (2 * n)

end

end A121255.P15739087674912404643

namespace A121255

/-- `2*(n+1)*A062114(2*n)` -/
def P15739087674912404643.Spec : Prop :=
  ∀ n, P15739087674912404643.a n = A121255 (n + 1)

end A121255

/-! ## A121255.P3408989327005790166

`4*(n+1)*A000045(2*n)`
-/

namespace A121255.P3408989327005790166
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A000045 (2 * n))

end

end A121255.P3408989327005790166

namespace A121255

/-- `4*(n+1)*A000045(2*n)` -/
def P3408989327005790166.Spec : Prop :=
  ∀ n, P3408989327005790166.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3408989327005790166.correct : P3408989327005790166.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P3408989327005790166.a, A121255.P2170403274723306593.a] [A000045, A000045.P11838749114346432762.a]

end A121255

/-! ## A121255.P14261526676221066902

`4*(n+1)*A212804(2*n+1)`
-/

namespace A121255.P14261526676221066902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * ((n + 1 : ℤ) * A212804 (2 * n + 1))

end

end A121255.P14261526676221066902

namespace A121255

/-- `4*(n+1)*A212804(2*n+1)` -/
def P14261526676221066902.Spec : Prop :=
  ∀ n, P14261526676221066902.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14261526676221066902.correct : P14261526676221066902.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P14261526676221066902.a, A121255.P2170403274723306593.a] [A212804, A212804.P11720252403142705008.a]

end A121255

/-! ## A121255.P5736102419074485655

`(A001611(2*n)-1)*4*(n+1)`
-/

namespace A121255.P5736102419074485655
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A001611 (2 * n) - 1) * (4 * (n + 1) : ℤ)

end

end A121255.P5736102419074485655

namespace A121255

/-- `(A001611(2*n)-1)*4*(n+1)` -/
def P5736102419074485655.Spec : Prop :=
  ∀ n, P5736102419074485655.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5736102419074485655.correct : P5736102419074485655.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P5736102419074485655.a, A121255.P2170403274723306593.a] [A001611, A001611.P16593652898942925329.a, A000045, A000045.P11838749114346432762.a]

end A121255

/-! ## A121255.P1598131902813498418

`2*2*(n+1)*A005013(2*n)`
-/

namespace A121255.P1598131902813498418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * (2 * (n + 1)) : ℤ) * A005013 (2 * n)

end

end A121255.P1598131902813498418

namespace A121255

/-- `2*2*(n+1)*A005013(2*n)` -/
def P1598131902813498418.Spec : Prop :=
  ∀ n, P1598131902813498418.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1598131902813498418.correct : P1598131902813498418.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P1598131902813498418.a, A121255.P2170403274723306593.a] [A005013, A005013.P6578864195411083068.a]

end A121255

/-! ## A121255.P13741035691361369735

`A343539(n)-A167478(n)`
-/

namespace A121255.P13741035691361369735
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343539 n - A167478 n

end

end A121255.P13741035691361369735

namespace A121255

/-- `A343539(n)-A167478(n)` -/
def P13741035691361369735.Spec : Prop :=
  ∀ n, P13741035691361369735.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13741035691361369735.correct : P13741035691361369735.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P13741035691361369735.a, A121255.P2170403274723306593.a] [A167478, A167478.P18319370491857746794.a, A343539, A343539.P10265097751740848572.a, A000032, A000032.P8352177345629330861.a]

end A121255

/-! ## A121255.P263955125937140842

`A099920(n)*A156279(n)`
-/

namespace A121255.P263955125937140842
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099920 n * A156279 n

end

end A121255.P263955125937140842

namespace A121255

/-- `A099920(n)*A156279(n)` -/
def P263955125937140842.Spec : Prop :=
  ∀ n, P263955125937140842.a n = A121255 (n + 1)

end A121255

/-! ## A121255.P667282486932138915

`A001906(n)*A059558(n+1)`
-/

namespace A121255.P667282486932138915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001906 n * A059558 (n + 1)

end

end A121255.P667282486932138915

namespace A121255

/-- `A001906(n)*A059558(n+1)` -/
def P667282486932138915.Spec : Prop :=
  ∀ n, P667282486932138915.a n = A121255 (n + 1)

end A121255

/-! ## A121255.P2049636106818622028

`A000045(2*n)*Δ[A001844(n)]`
-/

namespace A121255.P2049636106818622028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001844 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * (f1 (n + 1) - f1 n)

end

end A121255.P2049636106818622028

namespace A121255

/-- `A000045(2*n)*Δ[A001844(n)]` -/
def P2049636106818622028.Spec : Prop :=
  ∀ n, P2049636106818622028.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2049636106818622028.correct : P2049636106818622028.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P2049636106818622028.f1, A121255.P2049636106818622028.a, A121255.P2170403274723306593.a] [A000045, A000045.P11838749114346432762.a, A001844, A001844.P5037395199076350534.a]

end A121255

/-! ## A121255.P1812953073672370422

`A000045(2*n)*Δ[A046092(n)]`
-/

namespace A121255.P1812953073672370422
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046092 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * (f1 (n + 1) - f1 n)

end

end A121255.P1812953073672370422

namespace A121255

/-- `A000045(2*n)*Δ[A046092(n)]` -/
def P1812953073672370422.Spec : Prop :=
  ∀ n, P1812953073672370422.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1812953073672370422.correct : P1812953073672370422.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P1812953073672370422.f1, A121255.P1812953073672370422.a, A121255.P2170403274723306593.a] [A000045, A000045.P11838749114346432762.a, A046092, A046092.P16411658895297056450.a]

end A121255

/-! ## A121255.P13423894294185302751

`A111282(n+1)*A163300(n+1)`
-/

namespace A121255.P13423894294185302751
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111282 (n + 1) * A163300 (n + 1)

end

end A121255.P13423894294185302751

namespace A121255

/-- `A111282(n+1)*A163300(n+1)` -/
def P13423894294185302751.Spec : Prop :=
  ∀ n, P13423894294185302751.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13423894294185302751.correct : P13423894294185302751.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P13423894294185302751.a, A121255.P2170403274723306593.a] [A111282, A111282.P8020910357550751149.a, A163300, A163300.P1361614670703855082.a]

end A121255

/-! ## A121255.P17583244527950554590

`A000045(2*n)*A008574(n+1)`
-/

namespace A121255.P17583244527950554590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000045 (2 * n) * A008574 (n + 1)

end

end A121255.P17583244527950554590

namespace A121255

/-- `A000045(2*n)*A008574(n+1)` -/
def P17583244527950554590.Spec : Prop :=
  ∀ n, P17583244527950554590.a n = A121255 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17583244527950554590.correct : P17583244527950554590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121255] [A121255.P17583244527950554590.a, A121255.P2170403274723306593.a] [A000045, A000045.P11838749114346432762.a, A008574, A008574.P1300280032690682112.a]

end A121255

/-!
# A121256: a(n) = a(n-1)*a(n-3) - 1, starting with a(0)=a(1)=a(2)=2.

The programs for A121256, the canonical program `A121256.P141823623086615065` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121256 has offset 0).

The definition of A121256 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(n-3)-1` (program `A121256.P141823623086615065`, by `A121256.P141823623086615065.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121256.P141823623086615065

`a(n-1)*a(n-3)-1` with `a(0)=2, a(1)=2, a(2)=2`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121256

/-- `a(n-1)*a(n-3)-1` -/
def P141823623086615065.Spec : Prop :=
  ∀ n, P141823623086615065.a n = A121256 n

theorem P141823623086615065.correct : P141823623086615065.Spec := by
  intro n
  simp only [A121256]

end A121256

/-! ## A121256.P5237069065898539247

`a(n-1)/a(n-3)^(-1)-1` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A121256.P5237069065898539247
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [2, 2, 2] fun n a =>
  a (n - 1) / a (n - 3) ^ (-1 : ℤ) - 1

end

end A121256.P5237069065898539247

namespace A121256

/-- `a(n-1)/a(n-3)^(-1)-1` -/
def P5237069065898539247.Spec : Prop :=
  ∀ n, P5237069065898539247.a n = (A121256 n : ℚ)

end A121256

/-! ## A121256.P13126186401565416727

`A199969(a(n-1)*a(n-3))` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A121256.P13126186401565416727
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2] fun n a =>
  A199969 (a (n - 1) * a (n - 3)).toNat

end

end A121256.P13126186401565416727

namespace A121256

/-- `A199969(a(n-1)*a(n-3))` -/
def P13126186401565416727.Spec : Prop :=
  ∀ n, P13126186401565416727.a n = A121256 n

end A121256

/-! ## A121256.P9999071114208291426

`A233583(a(n-1)*a(n-3))` with `a(0)=2, a(1)=2, a(2)=2`
-/

namespace A121256.P9999071114208291426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2] fun n a =>
  A233583 (a (n - 1) * a (n - 3)).toNat

end

end A121256.P9999071114208291426

namespace A121256

/-- `A233583(a(n-1)*a(n-3))` -/
def P9999071114208291426.Spec : Prop :=
  ∀ n, P9999071114208291426.a n = A121256 n

end A121256

/-!
# A121257: Number of conjugated cycles composed of six carbons in (1,1)-nanotubes in terms of the number of naphthalene units.

The programs for A121257, the canonical program `A121257.P17841054764828038356` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121257 has offset 1).

The definition of A121257 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121257.P13475356492267408977

`ogf((4-4x)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A121257.P13475356492267408977
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -4] [1, -6, 11, -6, 1] n

end

end A121257.P13475356492267408977

namespace A121257

/-- `ogf((4-4x)/(1-6x+11x^2-6x^3+x^4))` -/
def P13475356492267408977.Spec : Prop :=
  ∀ n, P13475356492267408977.a n = A121257 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P13475356492267408977.correct : P13475356492267408977.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A121257, Nat.add_sub_cancel, A121257.P13475356492267408977.a, A121257.P17841054764828038356.a, A001870, A001870.P8517268419378659254.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [4, -4] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1] [1, -6, 11, -6, 1] [1] [1, -6, 11, -6, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A121257

/-! ## A121257.P17841054764828038356

`4*A001870(n)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121257

/-- `4*A001870(n)` -/
def P17841054764828038356.Spec : Prop :=
  ∀ n, P17841054764828038356.a n = A121257 (n + 1)

theorem P17841054764828038356.correct : P17841054764828038356.Spec := by
  intro n
  simp only [A121257, Nat.add_sub_cancel]

end A121257

/-! ## A121257.P4000737526308422832

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=4, a(1)=20, a(2)=76, a(3)=260`
-/

namespace A121257.P4000737526308422832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4, 20, 76, 260] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4)

end

end A121257.P4000737526308422832

namespace A121257

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P4000737526308422832.Spec : Prop :=
  ∀ n, P4000737526308422832.a n = A121257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4000737526308422832.correct : P4000737526308422832.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121257] [A121257.P4000737526308422832.a, A121257.P17841054764828038356.a] [A001870, A001870.P8517268419378659254.a]

end A121257

/-! ## A121257.P244305617159125046

`2*A281199(n+2)`
-/

namespace A121257.P244305617159125046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A281199 (n + 2)

end

end A121257.P244305617159125046

namespace A121257

/-- `2*A281199(n+2)` -/
def P244305617159125046.Spec : Prop :=
  ∀ n, P244305617159125046.a n = A121257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P244305617159125046.correct : P244305617159125046.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121257] [A121257.P244305617159125046.a, A121257.P17841054764828038356.a] [A001870, A001870.P8517268419378659254.a, A281199, A281199.P10272472224117840655.a, A166336, A166336.P7471289707071097872.a]

end A121257

/-! ## A121257.P11187399412076776010

`4*A025078(Δ[n²])`
-/

namespace A121257.P11187399412076776010
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A025078 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A121257.P11187399412076776010

namespace A121257

/-- `4*A025078(Δ[n²])` -/
def P11187399412076776010.Spec : Prop :=
  ∀ n, P11187399412076776010.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P419280374978446529

`∑[2*Δ[A166336(n)]]`
-/

namespace A121257.P419280374978446529
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166336 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121257.P419280374978446529

namespace A121257

/-- `∑[2*Δ[A166336(n)]]` -/
def P419280374978446529.Spec : Prop :=
  ∀ n, P419280374978446529.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P6981846466373157364

`∑[∑[4*A038731(n)]]`
-/

namespace A121257.P6981846466373157364
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A038731 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121257.P6981846466373157364

namespace A121257

/-- `∑[∑[4*A038731(n)]]` -/
def P6981846466373157364.Spec : Prop :=
  ∀ n, P6981846466373157364.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P4381674109422289666

`∑[A320947(2*(n+1))]`
-/

namespace A121257.P4381674109422289666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A320947 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121257.P4381674109422289666

namespace A121257

/-- `∑[A320947(2*(n+1))]` -/
def P4381674109422289666.Spec : Prop :=
  ∀ n, P4381674109422289666.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P7791935175211653369

`∑[4*A030267(n+1)]`
-/

namespace A121257.P7791935175211653369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A030267 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121257.P7791935175211653369

namespace A121257

/-- `∑[4*A030267(n+1)]` -/
def P7791935175211653369.Spec : Prop :=
  ∀ n, P7791935175211653369.a n = A121257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7791935175211653369.correct : P7791935175211653369.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121257] [A121257.P7791935175211653369.f1, A121257.P7791935175211653369.a, A121257.P17841054764828038356.a] [A001870, A001870.P8517268419378659254.a, A030267, A030267.P5738118166235282641.a]

end A121257

/-! ## A121257.P11672545886581049131

`2*(A166336(n+1)-1)`
-/

namespace A121257.P11672545886581049131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A166336 (n + 1) - 1)

end

end A121257.P11672545886581049131

namespace A121257

/-- `2*(A166336(n+1)-1)` -/
def P11672545886581049131.Spec : Prop :=
  ∀ n, P11672545886581049131.a n = A121257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11672545886581049131.correct : P11672545886581049131.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121257] [A121257.P11672545886581049131.a, A121257.P17841054764828038356.a] [A001870, A001870.P8517268419378659254.a, A166336, A166336.P7471289707071097872.a]

end A121257

/-! ## A121257.P2360287130286911259

`2*A001629(2*n+3)`
-/

namespace A121257.P2360287130286911259
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A001629 (2 * n + 3)

end

end A121257.P2360287130286911259

namespace A121257

/-- `2*A001629(2*n+3)` -/
def P2360287130286911259.Spec : Prop :=
  ∀ n, P2360287130286911259.a n = A121257 (n + 1)

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P2360287130286911259.correct : P2360287130286911259.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A121257] [A121257.P2360287130286911259.a, A121257.P17841054764828038356.a] [A001629, A001629.P5625967319348901745.a, A001870, A001870.P8517268419378659254.a]

end A121257

/-! ## A121257.P747349737914576034

`4*A024458(2*(n+1))`
-/

namespace A121257.P747349737914576034
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A024458 (2 * (n + 1))

end

end A121257.P747349737914576034

namespace A121257

/-- `4*A024458(2*(n+1))` -/
def P747349737914576034.Spec : Prop :=
  ∀ n, P747349737914576034.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P9442596920311980772

`4*A089089(2*(n+1))`
-/

namespace A121257.P9442596920311980772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A089089 (2 * (n + 1))

end

end A121257.P9442596920311980772

namespace A121257

/-- `4*A089089(2*(n+1))` -/
def P9442596920311980772.Spec : Prop :=
  ∀ n, P9442596920311980772.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P28117265822112711

`4*A089098(2*(n+1))`
-/

namespace A121257.P28117265822112711
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * A089098 (2 * (n + 1))

end

end A121257.P28117265822112711

namespace A121257

/-- `4*A089098(2*(n+1))` -/
def P28117265822112711.Spec : Prop :=
  ∀ n, P28117265822112711.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P4148168873401146395

`∑[2*A029907(2*(n+1))]`
-/

namespace A121257.P4148168873401146395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A029907 (2 * (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121257.P4148168873401146395

namespace A121257

/-- `∑[2*A029907(2*(n+1))]` -/
def P4148168873401146395.Spec : Prop :=
  ∀ n, P4148168873401146395.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P15980597509069915469

`A001870(n+1)-A167423(n)`
-/

namespace A121257.P15980597509069915469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001870 (n + 1) - A167423 n

end

end A121257.P15980597509069915469

namespace A121257

/-- `A001870(n+1)-A167423(n)` -/
def P15980597509069915469.Spec : Prop :=
  ∀ n, P15980597509069915469.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P16976419980644333801

`2*2*A129722(A317440(n+1))`
-/

namespace A121257.P16976419980644333801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 * A129722 (A317440 (n + 1)).toNat)

end

end A121257.P16976419980644333801

namespace A121257

/-- `2*2*A129722(A317440(n+1))` -/
def P16976419980644333801.Spec : Prop :=
  ∀ n, P16976419980644333801.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P11908252587017854592

`A001871(n+1)-A059505(n+1)`
-/

namespace A121257.P11908252587017854592
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001871 (n + 1) - A059505 (n + 1)

end

end A121257.P11908252587017854592

namespace A121257

/-- `A001871(n+1)-A059505(n+1)` -/
def P11908252587017854592.Spec : Prop :=
  ∀ n, P11908252587017854592.a n = A121257 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11908252587017854592.correct : P11908252587017854592.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121257] [A121257.P11908252587017854592.a, A121257.P17841054764828038356.a] [A001870, A001870.P8517268419378659254.a, A001871, A001871.P11548629244035987798.a, A059505, A059505.P6125141901206031610.a]

end A121257

/-! ## A121257.P207625996182483667

`2*(A054444(n+1)-A027989(n+1))`
-/

namespace A121257.P207625996182483667
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A054444 (n + 1) - A027989 (n + 1))

end

end A121257.P207625996182483667

namespace A121257

/-- `2*(A054444(n+1)-A027989(n+1))` -/
def P207625996182483667.Spec : Prop :=
  ∀ n, P207625996182483667.a n = A121257 (n + 1)

end A121257

/-! ## A121257.P13826350904676174249

`A023610(2*n+1)+A010049(2*(n+1))`
-/

namespace A121257.P13826350904676174249
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023610 (2 * n + 1) + A010049 (2 * (n + 1))

end

end A121257.P13826350904676174249

namespace A121257

/-- `A023610(2*n+1)+A010049(2*(n+1))` -/
def P13826350904676174249.Spec : Prop :=
  ∀ n, P13826350904676174249.a n = A121257 (n + 1)

end A121257

/-!
# A121258: a(n) = a(n-1)*a(n-2)*a(n-3) - 1 with a(0)=a(1)=a(2)=2.

The programs for A121258, the canonical program `A121258.P15130234278378042824` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121258 has offset 0).

The definition of A121258 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)*a(n-2)*a(n-3)-1` (program `A121258.P15130234278378042824`, by `A121258.P15130234278378042824.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121258.P15130234278378042824

`a(n-1)*a(n-2)*a(n-3)-1` with `a(0)=2, a(1)=2, a(2)=2`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121258

/-- `a(n-1)*a(n-2)*a(n-3)-1` -/
def P15130234278378042824.Spec : Prop :=
  ∀ n, P15130234278378042824.a n = A121258 n

theorem P15130234278378042824.correct : P15130234278378042824.Spec := by
  intro n
  simp only [A121258]

end A121258

/-! ## A121258.P10434926537810851285

`A201163(a(n-1))` with `a(0)=2, a(1)=2, a(2)=2, a(3)=7`
-/

namespace A121258.P10434926537810851285
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2, 7] fun n a =>
  A201163 (a (n - 1)).toNat

end

end A121258.P10434926537810851285

namespace A121258

/-- `A201163(a(n-1))` -/
def P10434926537810851285.Spec : Prop :=
  ∀ n, P10434926537810851285.a n = A121258 n

end A121258

/-! ## A121258.P2360692246123504585

`A000096(a(n-1)-1)` with `a(0)=2, a(1)=2, a(2)=2, a(3)=7`
-/

namespace A121258.P2360692246123504585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2, 2, 2, 7] fun n a =>
  A000096 (a (n - 1) - 1).toNat

end

end A121258.P2360692246123504585

namespace A121258

/-- `A000096(a(n-1)-1)` -/
def P2360692246123504585.Spec : Prop :=
  ∀ n, P2360692246123504585.a n = A121258 n

end A121258

/-!
# A121259: Numbers k such that (3*k^2 + 1)/4 is prime.

The programs for A121259, there is no canonical definition to state claims against.
-/

/-! ## A121259.P8644480968372191043

`2*A111251(n+1)+1`
-/

namespace A121259.P8644480968372191043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A111251 (n + 1) + 1

end

end A121259.P8644480968372191043

/-! ## A121259.P15964053826583018021

`2*A002504(n+1)-1`
-/

namespace A121259.P15964053826583018021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A002504 (n + 1) - 1

end

end A121259.P15964053826583018021

/-! ## A121259.P412457783975800130

`sqrt((4*A002407(n+1)-1)/3)`
-/

namespace A121259.P412457783975800130
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt ((4 * A002407 (n + 1) - 1 : ℚ) / 3 : ℝ)

end

end A121259.P412457783975800130

/-! ## A121259.P13496836204192906564

`ceil(2*A002640(n+1)/3)`
-/

namespace A121259.P13496836204192906564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈2 * ((A002640 (n + 1) : ℚ) / 3)⌉

end

end A121259.P13496836204192906564

/-! ## A121259.P11574580616131774209

`A111251(n+1)+A002504(n+1)`
-/

namespace A121259.P11574580616131774209
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111251 (n + 1) + A002504 (n + 1)

end

end A121259.P11574580616131774209

/-! ## A121259.P6695333368903711819

`A002640(n+1)-A111251(n+1)`
-/

namespace A121259.P6695333368903711819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002640 (n + 1) - A111251 (n + 1)

end

end A121259.P6695333368903711819

/-! ## A121259.P17799175053376961380

`A002407(n+1)%A002640(n+1)`
-/

namespace A121259.P17799175053376961380
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002407 (n + 1)) (A002640 (n + 1))

end

end A121259.P17799175053376961380

/-! ## A121259.P4827655935424175912

`2*eq[1, A350090(n)]+1`
-/

namespace A121259.P4827655935424175912
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350090 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A121259.P4827655935424175912

/-! ## A121259.P16638924809702580295

`A005408(A111251(n+1))`
-/

namespace A121259.P16638924809702580295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005408 (A111251 (n + 1)).toNat

end

end A121259.P16638924809702580295

/-! ## A121259.P13998557897454588081

`A004273(A002504(n+1))`
-/

namespace A121259.P13998557897454588081
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004273 (A002504 (n + 1)).toNat

end

end A121259.P13998557897454588081

/-! ## A121259.P3123649625167390162

`A004280(A111251(n+1)+2)`
-/

namespace A121259.P3123649625167390162
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004280 (A111251 (n + 1) + 2).toNat

end

end A121259.P3123649625167390162

/-! ## A121259.P9413037062622740956

`A004442(2*A111251(n+1))`
-/

namespace A121259.P9413037062622740956
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (2 * A111251 (n + 1)).toNat

end

end A121259.P9413037062622740956

/-! ## A121259.P14913920345846423792

`A020725(2*A111251(n+1))`
-/

namespace A121259.P14913920345846423792
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (2 * A111251 (n + 1)).toNat

end

end A121259.P14913920345846423792

/-! ## A121259.P5822282482196641819

`A109613(2*A111251(n+1))`
-/

namespace A121259.P5822282482196641819
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109613 (2 * A111251 (n + 1)).toNat

end

end A121259.P5822282482196641819

/-! ## A121259.P6792425250418060749

`A023443(2*A002504(n+1))`
-/

namespace A121259.P6792425250418060749
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (2 * A002504 (n + 1)).toNat

end

end A121259.P6792425250418060749

/-! ## A121259.P13904709624738371802

`A004396(A002640(n+1))`
-/

namespace A121259.P13904709624738371802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A002640 (n + 1)).toNat

end

end A121259.P13904709624738371802

/-! ## A121259.P16447025948573180943

`A004523(A002640(n+1)+1)`
-/

namespace A121259.P16447025948573180943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004523 (A002640 (n + 1) + 1).toNat

end

end A121259.P16447025948573180943

/-! ## A121259.P10107533158981780264

`A008620(2*A002640(n+1))`
-/

namespace A121259.P10107533158981780264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (2 * A002640 (n + 1)).toNat

end

end A121259.P10107533158981780264

/-!
# A121260: Beginning with a(1)=0, take a(n) to be the smallest number not equal to the product of two consecutive (not distinct) earlier terms.

The programs for A121260, there is no canonical definition to state claims against.
-/

/-! ## A121260.P3195304794857344438

`floor(log2(A349759(2^floor(n/2))))`
-/

namespace A121260.P3195304794857344438
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A349759 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat).toNat

end

end A121260.P3195304794857344438

/-! ## A121260.P17978186498723835914

`∑[A014963(A274840(n))%A115638(n)]`
-/

namespace A121260.P17978186498723835914
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A014963 (A274840 n).toNat) (A115638 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121260.P17978186498723835914

/-! ## A121260.P9603386338986162292

`∑[A287341(A244630(n+1))]`
-/

namespace A121260.P9603386338986162292
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A287341 (A244630 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121260.P9603386338986162292

/-! ## A121260.P15294035602719912566

`∑[A101825(A152113(n+1)-A082766(n+1))]`
-/

namespace A121260.P15294035602719912566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101825 (A152113 (n + 1) - A082766 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121260.P15294035602719912566

/-! ## A121260.P6581008227266671802

`∑[A101825(A152113(n+1)%A082766(n+1))]`
-/

namespace A121260.P6581008227266671802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101825 (Int.tmod (A152113 (n + 1)) (A082766 (n + 1))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121260.P6581008227266671802

/-!
# A121261: Beginning with a(1)=0, a(n) repeated not equal to the product of earlier terms (not distinct).

The programs for A121261, there is no canonical definition to state claims against.
-/

/-! ## A121261.P4684903563902523319

`∑{e}[3^floor(n/2), A100959(#)]`
-/

namespace A121261.P4684903563902523319
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (SequenceMachineLib.roundAway (f1 n)).natAbs, A100959 (Nat.factorization (SequenceMachineLib.roundAway (f1 n)).natAbs p)

end

end A121261.P4684903563902523319

/-! ## A121261.P1336247773380338798

`∑[A162642(A286311(A141310(n)))]`
-/

namespace A121261.P1336247773380338798
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162642 (A286311 (A141310 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121261.P1336247773380338798

/-! ## A121261.P12965779147619659659

`∑[∑{e}[gcd(2, n)^(n+1)-1, #]]`
-/

namespace A121261.P12965779147619659659
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.gcd 2 n ^ (n + 1) : ℤ) - 1

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, Nat.factorization (f2 n).natAbs p

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121261.P12965779147619659659

/-! ## A121261.P10492863788524113026

`∑[∑{e}[∑[2^n]^and(1, n+1), 2-#]]`
-/

namespace A121261.P10492863788524113026
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (∑ j ∈ Finset.range (n + 1), f3 j) ^ Nat.land 1 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n), (2 - (Nat.factorization (f2 n) p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121261.P10492863788524113026

/-! ## A121261.P7131720011435226077

`∑[∑{e}[xor(1, -(2^n+(-2)^n)), 2-#]]`
-/

namespace A121261.P7131720011435226077
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (-((2 ^ n : ℤ) + (-2) ^ n))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ p ∈ Nat.primeFactors (f2 n).natAbs, (2 - (Nat.factorization (f2 n).natAbs p : ℤ))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121261.P7131720011435226077

/-!
# A121262: The characteristic function of the multiples of four.

The programs for A121262, the canonical program `A121262.P5808261376347758400` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121262 has offset 0).

The definition of A121262 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121262.P5808261376347758400

`a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121262

/-- `a(n-4)` -/
def P5808261376347758400.Spec : Prop :=
  ∀ n, (P5808261376347758400.a n : ℤ) = A121262 n

theorem P5808261376347758400.correct : P5808261376347758400.Spec := by
  intro n
  simp only [A121262]

end A121262

/-!
# A121263: Descending dungeons: see Comments lines for definition.

The programs for A121263, there is no canonical definition to state claims against.
-/

/-! ## A121263.P14885799649266674259

`A121266(∑[n]+n)`
-/

namespace A121263.P14885799649266674259
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 (∑ j ∈ Finset.range (n + 1), f1 j + n + 10)

end

end A121263.P14885799649266674259

/-! ## A121263.P15931664222940475175

`record[A121266(A316964(n))]`
-/

namespace A121263.P15931664222940475175
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A316964 n).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121263.P15931664222940475175

/-! ## A121263.P3076300940617930821

`record[A121266(A175631(n+1))]`
-/

namespace A121263.P3076300940617930821
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A175631 (n + 1)).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121263.P3076300940617930821

/-! ## A121263.P17517595411820556505

`A121295(n)-A131011(n)`
-/

namespace A121263.P17517595411820556505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121295 (n + 10) - A131011 (n + 10)

end

end A121263.P17517595411820556505

/-! ## A121263.P9149460027929256026

`A121265(n)-A122734(n)`
-/

namespace A121263.P9149460027929256026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121265 (n + 10) - A122734 (n + 10)

end

end A121263.P9149460027929256026

/-!
# A121264: See Comments for definition.

The programs for A121264, there is no canonical definition to state claims against.
-/

/-! ## A121264.P16268508452615378446

`A368458(a(n-1))+1` with `a(0)=2`
-/

namespace A121264.P16268508452615378446
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A368458 (a (n - 1)).toNat + 1

end

end A121264.P16268508452615378446

/-!
# A121265: Descending dungeons: a(10)=10; for n>10, a(n) = a(n-1) read as if it were written in base n.

The programs for A121265, there is no canonical definition to state claims against.
-/

/-! ## A121265.P18066219271383361394

`A122734(n)+A121263(n)`
-/

namespace A121265.P18066219271383361394
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122734 (n + 10) + A121263 (n + 10)

end

end A121265.P18066219271383361394

/-! ## A121265.P2911537089585885398

`A127744(n)+A121295(n)`
-/

namespace A121265.P2911537089585885398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127744 (n + 10) + A121295 (n + 10)

end

end A121265.P2911537089585885398

/-! ## A121265.P12237029592370495243

`A122734(n)+A121266(∑[n]+n)`
-/

namespace A121265.P12237029592370495243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122734 (n + 10) + A121266 (∑ j ∈ Finset.range (n + 1), f1 j + n + 10)

end

end A121265.P12237029592370495243

/-! ## A121265.P3834047247145371857

`A122734(n)+and(-1, A121266(n*(n+3)/2))`
-/

namespace A121265.P3834047247145371857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122734 (n + 10) + Int.land (-1) (A121266 ((SequenceMachineLib.roundAway ((n : ℚ) * ((n + 3 : ℚ) / 2))).toNat + 10))

end

end A121265.P3834047247145371857

/-! ## A121265.P6520649798444399211

`A122734(n)+record[A121266(A316964(n))]`
-/

namespace A121265.P6520649798444399211
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A316964 n).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A122734 (n + 10) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121265.P6520649798444399211

/-!
# A121266: Triangle read by rows: row n (n>= 10) gives n-10 successive bases used in computing A121263(n) followed by A121263(n) itself.

The programs for A121266, there is no canonical definition to state claims against.
-/

/-! ## A121266.P13525825084308074339

`A309559(n)%A126727(n+1)+9`
-/

namespace A121266.P13525825084308074339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A309559 n) (A126727 (n + 1)) + 9

end

end A121266.P13525825084308074339

/-! ## A121266.P838997634423778560

`A020723(A309559(n)%A126727(n+1))`
-/

namespace A121266.P838997634423778560
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020723 (Int.tmod (A309559 n) (A126727 (n + 1))).toNat

end

end A121266.P838997634423778560

/-! ## A121266.P10864127768047933242

`A133082(n+2)+10-A002262(n)`
-/

namespace A121266.P10864127768047933242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A133082 (n + 2) + (10 - A002262 n)

end

end A121266.P10864127768047933242

/-!
# A121267: Number of decimal digits in A047777(n).

The programs for A121267, there is no canonical definition to state claims against.
-/

/-! ## A121267.P10923155615564265177

`A229181(n*a(n-1)/gcd(n, a(n-1))+1)` with `a(0)=1`
-/

namespace A121267.P10923155615564265177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A229181 (SequenceMachineLib.roundAway ((n : ℚ) * ((a (n - 1) : ℚ) / (Int.gcd (n : ℤ) (a (n - 1)) : ℚ)) + 1)).toNat

end

end A121267.P10923155615564265177

/-! ## A121267.P9720621075959799305

`A343422(A053013(n+1))`
-/

namespace A121267.P9720621075959799305
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A343422 (A053013 (n + 1)).toNat

end

end A121267.P9720621075959799305

/-!
# A121271: Number of different vertex-degree sequences of simple 3-uniform hypergraphs on n vertices.

The programs for A121271, there is no canonical definition to state claims against.
-/

/-! ## A121271.P15203261253162341293

`A286569(∏[n!])`
-/

namespace A121271.P15203261253162341293
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.factorial n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A286569 (∏ j ∈ Finset.range (n + 1), f1 j)

end

end A121271.P15203261253162341293

/-! ## A121271.P5455253802975633392

`A078639(A000041(n))`
-/

namespace A121271.P5455253802975633392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078639 (A000041 n).toNat

end

end A121271.P5455253802975633392

/-!
# A121272: Number of outcomes of unlabeled n-team round-robin tournaments that are not uniquely defined by their score vectors.

The programs for A121272, there is no canonical definition to state claims against.
-/

/-! ## A121272.P1974194112097131722

`A000568(n+1)-A000570(n+1)`
-/

namespace A121272.P1974194112097131722
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000568 (n + 1) - A000570 (n + 1)

end

end A121272.P1974194112097131722

/-! ## A121272.P5737373904811715075

`A000568(n+1)+A121244(n+1)-A000571(n+1)`
-/

namespace A121272.P5737373904811715075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000568 (n + 1) + (A121244 (n + 1) - A000571 (n + 1))

end

end A121272.P5737373904811715075

/-! ## A121272.P12141244173808918820

`A350912(A179865(n+2))-A000570(n+1)`
-/

namespace A121272.P12141244173808918820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A350912 (A179865 (n + 2)).toNat - A000570 (n + 1)

end

end A121272.P12141244173808918820

/-! ## A121272.P6939521286536097024

`A000568(n+1)-A216256(A159035(n)+n%3*floor(n/3))`
-/

namespace A121272.P6939521286536097024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000568 (n + 1) - A216256 (A159035 n + ((n % 3 : ℕ) : ℤ) * ⌊(n : ℚ) / 3⌋).toNat

end

end A121272.P6939521286536097024

/-! ## A121272.P12401709836285296615

`A000568(n+1)-A261104(A301875(n)+A185648(n))`
-/

namespace A121272.P12401709836285296615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000568 (n + 1) - A261104 (A301875 n + A185648 n).toNat

end

end A121272.P12401709836285296615

/-!
# A121273: Number of different n-dimensional convex regular polytopes that can tile n-dimensional space.

The programs for A121273, the canonical program `A121273.P17788081356120354033` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121273 has offset 1).

The definition of A121273 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121273.P17788081356120354033

`a(4%n)` with `a(0)=1, a(1)=3`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121273

/-- `a(4%n)` -/
def P17788081356120354033.Spec : Prop :=
  ∀ n, (P17788081356120354033.a n : ℤ) = A121273 (n + 1)

theorem P17788081356120354033.correct : P17788081356120354033.Spec := by
  intro n
  simp only [A121273, Nat.add_sub_cancel]

end A121273

/-!
# A121275: a(n) = (ceiling(n*Pi))^n.

The programs for A121275, the canonical program `A121275.P7210575488310228893` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121275 has offset 1).

The definition of A121275 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil((n+1)*π)^(n+1)` (program `A121275.P7210575488310228893`, by `A121275.P7210575488310228893.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121275.P7210575488310228893

`ceil((n+1)*π)^(n+1)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121275

/-- `ceil((n+1)*π)^(n+1)` -/
def P7210575488310228893.Spec : Prop :=
  ∀ n, P7210575488310228893.a n = A121275 (n + 1)

theorem P7210575488310228893.correct : P7210575488310228893.Spec := by
  intro n
  simp only [A121275, Nat.add_sub_cancel]

end A121275

/-! ## A121275.P14288495712500441965

`(Δ[A022795(n+1)]^((n+1)/2))²`
-/

namespace A121275.P14288495712500441965
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022795 (n + 1)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ((f1 (n + 1) - f1 n : ℝ) ^ ((n + 1 : ℚ) / 2 : ℝ)) ^ 2

end

end A121275.P14288495712500441965

namespace A121275

/-- `(Δ[A022795(n+1)]^((n+1)/2))²` -/
def P14288495712500441965.Spec : Prop :=
  ∀ n, P14288495712500441965.a n = (A121275 (n + 1) : ℝ)

end A121275

/-! ## A121275.P16267621767804219100

`record[A121381(A008612(n))^A008612(n)]`
-/

namespace A121275.P16267621767804219100
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121381 (A008612 n).toNat : ℚ) ^ (A008612 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121275.P16267621767804219100

namespace A121275

/-- `record[A121381(A008612(n))^A008612(n)]` -/
def P16267621767804219100.Spec : Prop :=
  ∀ n, P16267621767804219100.a n = (A121275 (n + 1) : ℚ)

end A121275

/-! ## A121275.P13838858615773070241

`record[A121381(A008624(n))^A008624(n)]`
-/

namespace A121275.P13838858615773070241
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121381 (A008624 n).toNat : ℚ) ^ (A008624 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121275.P13838858615773070241

namespace A121275

/-- `record[A121381(A008624(n))^A008624(n)]` -/
def P13838858615773070241.Spec : Prop :=
  ∀ n, P13838858615773070241.a n = (A121275 (n + 1) : ℚ)

end A121275

/-! ## A121275.P1807182126601594738

`record[A121381(A057979(n))^A057979(n)]`
-/

namespace A121275.P1807182126601594738
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A121381 (A057979 n).toNat : ℚ) ^ (A057979 n : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121275.P1807182126601594738

namespace A121275

/-- `record[A121381(A057979(n))^A057979(n)]` -/
def P1807182126601594738.Spec : Prop :=
  ∀ n, P1807182126601594738.a n = (A121275 (n + 1) : ℚ)

end A121275

/-!
# A121276: Ceiling((n*Pi)^n).

The programs for A121276, there is no canonical definition to state claims against.
-/

/-! ## A121276.P7995056926402693757

`ceil((π*(n+1))^(n+1))`
-/

namespace A121276.P7995056926402693757
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(Real.pi * (n + 1 : ℝ)) ^ (n + 1)⌉

end

end A121276.P7995056926402693757

/-! ## A121276.P5283889915971581040

`A121247(1+n)+1`
-/

namespace A121276.P5283889915971581040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121247 (1 + n) + 1

end

end A121276.P5283889915971581040

/-! ## A121276.P8134540544333711340

`floor((π*(n+1))^(n+1))-A057428(2^n)`
-/

namespace A121276.P8134540544333711340
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.pi * (n + 1 : ℝ)) ^ (n + 1)⌋ - A057428 (2 ^ n)

end

end A121276.P8134540544333711340

/-!
# A121277: Row sums of triangle A062993.

The programs for A121277, the canonical program `A121277.P5317974018570813803` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121277 has offset 0).

The definition of A121277 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121277.P5317974018570813803

`∑{#}[n, A062993(C(n+1, 2)+#)]`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121277

/-- `∑{#}[n, A062993(C(n+1, 2)+#)]` -/
def P5317974018570813803.Spec : Prop :=
  ∀ n, P5317974018570813803.a n = A121277 n

theorem P5317974018570813803.correct : P5317974018570813803.Spec := by
  intro n
  simp only [A121277]

end A121277

/-!
# A121279: Ceiling((Pi/e)^n).

The programs for A121279, there is no canonical definition to state claims against.
-/

/-! ## A121279.P14815618949523564868

`A057427(n)+A032739(n)`
-/

namespace A121279.P14815618949523564868
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057427 n + A032739 n

end

end A121279.P14815618949523564868

/-! ## A121279.P3617615770824217546

`A032739(n)-A057428(n)`
-/

namespace A121279.P3617615770824217546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 n - A057428 n

end

end A121279.P3617615770824217546

/-! ## A121279.P9791399224169617103

`A032739(n)+1-A000007(n)`
-/

namespace A121279.P9791399224169617103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 n + 1 - A000007 n

end

end A121279.P9791399224169617103

/-! ## A121279.P14071051581869804961

`A032739(n)+and(1, A000040(n+1))`
-/

namespace A121279.P14071051581869804961
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 n + Int.land 1 (A000040 (n + 1))

end

end A121279.P14071051581869804961

/-! ## A121279.P2995608725347062531

`A032739(n)+A003415(A020639(n+1))`
-/

namespace A121279.P2995608725347062531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 n + A003415 (A020639 (n + 1)).toNat

end

end A121279.P2995608725347062531

/-! ## A121279.P13923196408621582275

`A032739(n)+A121282(n)-A121283(n)`
-/

namespace A121279.P13923196408621582275
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 n + (A121282 n - A121283 n)

end

end A121279.P13923196408621582275

/-! ## A121279.P17036911927644457399

`A032739(n)%A001925(n)+1`
-/

namespace A121279.P17036911927644457399
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A032739 n) (A001925 n) + 1

end

end A121279.P17036911927644457399

/-!
# A121280: Position where concatenate(1,...,n) occurs for the first time in the decimals of Pi (where 3, 1, 4,... are at position 0, 1, 2,...).

The programs for A121280, there is no canonical definition to state claims against.
-/

/-! ## A121280.P3047602548801033322

`A068987(n+1)-1`
-/

namespace A121280.P3047602548801033322
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068987 (n + 1) - 1

end

end A121280.P3047602548801033322

/-! ## A121280.P10301152348618786266

`record[A068987(A137734(n))-1]`
-/

namespace A121280.P10301152348618786266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068987 (A137734 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121280.P10301152348618786266

/-! ## A121280.P14109797903733342754

`record[A068987(A137735(n))-1]`
-/

namespace A121280.P14109797903733342754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068987 (A137735 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121280.P14109797903733342754

/-! ## A121280.P2778941501875836707

`record[A068987(A193592(n))-1]`
-/

namespace A121280.P2778941501875836707
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068987 (A193592 n).toNat - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121280.P2778941501875836707

/-! ## A121280.P494245595944719900

`A321800(n)+A068987(n+1)`
-/

namespace A121280.P494245595944719900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321800 n + A068987 (n + 1)

end

end A121280.P494245595944719900

/-!
# A121281: Triangle T(n,k) read by rows: T(n,0) = A002110(n) and T(n,k) = A002110(n)/prime(k) for 1<=k<=n.

The programs for A121281, the canonical program `A121281.P9987452267455542035` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121281 has offset 0).

The definition of A121281 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1485 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121281.P9845053112854047150

`A002110(row(n))/A008578(col(n)+1)`
-/

namespace A121281.P9845053112854047150
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (SequenceMachineLib.triRow n) : ℚ) / (A008578 (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A121281.P9845053112854047150

namespace A121281

/-- `A002110(row(n))/A008578(col(n)+1)` -/
def P9845053112854047150.Spec : Prop :=
  ∀ n, P9845053112854047150.a n = (A121281 n : ℚ)

end A121281

/-! ## A121281.P9987452267455542035

`A077011(((n+1)²+2)%A014132(n+1))`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A121281

/-- `A077011(((n+1)²+2)%A014132(n+1))` -/
def P9987452267455542035.Spec : Prop :=
  ∀ n, P9987452267455542035.a n = A121281 n

theorem P9987452267455542035.correct : P9987452267455542035.Spec := by
  intro n
  simp only [A121281]

end A121281

/-! ## A121281.P15736866819379021577

`A002110(A002024(n+1))/A019565(A048645(n+1))`
-/

namespace A121281.P15736866819379021577
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A002110 (A002024 (n + 1)).toNat : ℚ) / (A019565 (A048645 (n + 1)).toNat : ℚ)

end

end A121281.P15736866819379021577

namespace A121281

/-- `A002110(A002024(n+1))/A019565(A048645(n+1))` -/
def P15736866819379021577.Spec : Prop :=
  ∀ n, P15736866819379021577.a n = (A121281 n : ℚ)

end A121281

/-! ## A121281.P18023380195511863406

`A098012(A127739(n+1))/A019565(A048645(n+1))`
-/

namespace A121281.P18023380195511863406
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A098012 (A127739 (n + 1)).toNat : ℚ) / (A019565 (A048645 (n + 1)).toNat : ℚ)

end

end A121281.P18023380195511863406

namespace A121281

/-- `A098012(A127739(n+1))/A019565(A048645(n+1))` -/
def P18023380195511863406.Spec : Prop :=
  ∀ n, P18023380195511863406.a n = (A121281 n : ℚ)

end A121281

/-! ## A121281.P12187184173282345235

`A065769(A258566(n+1))`
-/

namespace A121281.P12187184173282345235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065769 (A258566 (n + 1)).toNat

end

end A121281.P12187184173282345235

namespace A121281

/-- `A065769(A258566(n+1))` -/
def P12187184173282345235.Spec : Prop :=
  ∀ n, P12187184173282345235.a n = A121281 n

end A121281

/-!
# A121282: a(n) = ceiling(n*Pi*e).

The programs for A121282, the canonical program `A121282.P1369761665035734199` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121282 has offset 0).

The definition of A121282 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ceil(n*π*e)` (program `A121282.P1369761665035734199`, by `A121282.P1369761665035734199.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121282.P1369761665035734199

`ceil(n*π*e)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121282

/-- `ceil(n*π*e)` -/
def P1369761665035734199.Spec : Prop :=
  ∀ n, P1369761665035734199.a n = A121282 n

theorem P1369761665035734199.correct : P1369761665035734199.Spec := by
  intro n
  simp only [A121282]

end A121282

/-! ## A121282.P16828054464890147372

`A121283(n)+n²%(n+1)`
-/

namespace A121282.P16828054464890147372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + ((n ^ 2 % (n + 1) : ℕ) : ℤ)

end

end A121282.P16828054464890147372

namespace A121282

/-- `A121283(n)+n²%(n+1)` -/
def P16828054464890147372.Spec : Prop :=
  ∀ n, P16828054464890147372.a n = A121282 n

end A121282

/-! ## A121282.P9471659895277809282

`A121283(n)+A057427(n)`
-/

namespace A121282.P9471659895277809282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + A057427 n

end

end A121282.P9471659895277809282

namespace A121282

/-- `A121283(n)+A057427(n)` -/
def P9471659895277809282.Spec : Prop :=
  ∀ n, P9471659895277809282.a n = A121282 n

end A121282

/-! ## A121282.P8920543295246051869

`A121283(n)-A057428(n)`
-/

namespace A121282.P8920543295246051869
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n - A057428 n

end

end A121282.P8920543295246051869

namespace A121282

/-- `A121283(n)-A057428(n)` -/
def P8920543295246051869.Spec : Prop :=
  ∀ n, P8920543295246051869.a n = A121282 n

end A121282

/-! ## A121282.P8185687748209333309

`A121283(n)+1-A000007(n)`
-/

namespace A121282.P8185687748209333309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + (1 - A000007 n)

end

end A121282.P8185687748209333309

namespace A121282

/-- `A121283(n)+1-A000007(n)` -/
def P8185687748209333309.Spec : Prop :=
  ∀ n, P8185687748209333309.a n = A121282 n

end A121282

/-! ## A121282.P6290656123924345315

`A121283(n)+A028235(A006530(n+1))`
-/

namespace A121282.P6290656123924345315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + A028235 (A006530 (n + 1)).toNat

end

end A121282.P6290656123924345315

namespace A121282

/-- `A121283(n)+A028235(A006530(n+1))` -/
def P6290656123924345315.Spec : Prop :=
  ∀ n, P6290656123924345315.a n = A121282 n

end A121282

/-! ## A121282.P9634875324967599507

`A121283(n)+A051903(A005117(n+1))`
-/

namespace A121282.P9634875324967599507
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + A051903 (A005117 (n + 1)).toNat

end

end A121282.P9634875324967599507

namespace A121282

/-- `A121283(n)+A051903(A005117(n+1))` -/
def P9634875324967599507.Spec : Prop :=
  ∀ n, P9634875324967599507.a n = A121282 n

end A121282

/-! ## A121282.P1561613515568817103

`A121283(n)+A051903(A007947(n+1))`
-/

namespace A121282.P1561613515568817103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + A051903 (A007947 (n + 1)).toNat

end

end A121282.P1561613515568817103

namespace A121282

/-- `A121283(n)+A051903(A007947(n+1))` -/
def P1561613515568817103.Spec : Prop :=
  ∀ n, P1561613515568817103.a n = A121282 n

end A121282

/-! ## A121282.P18133904169359400124

`A285718(A285718(n+1)+1)+A121283(n)`
-/

namespace A121282.P18133904169359400124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285718 (A285718 (n + 1) + 1).toNat + A121283 n

end

end A121282.P18133904169359400124

namespace A121282

/-- `A285718(A285718(n+1)+1)+A121283(n)` -/
def P18133904169359400124.Spec : Prop :=
  ∀ n, P18133904169359400124.a n = A121282 n

end A121282

/-! ## A121282.P10494296276967431058

`A121283(n)+A051903(lt[A051903(n+1), 2]+1)`
-/

namespace A121282.P10494296276967431058
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051903 (n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + A051903 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n + 1)

end

end A121282.P10494296276967431058

namespace A121282

/-- `A121283(n)+A051903(lt[A051903(n+1), 2]+1)` -/
def P10494296276967431058.Spec : Prop :=
  ∀ n, P10494296276967431058.a n = A121282 n

end A121282

/-! ## A121282.P15170934032176475925

`record[A121283(A175126(n+1))+and(1, n)]`
-/

namespace A121282.P15170934032176475925
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 (A175126 (n + 1)).toNat + (Nat.land 1 n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121282.P15170934032176475925

namespace A121282

/-- `record[A121283(A175126(n+1))+and(1, n)]` -/
def P15170934032176475925.Spec : Prop :=
  ∀ n, P15170934032176475925.a n = A121282 n

end A121282

/-! ## A121282.P11419114007995347560

`A121283(n)+A051903(eq[1, A046951(n+1)]+1)`
-/

namespace A121282.P11419114007995347560
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046951 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + A051903 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1)

end

end A121282.P11419114007995347560

namespace A121282

/-- `A121283(n)+A051903(eq[1, A046951(n+1)]+1)` -/
def P11419114007995347560.Spec : Prop :=
  ∀ n, P11419114007995347560.a n = A121282 n

end A121282

/-! ## A121282.P6122426410085065690

`A121283(n)+and(1, p?[A175126(n)])`
-/

namespace A121282.P6122426410085065690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175126 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121283 n + Int.land 1 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n))

end

end A121282.P6122426410085065690

namespace A121282

/-- `A121283(n)+and(1, p?[A175126(n)])` -/
def P6122426410085065690.Spec : Prop :=
  ∀ n, P6122426410085065690.a n = A121282 n

end A121282

/-! ## A121282.P9904151892042500467

`A121279(n)+A121283(n)-A032739(n)`
-/

namespace A121282.P9904151892042500467
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121279 n + (A121283 n - A032739 n)

end

end A121282.P9904151892042500467

namespace A121282

/-- `A121279(n)+A121283(n)-A032739(n)` -/
def P9904151892042500467.Spec : Prop :=
  ∀ n, P9904151892042500467.a n = A121282 n

end A121282

/-! ## A121282.P9416616327095513084

`A153152(A121283(n))`
-/

namespace A121282.P9416616327095513084
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153152 (A121283 n).toNat

end

end A121282.P9416616327095513084

namespace A121282

/-- `A153152(A121283(n))` -/
def P9416616327095513084.Spec : Prop :=
  ∀ n, P9416616327095513084.a n = A121282 n

end A121282

/-!
# A121283: a(n) = floor(n*Pi*e).

The programs for A121283, the canonical program `A121283.P11909458141426571489` is in `Seq.B000.C021`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121283 has offset 0).

The definition of A121283 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*π*e)` (program `A121283.P11909458141426571489`, by `A121283.P11909458141426571489.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121283.P11909458141426571489

`floor(n*π*e)`

The canonical program, it is in `Seq.B000.C021`.
-/

namespace A121283

/-- `floor(n*π*e)` -/
def P11909458141426571489.Spec : Prop :=
  ∀ n, P11909458141426571489.a n = A121283 n

theorem P11909458141426571489.correct : P11909458141426571489.Spec := by
  intro n
  simp only [A121283]

end A121283

/-! ## A121283.P15393820827302944799

`A121282(n)+A057428(n)`
-/

namespace A121283.P15393820827302944799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121282 n + A057428 n

end

end A121283.P15393820827302944799

namespace A121283

/-- `A121282(n)+A057428(n)` -/
def P15393820827302944799.Spec : Prop :=
  ∀ n, P15393820827302944799.a n = A121283 n

end A121283

/-! ## A121283.P1762257458620719147

`A121282(n)-A057427(n)`
-/

namespace A121283.P1762257458620719147
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121282 n - A057427 n

end

end A121283.P1762257458620719147

namespace A121283

/-- `A121282(n)-A057427(n)` -/
def P1762257458620719147.Spec : Prop :=
  ∀ n, P1762257458620719147.a n = A121283 n

end A121283

/-! ## A121283.P2738684524994167222

`A000007(n)+A121282(n)-1`
-/

namespace A121283.P2738684524994167222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n + (A121282 n - 1)

end

end A121283.P2738684524994167222

namespace A121283

/-- `A000007(n)+A121282(n)-1` -/
def P2738684524994167222.Spec : Prop :=
  ∀ n, P2738684524994167222.a n = A121283 n

end A121283

/-! ## A121283.P13025585871844639538

`A121282(n)-char[A322589(n+1)]`
-/

namespace A121283.P13025585871844639538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A322589 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121282 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121283.P13025585871844639538

namespace A121283

/-- `A121282(n)-char[A322589(n+1)]` -/
def P13025585871844639538.Spec : Prop :=
  ∀ n, P13025585871844639538.a n = A121283 n

end A121283

/-! ## A121283.P12308135464678786952

`A121282(n)-char[A323368(n+1)]`
-/

namespace A121283.P12308135464678786952
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A323368 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121282 n - ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ)

end

end A121283.P12308135464678786952

namespace A121283

/-- `A121282(n)-char[A323368(n+1)]` -/
def P12308135464678786952.Spec : Prop :=
  ∀ n, P12308135464678786952.a n = A121283 n

end A121283

/-! ## A121283.P3244132422935732090

`A121282(n)-A100019(n)%(n+1)`
-/

namespace A121283.P3244132422935732090
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121282 n - Int.tmod (A100019 n) (n + 1 : ℤ)

end

end A121283.P3244132422935732090

namespace A121283

/-- `A121282(n)-A100019(n)%(n+1)` -/
def P3244132422935732090.Spec : Prop :=
  ∀ n, P3244132422935732090.a n = A121283 n

end A121283

/-! ## A121283.P15685199979159896001

`A121282(n)-val(A001248(n+1)+1, 2)`
-/

namespace A121283.P15685199979159896001
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121282 n - (SequenceMachineLib.valuation (A001248 (n + 1) + 1).toNat 2 : ℤ)

end

end A121283.P15685199979159896001

namespace A121283

/-- `A121282(n)-val(A001248(n+1)+1, 2)` -/
def P15685199979159896001.Spec : Prop :=
  ∀ n, P15685199979159896001.a n = A121283 n

end A121283

/-! ## A121283.P9666647218630032904

`A000007(A099801(n))-(1-A121282(n))`
-/

namespace A121283.P9666647218630032904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 (A099801 n).toNat - (1 - A121282 n)

end

end A121283.P9666647218630032904

namespace A121283

/-- `A000007(A099801(n))-(1-A121282(n))` -/
def P9666647218630032904.Spec : Prop :=
  ∀ n, P9666647218630032904.a n = A121283 n

end A121283

/-! ## A121283.P7029668263651128558

`A032739(n)+A121282(n)-A121279(n)`
-/

namespace A121283.P7029668263651128558
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032739 n + (A121282 n - A121279 n)

end

end A121283.P7029668263651128558

namespace A121283

/-- `A032739(n)+A121282(n)-A121279(n)` -/
def P7029668263651128558.Spec : Prop :=
  ∀ n, P7029668263651128558.a n = A121283 n

end A121283

/-! ## A121283.P4801446428990751839

`A153151(A121282(n))`
-/

namespace A121283.P4801446428990751839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153151 (A121282 n).toNat

end

end A121283.P4801446428990751839

namespace A121283

/-- `A153151(A121282(n))` -/
def P4801446428990751839.Spec : Prop :=
  ∀ n, P4801446428990751839.a n = A121283 n

end A121283

/-!
# A121284: Triangle T(n,k), 1<=k<=n, read by rows given by T(n,k) = A003266(n)/A000045(k).

The programs for A121284, there is no canonical definition to state claims against.
-/

/-! ## A121284.P1032096051794135825

`A003266(row(n)+1)/A000045(col(n)+1)`

The name formula of the sequence (the formula in its OEIS name, parsed automatically).
-/

namespace A121284.P1032096051794135825
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003266 (SequenceMachineLib.triRow n + 1) : ℚ) / (A000045 (SequenceMachineLib.triCol n + 1) : ℚ)

end

end A121284.P1032096051794135825

/-! ## A121284.P15294079798828757860

`A003266(A002024(n+1))/A104763(n+1)`
-/

namespace A121284.P15294079798828757860
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A003266 (A002024 (n + 1)).toNat : ℚ) / (A104763 (n + 1) : ℚ)

end

end A121284.P15294079798828757860

/-! ## A121284.P17420402362421351784

`A193595(A057944(n))/A104763(n+1)`
-/

namespace A121284.P17420402362421351784
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193595 (A057944 n).toNat : ℚ) / (A104763 (n + 1) : ℚ)

end

end A121284.P17420402362421351784

/-! ## A121284.P11014469055380509555

`A193595(A057944(n))/A230871(A059268(n))`
-/

namespace A121284.P11014469055380509555
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193595 (A057944 n).toNat : ℚ) / (A230871 (A059268 n).toNat : ℚ)

end

end A121284.P11014469055380509555

/-! ## A121284.P8541622288474484401

`A193595(A057944(n))/A000045(A002260(n+1))`
-/

namespace A121284.P8541622288474484401
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A193595 (A057944 n).toNat : ℚ) / (A000045 (A002260 (n + 1)).toNat : ℚ)

end

end A121284.P8541622288474484401

/-!
# A121285: a(0) = 1; for n>0, a(n) = (n+3)*2^(n-2)-n*binomial(n-1, floor( (n-1)/2 ))-(n-1)*binomial(n-2,floor((n-2)/2)).

The programs for A121285, the canonical program `A121285.P9254393504255520703` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121285 has offset 0).

The definition of A121285 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 326 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A121285.P1855119041123684050

`A164990(1+n)-A100071(n)`
-/

namespace A121285.P1855119041123684050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164990 (1 + n) - A100071 n

end

end A121285.P1855119041123684050

namespace A121285

/-- `A164990(1+n)-A100071(n)` -/
def P1855119041123684050.Spec : Prop :=
  ∀ n, P1855119041123684050.a n = A121285 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1855119041123684050.correct : P1855119041123684050.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A121285] [A121285.P1855119041123684050.a, A121285.P9254393504255520703.a] [A100071, A100071.P108043524234924627.a, A131352, A131352.P9148997593822617245.a, A164990, A164990.P7616358503839349732.a, A191386, A191386.P5013181058466511668.a, A000034, A000034.P10773112074177680709.a, A004526, A004526.P10084182425416171735.a, A258431, A258431.P10302209761239524539.a]

end A121285

/-! ## A121285.P9254393504255520703

`A131352(n)-2*A191386(n)-A100071(n)`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A121285

/-- `A131352(n)-2*A191386(n)-A100071(n)` -/
def P9254393504255520703.Spec : Prop :=
  ∀ n, P9254393504255520703.a n = A121285 n

theorem P9254393504255520703.correct : P9254393504255520703.Spec := by
  intro n
  simp only [A121285]

end A121285

/-! ## A121285.P8668577259817948421

`A164990(n+1)-(A107373(n+1)+A058622(n))`
-/

namespace A121285.P8668577259817948421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164990 (n + 1) - (A107373 (n + 1) + A058622 n)

end

end A121285.P8668577259817948421

namespace A121285

/-- `A164990(n+1)-(A107373(n+1)+A058622(n))` -/
def P8668577259817948421.Spec : Prop :=
  ∀ n, P8668577259817948421.a n = A121285 n

end A121285

/-! ## A121285.P3576855685834686216

`A107373(n+1)+A164990(n+1)-A189391(n)`
-/

namespace A121285.P3576855685834686216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107373 (n + 1) + (A164990 (n + 1) - A189391 n)

end

end A121285.P3576855685834686216

namespace A121285

/-- `A107373(n+1)+A164990(n+1)-A189391(n)` -/
def P3576855685834686216.Spec : Prop :=
  ∀ n, P3576855685834686216.a n = A121285 n

end A121285

/-! ## A121285.P13169559182296770932

`A164990(n+1)+A001787(n)-A230137(n)`
-/

namespace A121285.P13169559182296770932
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164990 (n + 1) + (A001787 n - A230137 n)

end

end A121285.P13169559182296770932

namespace A121285

/-- `A164990(n+1)+A001787(n)-A230137(n)` -/
def P13169559182296770932.Spec : Prop :=
  ∀ n, P13169559182296770932.a n = A121285 n

/-- Found by the tactic `unfold_references`. -/
theorem P13169559182296770932.correct : P13169559182296770932.Spec := by
  intro n
  simp only [A121285, Nat.add_sub_cancel, A121285.P13169559182296770932.a, A121285.P9254393504255520703.a, A001787, A001787.P15038746391147746720.a, A100071, A100071.P108043524234924627.a, A131352, A131352.P9148997593822617245.a, A164990, A164990.P7616358503839349732.a, A191386, A191386.P5013181058466511668.a, A230137, A230137.P8347840085871938097.a, A000034, A000034.P10773112074177680709.a, A004526, A004526.P10084182425416171735.a, A258431, A258431.P10302209761239524539.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A121285

/-!
# A121287: Numbers such that Sigma(n)*UnitarySigma(n) is divisible by UnitaryPhi(n)*n.

The programs for A121287, there is no canonical definition to state claims against.
-/

/-! ## A121287.P14895375393283825243

`lcm((n+1)*∑{d}[n+1, #], A329940(∑[2^n]))`
-/

namespace A121287.P14895375393283825243
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (((n + 1) * (∑ d ∈ Nat.divisors (f1 n), d) : ℕ) : ℤ) (A329940 (∑ j ∈ Finset.range (n + 1), f2 j))

end

end A121287.P14895375393283825243

/-!
# A121289: a(n) = n/(largest triangular number dividing n).

The programs for A121289, there is no canonical definition to state claims against.
-/

/-! ## A121289.P13430284622739050967

`n/A115017(gcd(n, C(2, n)))`
-/

namespace A121289.P13430284622739050967
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A115017 (Nat.gcd n (Nat.choose 2 n)) : ℚ)

end

end A121289.P13430284622739050967

/-! ## A121289.P4226944443871909684

`n/A115017(round(acot(n)+n))`
-/

namespace A121289.P4226944443871909684
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A115017 (SequenceMachineLib.roundAway (SequenceMachineLib.acot (n : ℝ) + (n : ℝ))).toNat : ℚ)

end

end A121289.P4226944443871909684

/-! ## A121289.P2882428593838869113

`n/A115017(abs(1-n)+1)`
-/

namespace A121289.P2882428593838869113
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n : ℚ) / (A115017 (|1 - (n : ℤ)| + 1).toNat : ℚ)

end

end A121289.P2882428593838869113

/-! ## A121289.P9598522233711887274

`A262437(n^A191646(n))`
-/

namespace A121289.P9598522233711887274
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262437 (SequenceMachineLib.roundAway ((n : ℚ) ^ (A191646 n : ℤ))).toNat

end

end A121289.P9598522233711887274

/-!
# A121290: a(n) = (2^prime(n) - 8)/24 for n>=2.

The programs for A121290, the canonical program `A121290.P5615855219350300262` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121290 has offset 2).

The definition of A121290 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A121290.P5615855219350300262

`(2^A000040(n+2)-8)/24`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121290

/-- `(2^A000040(n+2)-8)/24` -/
def P5615855219350300262.Spec : Prop :=
  ∀ n, P5615855219350300262.a n = (A121290 (n + 2) : ℚ)

end A121290

/-! ## A121290.P3680720132211812139

`floor(A283107(n+1)/3)`
-/

namespace A121290.P3680720132211812139
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A283107 (n + 1) : ℚ) / 3⌋

end

end A121290.P3680720132211812139

namespace A121290

/-- `floor(A283107(n+1)/3)` -/
def P3680720132211812139.Spec : Prop :=
  ∀ n, P3680720132211812139.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P14125478284337983064

`floor(A126614(2+n)/8)`
-/

namespace A121290.P14125478284337983064
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A126614 (2 + n) : ℚ) / 8⌋

end

end A121290.P14125478284337983064

namespace A121290

/-- `floor(A126614(2+n)/8)` -/
def P14125478284337983064.Spec : Prop :=
  ∀ n, P14125478284337983064.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P4770238028590101558

`A328284(p?[2*n+1])`
-/

namespace A121290.P4770238028590101558
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328284 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A121290.P4770238028590101558

namespace A121290

/-- `A328284(p?[2*n+1])` -/
def P4770238028590101558.Spec : Prop :=
  ∀ n, P4770238028590101558.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P6800129859345132578

`floor(2^A154115(n+1)/3)`
-/

namespace A121290.P6800129859345132578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(2 : ℚ) ^ (A154115 (n + 1) : ℤ) / 3⌋

end

end A121290.P6800129859345132578

namespace A121290

/-- `floor(2^A154115(n+1)/3)` -/
def P6800129859345132578.Spec : Prop :=
  ∀ n, P6800129859345132578.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P16527621986794077253

`A002450(A067076(1+n))`
-/

namespace A121290.P16527621986794077253
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002450 (A067076 (1 + n)).toNat

end

end A121290.P16527621986794077253

namespace A121290

/-- `A002450(A067076(1+n))` -/
def P16527621986794077253.Spec : Prop :=
  ∀ n, P16527621986794077253.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P15404789556682711704

`A001045(A154115(n+1))`
-/

namespace A121290.P15404789556682711704
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001045 (A154115 (n + 1)).toNat

end

end A121290.P15404789556682711704

namespace A121290

/-- `A001045(A154115(n+1))` -/
def P15404789556682711704.Spec : Prop :=
  ∀ n, P15404789556682711704.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P9545799897316522046

`A092808(A268174(n+1))`
-/

namespace A121290.P9545799897316522046
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092808 (A268174 (n + 1)).toNat

end

end A121290.P9545799897316522046

namespace A121290

/-- `A092808(A268174(n+1))` -/
def P9545799897316522046.Spec : Prop :=
  ∀ n, P9545799897316522046.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P13489451993208771835

`A096773(A040976(n+2))`
-/

namespace A121290.P13489451993208771835
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096773 (A040976 (n + 2)).toNat

end

end A121290.P13489451993208771835

namespace A121290

/-- `A096773(A040976(n+2))` -/
def P13489451993208771835.Spec : Prop :=
  ∀ n, P13489451993208771835.a n = A121290 (n + 2)

end A121290

/-! ## A121290.P12183724495295989119

`A336398(A006093(n+2))`
-/

namespace A121290.P12183724495295989119
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336398 (A006093 (n + 2)).toNat

end

end A121290.P12183724495295989119

namespace A121290

/-- `A336398(A006093(n+2))` -/
def P12183724495295989119.Spec : Prop :=
  ∀ n, P12183724495295989119.a n = A121290 (n + 2)

end A121290

/-!
# A121291: Rounded partial sum of atomic weights of first n elements.

The programs for A121291, there is no canonical definition to state claims against.
-/

/-! ## A121291.P2277166966425894472

`∑[∑[A001511(A050342(2*(n+1)))]]`
-/

namespace A121291.P2277166966425894472
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A050342 (2 * (n + 1))).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121291.P2277166966425894472

/-! ## A121291.P10074010700445887554

`A028387(n)+A001221(A400626(n+2))`
-/

namespace A121291.P10074010700445887554
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028387 n + A001221 (A400626 (n + 2)).toNat

end

end A121291.P10074010700445887554

/-! ## A121291.P5072877942374355098

`∑[A018252(n+1)+A001221(A326648(n))]`
-/

namespace A121291.P5072877942374355098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A018252 (n + 1) + A001221 (A326648 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121291.P5072877942374355098

/-! ## A121291.P7860030883454988794

`A002522(n+2)-A130255(A298143(n+4))`
-/

namespace A121291.P7860030883454988794
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002522 (n + 2) - A130255 (A298143 (n + 4)).toNat

end

end A121291.P7860030883454988794

/-! ## A121291.P13541426746984836217

`A183147(A281151(n+1))`
-/

namespace A121291.P13541426746984836217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A183147 (A281151 (n + 1)).toNat

end

end A121291.P13541426746984836217

/-!
# A121292: a(n) = Bell(3*n+1).

The programs for A121292, the canonical program `A121292.P11684611243156005255` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121292 has offset 0).

The definition of A121292 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000110(3*n+1)` (program `A121292.P11684611243156005255`, by `A121292.P11684611243156005255.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121292.P11684611243156005255

`A000110(3*n+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121292

/-- `A000110(3*n+1)` -/
def P11684611243156005255.Spec : Prop :=
  ∀ n, P11684611243156005255.a n = A121292 n

theorem P11684611243156005255.correct : P11684611243156005255.Spec := by
  intro n
  simp only [A121292]

end A121292

/-! ## A121292.P1304336184257783142

`A216333(Δ[n²])`
-/

namespace A121292.P1304336184257783142
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216333 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A121292.P1304336184257783142

namespace A121292

/-- `A216333(Δ[n²])` -/
def P1304336184257783142.Spec : Prop :=
  ∀ n, P1304336184257783142.a n = A121292 n

end A121292

/-! ## A121292.P599490120953312691

`A011971(∑[9*n])`
-/

namespace A121292.P599490120953312691
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  9 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011971 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A121292.P599490120953312691

namespace A121292

/-- `A011971(∑[9*n])` -/
def P599490120953312691.Spec : Prop :=
  ∀ n, P599490120953312691.a n = A121292 n

end A121292

/-! ## A121292.P6377807672283203221

`A134715(2*(n+1))`
-/

namespace A121292.P6377807672283203221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A134715 (2 * (n + 1))

end

end A121292.P6377807672283203221

namespace A121292

/-- `A134715(2*(n+1))` -/
def P6377807672283203221.Spec : Prop :=
  ∀ n, P6377807672283203221.a n = A121292 n

end A121292

/-! ## A121292.P16638164188213147222

`A188164(1+6*n)`
-/

namespace A121292.P16638164188213147222
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188164 (1 + 6 * n)

end

end A121292.P16638164188213147222

namespace A121292

/-- `A188164(1+6*n)` -/
def P16638164188213147222.Spec : Prop :=
  ∀ n, P16638164188213147222.a n = A121292 n

end A121292

/-!
# A121293: a(n) = Bell(3*n+2).

The programs for A121293, the canonical program `A121293.P4324738036396896625` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A121293 has offset 0).

The definition of A121293 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000110(3*n+2)` (program `A121293.P4324738036396896625`, by `A121293.P4324738036396896625.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A121293.P4324738036396896625

`A000110(3*n+2)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A121293

/-- `A000110(3*n+2)` -/
def P4324738036396896625.Spec : Prop :=
  ∀ n, P4324738036396896625.a n = A121293 n

theorem P4324738036396896625.correct : P4324738036396896625.Spec := by
  intro n
  simp only [A121293]

end A121293

/-! ## A121293.P11903539472550793098

`A216079(2*(n+1))`
-/

namespace A121293.P11903539472550793098
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216079 (2 * (n + 1))

end

end A121293.P11903539472550793098

namespace A121293

/-- `A216079(2*(n+1))` -/
def P11903539472550793098.Spec : Prop :=
  ∀ n, P11903539472550793098.a n = A121293 n

end A121293

/-! ## A121293.P9998588370251099079

`A216333(2*(n+1))`
-/

namespace A121293.P9998588370251099079
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A216333 (2 * (n + 1))

end

end A121293.P9998588370251099079

namespace A121293

/-- `A216333(2*(n+1))` -/
def P9998588370251099079.Spec : Prop :=
  ∀ n, P9998588370251099079.a n = A121293 n

end A121293

/-! ## A121293.P8529469500949230579

`A188164(6*n+3)`
-/

namespace A121293.P8529469500949230579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A188164 (6 * n + 3)

end

end A121293.P8529469500949230579

namespace A121293

/-- `A188164(6*n+3)` -/
def P8529469500949230579.Spec : Prop :=
  ∀ n, P8529469500949230579.a n = A121293 n

end A121293

/-! ## A121293.P9064244140526165126

`A285013(6*n+3)`
-/

namespace A121293.P9064244140526165126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285013 (6 * n + 3)

end

end A121293.P9064244140526165126

namespace A121293

/-- `A285013(6*n+3)` -/
def P9064244140526165126.Spec : Prop :=
  ∀ n, P9064244140526165126.a n = A121293 n

end A121293

/-!
# A121294: a(m^2) = m^3; a(m^2+k) = m^3 + k*m, 0 <= k <= m; a(m*(m+1)) = (m+1)*m^2; a(m*(m+1)+k) = (m+1)m^2 + k*(2m+1), 0 <= k <= m+1; a((m+1)^2) = (m+1)^3.

The programs for A121294, there is no canonical definition to state claims against.
-/

/-! ## A121294.P11651776471711929906

`∑[dr(lcm(82, A000267(n)))]`
-/

namespace A121294.P11651776471711929906
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (Int.lcm 82 (A000267 n) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121294.P11651776471711929906

/-! ## A121294.P514123046624400394

`∑[A026741(floor(1/Δ[sqrt(n)]))]`
-/

namespace A121294.P514123046624400394
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 ⌊1 / (f2 (n + 1) - f2 n)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121294.P514123046624400394

/-! ## A121294.P3057198263685172957

`∑[A107128(floor(1/Δ[sqrt(n)]))]`
-/

namespace A121294.P3057198263685172957
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (n : ℝ)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107128 ⌊1 / (f2 (n + 1) - f2 n)⌋.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121294.P3057198263685172957

/-! ## A121294.P9183475533316298521

`∑[A232091(n+1)-floor(sqrt(n))²]`
-/

namespace A121294.P9183475533316298521
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232091 (n + 1) - (Nat.sqrt n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121294.P9183475533316298521

/-! ## A121294.P17261353958760322229

`∑[A106617(8*floor(sqrt(4*n+1)))]`
-/

namespace A121294.P17261353958760322229
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106617 (8 * Nat.sqrt (4 * n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A121294.P17261353958760322229

/-!
# A121295: Descending dungeons: for definition see Comments lines.

The programs for A121295, there is no canonical definition to state claims against.
-/

/-! ## A121295.P6585229202669130172

`A131011(n)+A121263(n)`
-/

namespace A121295.P6585229202669130172
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131011 (n + 10) + A121263 (n + 10)

end

end A121295.P6585229202669130172

/-! ## A121295.P7356867535342127306

`A131011(n)+A121266(∑[n]+n)`
-/

namespace A121295.P7356867535342127306
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131011 (n + 10) + A121266 (∑ j ∈ Finset.range (n + 1), f1 j + n + 10)

end

end A121295.P7356867535342127306

/-! ## A121295.P10741291559383005401

`A131011(n)+record[A121266(A061579(n))]`
-/

namespace A121295.P10741291559383005401
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A061579 n).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131011 (n + 10) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121295.P10741291559383005401

/-! ## A121295.P10138147329704669245

`A131011(n)+record[A121266(A316964(n))]`
-/

namespace A121295.P10138147329704669245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A316964 n).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131011 (n + 10) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121295.P10138147329704669245

/-! ## A121295.P7961198662442622325

`A131011(n)+record[A121266(A175631(n+1))]`
-/

namespace A121295.P7961198662442622325
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121266 ((A175631 (n + 1)).toNat + 10)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131011 (n + 10) + f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A121295.P7961198662442622325

/-!
# A121296: Descending dungeons: like A121295 but read subscripts from top downwards.

The programs for A121296, there is no canonical definition to state claims against.
-/

/-! ## A121296.P18363397571515832300

`A128916(n)+A121295(n)`
-/

namespace A121296.P18363397571515832300
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128916 (n + 10) + A121295 (n + 10)

end

end A121296.P18363397571515832300

/-! ## A121296.P11200731416381708472

`A130287(n)+A121263(n)`
-/

namespace A121296.P11200731416381708472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130287 (n + 10) + A121263 (n + 10)

end

end A121296.P11200731416381708472

/-! ## A121296.P6628085474629425350

`A131012(n)+A121265(n)`
-/

namespace A121296.P6628085474629425350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131012 n + A121265 (n + 10)

end

end A121296.P6628085474629425350

/-! ## A121296.P7176362009424130931

`A130287(n)+and(-1, A121266(n*(n+3)/2))`
-/

namespace A121296.P7176362009424130931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130287 (n + 10) + Int.land (-1) (A121266 ((SequenceMachineLib.roundAway ((n : ℚ) * ((n + 3 : ℚ) / 2))).toNat + 10))

end

end A121296.P7176362009424130931

/-! ## A121296.P9563788144677950284

`A130287(n)+A121266(A000096(n))`
-/

namespace A121296.P9563788144677950284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130287 (n + 10) + A121266 ((A000096 n).toNat + 10)

end

end A121296.P9563788144677950284

/-!
# A121298: Triangle read by rows: T(n,k) is the number of directed column-convex polyominoes of area n and height k (1<=k<=n; here by the height of a polyomino one means the number of lines of slope -1 that pass through the centers of the polyomino cells).

The programs for A121298, there is no canonical definition to state claims against.
-/

/-! ## A121298.P288050804911569013

`A130259(C(A000961(n+1), A277880(n+1)))`
-/

namespace A121298.P288050804911569013
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130259 (Nat.choose (A000961 (n + 1)).toNat (A277880 (n + 1)).toNat)

end

end A121298.P288050804911569013

/-! ## A121298.P826390491348715409

`and(dr(A228135(3*(n+1))), A228117(n))`
-/

namespace A121298.P826390491348715409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (SequenceMachineLib.digitalRoot (A228135 (3 * (n + 1))) : ℤ) (A228117 n)

end

end A121298.P826390491348715409

/-! ## A121298.P7635551799783645026

`A184964(A013609(n))+A099089(n)`
-/

namespace A121298.P7635551799783645026
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184964 (A013609 n).toNat + A099089 n

end

end A121298.P7635551799783645026

/-! ## A121298.P9416526209667096567

`A241709(A153199(n))+A099089(n)`
-/

namespace A121298.P9416526209667096567
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241709 (A153199 n).toNat + A099089 n

end

end A121298.P9416526209667096567

/-!
# A121299: Sum of the heights of all directed column-convex polyominoes of area n; here by the height of a polyomino one means the number of lines of slope -1 that pass through the centers of the polyomino cells.

The programs for A121299, there is no canonical definition to state claims against.
-/

/-! ## A121299.P11661169751947783739

`∑{#}[n, (#+1)*A121298(C(n+1, 2)+#+1)]`
-/

namespace A121299.P11661169751947783739
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k + 1 : ℤ) * A121298 (Nat.choose (n + 1) 2 + (k + 1))

end

end A121299.P11661169751947783739

/-! ## A121299.P3077499540290895439

`A002266(A108198(n)+A001629(2*(n+2)))`
-/

namespace A121299.P3077499540290895439
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002266 (A108198 n + A001629 (2 * (n + 2))).toNat

end

end A121299.P3077499540290895439

