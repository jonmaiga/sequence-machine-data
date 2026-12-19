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
import Seq.B000.C045
import Seq.B000.C046
import Seq.B000.C047
import Seq.B000.C050
import Seq.B000.C051
import Seq.B001.C000
import Seq.B001.C001
import Seq.B001.C002
import Seq.B001.C003
import Seq.B001.C004
import Seq.B001.C005
import Seq.B001.C007
import Seq.B001.C008
import Seq.B001.C010
import Seq.B001.C011
import Seq.B001.C012
import Seq.B001.C013
import Seq.B001.C014
import Seq.B002.C000
import Seq.B002.C001
import Seq.B002.C004
import Seq.B002.C006
import Seq.B002.C007
import Seq.B003.C000
import Seq.B003.C004
import Seq.B004.C000
import Seq.B004.C002
import Seq.B004.C003
import Seq.B005.C000
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C002
import Seq.B007.C000
import Seq.B007.C001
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
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A317400: Positive integers that have exactly ten representations of the form 1 + p1 * (1 + p2* ... * (1 + p_j)...), where [p1, ..., p_j] is a (possibly empty) list of distinct primes.

The programs for A317400, there is no canonical definition to state claims against.
-/

/-! ## A317400.P17320346077506017775

`A317390(A056000(n+7))`
-/

namespace A317400.P17320346077506017775
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317390 (A056000 (n + 7)).toNat

end

end A317400.P17320346077506017775

/-!
# A317403: a(n)=(-1)^((n-2)*(n-1)/2)*2^(n-1)*n^(n-3).

The programs for A317403, the canonical program `A317403.P651488262558900771` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317403 has offset 1).

The definition of A317403 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A317403.P651488262558900771

`(-1)^((n-1)*n/2)*2^n*(n+1)^(n-2)`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317403

/-- `(-1)^((n-1)*n/2)*2^n*(n+1)^(n-2)` -/
def P651488262558900771.Spec : Prop :=
  ∀ n, P651488262558900771.a n = (A317403 (n + 1) : ℝ)

end A317403

/-! ## A317403.P8661129141959368084

`A317450(n+1)/A006125(n)²`
-/

namespace A317403.P8661129141959368084
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317450 (n + 1) : ℚ) / (A006125 n ^ 2 : ℚ)

end

end A317403.P8661129141959368084

namespace A317403

/-- `A317450(n+1)/A006125(n)²` -/
def P8661129141959368084.Spec : Prop :=
  ∀ n, P8661129141959368084.a n = (A317403 (n + 1) : ℚ)

end A317403

/-! ## A317403.P16936914097111331659

`A317450(n+1)/A062758(A011782(n))`
-/

namespace A317403.P16936914097111331659
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317450 (n + 1) : ℚ) / (A062758 (A011782 n).toNat : ℚ)

end

end A317403.P16936914097111331659

namespace A317403

/-- `A317450(n+1)/A062758(A011782(n))` -/
def P16936914097111331659.Spec : Prop :=
  ∀ n, P16936914097111331659.a n = (A317403 (n + 1) : ℚ)

end A317403

/-!
# A317404: a(n) = 3*n*(2^n - 1).

The programs for A317404, the canonical program `A317404.P15895309766879522071` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317404 has offset 0).

The definition of A317404 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*n*(2^n-1)` (program `A317404.P15895309766879522071`, by `A317404.P15895309766879522071.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A317404.P15895309766879522071

`3*n*(2^n-1)`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317404

/-- `3*n*(2^n-1)` -/
def P15895309766879522071.Spec : Prop :=
  ∀ n, P15895309766879522071.a n = A317404 n

theorem P15895309766879522071.correct : P15895309766879522071.Spec := by
  intro n
  simp only [A317404]

end A317404

/-! ## A317404.P9387643504563538879

`6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` with `a(0)=0, a(1)=3, a(2)=18, a(3)=63`
-/

namespace A317404.P9387643504563538879
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 3, 18, 63] fun n a =>
  6 * a (n - 1) - 13 * a (n - 2) + 12 * a (n - 3) - 4 * a (n - 4)

end

end A317404.P9387643504563538879

namespace A317404

/-- `6*a(n-1)-13*a(n-2)+12*a(n-3)-4*a(n-4)` -/
def P9387643504563538879.Spec : Prop :=
  ∀ n, P9387643504563538879.a n = A317404 n

/-- Found by the tactic `recursion_induction`. -/
theorem P9387643504563538879.correct : P9387643504563538879.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A317404, Nat.add_sub_cancel, A317404.P9387643504563538879.a, A317404.P15895309766879522071.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A317404, Nat.add_sub_cancel, A317404.P9387643504563538879.a, A317404.P15895309766879522071.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [h1, h2, h3, h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A317404

/-! ## A317404.P6802504264003032039

`n*∑[2*a(n-1)]` with `a(0)=0, a(1)=3`
-/

namespace A317404.P6802504264003032039
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 3] fun n f1 =>
  2 * f1 (n - 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317404.P6802504264003032039

namespace A317404

/-- `n*∑[2*a(n-1)]` -/
def P6802504264003032039.Spec : Prop :=
  ∀ n, (P6802504264003032039.a n : ℤ) = A317404 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6802504264003032039.correct : P6802504264003032039.Spec := by
  sequence_tactic Tactics.keepers_merged [A317404] [A317404.P6802504264003032039.f1, A317404.P6802504264003032039.a, A317404.P15895309766879522071.a] []

end A317404

/-! ## A317404.P6043430256515324155

`abs(3*n*or(1, -2^n))`
-/

namespace A317404.P6043430256515324155
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n : ℤ) * Int.lor 1 (-(2 ^ n : ℤ))|

end

end A317404.P6043430256515324155

namespace A317404

/-- `abs(3*n*or(1, -2^n))` -/
def P6043430256515324155.Spec : Prop :=
  ∀ n, P6043430256515324155.a n = A317404 n

end A317404

/-! ## A317404.P10933565860244715732

`-(3*n*or(1, -2^n))`
-/

namespace A317404.P10933565860244715732
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((3 * n : ℤ) * Int.lor 1 (-(2 ^ n : ℤ)))

end

end A317404.P10933565860244715732

namespace A317404

/-- `-(3*n*or(1, -2^n))` -/
def P10933565860244715732.Spec : Prop :=
  ∀ n, P10933565860244715732.a n = A317404 n

end A317404

/-! ## A317404.P8828359412559196581

`abs(3*n*xor(1, -2^n))`
-/

namespace A317404.P8828359412559196581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(3 * n : ℤ) * Int.xor 1 (-(2 ^ n : ℤ))|

end

end A317404.P8828359412559196581

namespace A317404

/-- `abs(3*n*xor(1, -2^n))` -/
def P8828359412559196581.Spec : Prop :=
  ∀ n, P8828359412559196581.a n = A317404 n

end A317404

/-! ## A317404.P3539431753361010695

`-(3*n*xor(1, -2^n))`
-/

namespace A317404.P3539431753361010695
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(3 * ((n : ℤ) * Int.xor 1 (-(2 ^ n : ℤ))))

end

end A317404.P3539431753361010695

namespace A317404

/-- `-(3*n*xor(1, -2^n))` -/
def P3539431753361010695.Spec : Prop :=
  ∀ n, P3539431753361010695.a n = A317404 n

end A317404

/-! ## A317404.P13359839201279778688

`∑[A074494(n+1)-2]`
-/

namespace A317404.P13359839201279778688
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A074494 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317404.P13359839201279778688

namespace A317404

/-- `∑[A074494(n+1)-2]` -/
def P13359839201279778688.Spec : Prop :=
  ∀ n, P13359839201279778688.a n = A317404 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13359839201279778688.correct : P13359839201279778688.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317404] [A317404.P13359839201279778688.f1, A317404.P13359839201279778688.a, A317404.P15895309766879522071.a] [A074494, A074494.P8976744825370551499.a]

end A317404

/-! ## A317404.P11616005088479876790

`record[n*(A077958(n)-1)]`
-/

namespace A317404.P11616005088479876790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * (A077958 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317404.P11616005088479876790

namespace A317404

/-- `record[n*(A077958(n)-1)]` -/
def P11616005088479876790.Spec : Prop :=
  ∀ n, P11616005088479876790.a n = A317404 n

end A317404

/-! ## A317404.P10103489839806611130

`A048477(n)-A016777(n)`
-/

namespace A317404.P10103489839806611130
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048477 n - A016777 n

end

end A317404.P10103489839806611130

namespace A317404

/-- `A048477(n)-A016777(n)` -/
def P10103489839806611130.Spec : Prop :=
  ∀ n, P10103489839806611130.a n = A317404 n

/-- Found by the tactic `unfold_references`. -/
theorem P10103489839806611130.correct : P10103489839806611130.Spec := by
  intro n
  simp only [A317404, Nat.add_sub_cancel, A317404.P10103489839806611130.a, A317404.P15895309766879522071.a, A016777, A016777.P9931792138852554157.a, A048477, A048477.P4668765606070532470.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317404

/-! ## A317404.P2728952837138805146

`A066524(n)+2*A066524(n)`
-/

namespace A317404.P2728952837138805146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066524 n + 2 * A066524 n

end

end A317404.P2728952837138805146

namespace A317404

/-- `A066524(n)+2*A066524(n)` -/
def P2728952837138805146.Spec : Prop :=
  ∀ n, P2728952837138805146.a n = A317404 n

/-- Found by the tactic `unfold_references`. -/
theorem P2728952837138805146.correct : P2728952837138805146.Spec := by
  intro n
  simp only [A317404, Nat.add_sub_cancel, A317404.P2728952837138805146.a, A317404.P15895309766879522071.a, A066524, A066524.P7942145865934771605.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317404

/-! ## A317404.P5876472056028749503

`A000225(n)*A016777(n)-A000225(n)`
-/

namespace A317404.P5876472056028749503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n * A016777 n - A000225 n

end

end A317404.P5876472056028749503

namespace A317404

/-- `A000225(n)*A016777(n)-A000225(n)` -/
def P5876472056028749503.Spec : Prop :=
  ∀ n, P5876472056028749503.a n = A317404 n

/-- Found by the tactic `unfold_references`. -/
theorem P5876472056028749503.correct : P5876472056028749503.Spec := by
  intro n
  simp only [A317404, Nat.add_sub_cancel, A317404.P5876472056028749503.a, A317404.P15895309766879522071.a, A000225, A000225.P6535533121115206393.a, A016777, A016777.P9931792138852554157.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317404

/-! ## A317404.P1190781173814849796

`A000079(n)*A008585(n)-A008585(n)`
-/

namespace A317404.P1190781173814849796
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n * A008585 n - A008585 n

end

end A317404.P1190781173814849796

namespace A317404

/-- `A000079(n)*A008585(n)-A008585(n)` -/
def P1190781173814849796.Spec : Prop :=
  ∀ n, P1190781173814849796.a n = A317404 n

/-- Found by the tactic `unfold_references`. -/
theorem P1190781173814849796.correct : P1190781173814849796.Spec := by
  intro n
  simp only [A317404, Nat.add_sub_cancel, A317404.P1190781173814849796.a, A317404.P15895309766879522071.a, A000079, A000079.P10855139691139572931.a, A008585, A008585.P13732812384316341435.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317404

/-! ## A317404.P4419821845751772772

`A000225(n)*A033627(n+2)-A000225(n)`
-/

namespace A317404.P4419821845751772772
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 n * A033627 (n + 2) - A000225 n

end

end A317404.P4419821845751772772

namespace A317404

/-- `A000225(n)*A033627(n+2)-A000225(n)` -/
def P4419821845751772772.Spec : Prop :=
  ∀ n, P4419821845751772772.a n = A317404 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4419821845751772772.correct : P4419821845751772772.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317404] [A317404.P4419821845751772772.a, A317404.P15895309766879522071.a] [A000225, A000225.P6535533121115206393.a, A033627, A033627.P2311132704957428460.a]

end A317404

/-! ## A317404.P9041224197843000584

`n*A068293(n+1)/2`
-/

namespace A317404.P9041224197843000584
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A068293 (n + 1) : ℚ) / 2

end

end A317404.P9041224197843000584

namespace A317404

/-- `n*A068293(n+1)/2` -/
def P9041224197843000584.Spec : Prop :=
  ∀ n, P9041224197843000584.a n = (A317404 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9041224197843000584.correct : P9041224197843000584.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317404] [A317404.P9041224197843000584.a, A317404.P15895309766879522071.a] [A068293, A068293.P8754097377432460261.a]

end A317404

/-! ## A317404.P4338325826343849745

`n*A061776(2*n)/2`
-/

namespace A317404.P4338325826343849745
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A061776 (2 * n) : ℚ) / 2

end

end A317404.P4338325826343849745

namespace A317404

/-- `n*A061776(2*n)/2` -/
def P4338325826343849745.Spec : Prop :=
  ∀ n, P4338325826343849745.a n = (A317404 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4338325826343849745.correct : P4338325826343849745.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317404] [A317404.P4338325826343849745.a, A317404.P15895309766879522071.a] [A061776, A061776.P6419063357440924845.a]

end A317404

/-! ## A317404.P12349173275166470661

`A000225(n)*A008588(n)/2`
-/

namespace A317404.P12349173275166470661
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A000225 n * A008588 n : ℚ) / 2

end

end A317404.P12349173275166470661

namespace A317404

/-- `A000225(n)*A008588(n)/2` -/
def P12349173275166470661.Spec : Prop :=
  ∀ n, P12349173275166470661.a n = (A317404 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12349173275166470661.correct : P12349173275166470661.Spec := by
  intro n
  simp only [A317404, Nat.add_sub_cancel, A317404.P12349173275166470661.a, A317404.P15895309766879522071.a, A000225, A000225.P6535533121115206393.a, A008588, A008588.P12386450284809463491.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317404

/-! ## A317404.P3960356405407415288

`∑{#}[n, 3*n*C(n, #+1)]`
-/

namespace A317404.P3960356405407415288
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), 3 * n * Nat.choose n (k + 1)

end

end A317404.P3960356405407415288

namespace A317404

/-- `∑{#}[n, 3*n*C(n, #+1)]` -/
def P3960356405407415288.Spec : Prop :=
  ∀ n, (P3960356405407415288.a n : ℤ) = A317404 n

end A317404

/-! ## A317404.P8446222689771183489

`A036290(n)-A178759(n)`
-/

namespace A317404.P8446222689771183489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036290 n - A178759 n

end

end A317404.P8446222689771183489

namespace A317404

/-- `A036290(n)-A178759(n)` -/
def P8446222689771183489.Spec : Prop :=
  ∀ n, P8446222689771183489.a n = A317404 n

/-- Found by the tactic `unfold_references`. -/
theorem P8446222689771183489.correct : P8446222689771183489.Spec := by
  intro n
  simp only [A317404, Nat.add_sub_cancel, A317404.P8446222689771183489.a, A317404.P15895309766879522071.a, A036290, A036290.P13464595081009669665.a, A178759, A178759.P8288006381962297201.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317404

/-!
# A317405: a(n) = n * A001353(n).

The programs for A317405, the canonical program `A317405.P26191873803755320` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317405 has offset 1).

The definition of A317405 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `(n+1)*A001353(n+1)` (program `A317405.P26191873803755320`, by `A317405.P26191873803755320.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A317405.P231720815332851115

`ogf((1-x^2)/(1-8x+18x^2-8x^3+x^4))`
-/

namespace A317405.P231720815332851115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -1] [1, -8, 18, -8, 1] n

end

end A317405.P231720815332851115

namespace A317405

/-- `ogf((1-x^2)/(1-8x+18x^2-8x^3+x^4))` -/
def P231720815332851115.Spec : Prop :=
  ∀ n, P231720815332851115.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P231720815332851115.correct : P231720815332851115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P231720815332851115.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a]

end A317405

/-! ## A317405.P4171336156593500211

`8*a(n-1)-18*a(n-2)+8*a(n-3)-a(n-4)` with `a(0)=1, a(1)=8, a(2)=45, a(3)=224`
-/

namespace A317405.P4171336156593500211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 8, 45, 224] fun n a =>
  8 * a (n - 1) - 18 * a (n - 2) + 8 * a (n - 3) - a (n - 4)

end

end A317405.P4171336156593500211

namespace A317405

/-- `8*a(n-1)-18*a(n-2)+8*a(n-3)-a(n-4)` -/
def P4171336156593500211.Spec : Prop :=
  ∀ n, P4171336156593500211.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4171336156593500211.correct : P4171336156593500211.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P4171336156593500211.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a]

end A317405

/-! ## A317405.P26191873803755320

`(n+1)*A001353(n+1)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A317405

/-- `(n+1)*A001353(n+1)` -/
def P26191873803755320.Spec : Prop :=
  ∀ n, P26191873803755320.a n = A317405 (n + 1)

theorem P26191873803755320.correct : P26191873803755320.Spec := by
  intro n
  simp only [A317405, Nat.add_sub_cancel]

end A317405

/-! ## A317405.P625163816436556624

`(n+1)*∑[floor((sqrt(3)+2)*a(n-1))]` with `a(0)=1`
-/

namespace A317405.P625163816436556624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  ⌊(Real.sqrt (3 : ℝ) + 2) * (f1 (n - 1) : ℝ)⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317405.P625163816436556624

namespace A317405

/-- `(n+1)*∑[floor((sqrt(3)+2)*a(n-1))]` -/
def P625163816436556624.Spec : Prop :=
  ∀ n, P625163816436556624.a n = A317405 (n + 1)

end A317405

/-! ## A317405.P3703812468731584788

`(n+1)*∑[4*a(n-1)-a(n-2)]` with `a(0)=1, a(1)=3`
-/

namespace A317405.P3703812468731584788
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n f1 =>
  4 * f1 (n - 1) - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317405.P3703812468731584788

namespace A317405

/-- `(n+1)*∑[4*a(n-1)-a(n-2)]` -/
def P3703812468731584788.Spec : Prop :=
  ∀ n, P3703812468731584788.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3703812468731584788.correct : P3703812468731584788.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P3703812468731584788.f1, A317405.P3703812468731584788.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a]

end A317405

/-! ## A317405.P38757844653554016

`abs((n+1)*A125905(n))`
-/

namespace A317405.P38757844653554016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |(n + 1 : ℤ) * A125905 n|

end

end A317405.P38757844653554016

namespace A317405

/-- `abs((n+1)*A125905(n))` -/
def P38757844653554016.Spec : Prop :=
  ∀ n, P38757844653554016.a n = A317405 (n + 1)

end A317405

/-! ## A317405.P5760576756132781473

`(n+1)*Δ[A061278(n)]`
-/

namespace A317405.P5760576756132781473
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061278 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A317405.P5760576756132781473

namespace A317405

/-- `(n+1)*Δ[A061278(n)]` -/
def P5760576756132781473.Spec : Prop :=
  ∀ n, P5760576756132781473.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5760576756132781473.correct : P5760576756132781473.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P5760576756132781473.f1, A317405.P5760576756132781473.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A061278, A061278.P11758963265108169364.a]

end A317405

/-! ## A317405.P2660223916509420133

`(n+1)*A259592(2*n)`
-/

namespace A317405.P2660223916509420133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A259592 (2 * n)

end

end A317405.P2660223916509420133

namespace A317405

/-- `(n+1)*A259592(2*n)` -/
def P2660223916509420133.Spec : Prop :=
  ∀ n, P2660223916509420133.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2660223916509420133.correct : P2660223916509420133.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P2660223916509420133.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A259592, A259592.P966930489864251433.a]

end A317405

/-! ## A317405.P11816136151832718296

`(n+1)*A108412(Δ[n²])`
-/

namespace A317405.P11816136151832718296
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A108412 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A317405.P11816136151832718296

namespace A317405

/-- `(n+1)*A108412(Δ[n²])` -/
def P11816136151832718296.Spec : Prop :=
  ∀ n, P11816136151832718296.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11816136151832718296.correct : P11816136151832718296.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P11816136151832718296.f1, A317405.P11816136151832718296.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A108412, A108412.P3507575666877578854.a]

end A317405

/-! ## A317405.P4481532609115489337

`(n+1)*∑[A001835(n+1)]`
-/

namespace A317405.P4481532609115489337
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001835 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317405.P4481532609115489337

namespace A317405

/-- `(n+1)*∑[A001835(n+1)]` -/
def P4481532609115489337.Spec : Prop :=
  ∀ n, P4481532609115489337.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4481532609115489337.correct : P4481532609115489337.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P4481532609115489337.f1, A317405.P4481532609115489337.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A001835, A001835.P17952656133348368422.a]

end A317405

/-! ## A317405.P12416988818223483776

`(n+1)*∑[A079935(n+1)]`
-/

namespace A317405.P12416988818223483776
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079935 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317405.P12416988818223483776

namespace A317405

/-- `(n+1)*∑[A079935(n+1)]` -/
def P12416988818223483776.Spec : Prop :=
  ∀ n, P12416988818223483776.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12416988818223483776.correct : P12416988818223483776.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P12416988818223483776.f1, A317405.P12416988818223483776.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A079935, A079935.P8837609554070530735.a]

end A317405

/-! ## A317405.P2180330076231162680

`(n+1)*Δ[A101265(n+1)]`
-/

namespace A317405.P2180330076231162680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101265 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A317405.P2180330076231162680

namespace A317405

/-- `(n+1)*Δ[A101265(n+1)]` -/
def P2180330076231162680.Spec : Prop :=
  ∀ n, P2180330076231162680.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2180330076231162680.correct : P2180330076231162680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P2180330076231162680.f1, A317405.P2180330076231162680.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A101265, A101265.P10630159839354914086.a]

end A317405

/-! ## A317405.P8833421623558976974

`(n+1)*Δ[A101879(n+1)]`
-/

namespace A317405.P8833421623558976974
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101879 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (f1 (n + 1) - f1 n)

end

end A317405.P8833421623558976974

namespace A317405

/-- `(n+1)*Δ[A101879(n+1)]` -/
def P8833421623558976974.Spec : Prop :=
  ∀ n, P8833421623558976974.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8833421623558976974.correct : P8833421623558976974.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P8833421623558976974.f1, A317405.P8833421623558976974.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A101879, A101879.P8864909696960729645.a]

end A317405

/-! ## A317405.P9800886313609683329

`(n+1)*(A072110(n+1)-1)`
-/

namespace A317405.P9800886313609683329
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (A072110 (n + 1) - 1)

end

end A317405.P9800886313609683329

namespace A317405

/-- `(n+1)*(A072110(n+1)-1)` -/
def P9800886313609683329.Spec : Prop :=
  ∀ n, P9800886313609683329.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9800886313609683329.correct : P9800886313609683329.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P9800886313609683329.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A072110, A072110.P11874822658663533086.a]

end A317405

/-! ## A317405.P11403918870463229855

`(n+1)*A002530(2*(n+1))`
-/

namespace A317405.P11403918870463229855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A002530 (2 * (n + 1))

end

end A317405.P11403918870463229855

namespace A317405

/-- `(n+1)*A002530(2*(n+1))` -/
def P11403918870463229855.Spec : Prop :=
  ∀ n, P11403918870463229855.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11403918870463229855.correct : P11403918870463229855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P11403918870463229855.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A002530, A002530.P2191391178083288675.a]

end A317405

/-! ## A317405.P1273597689863031207

`(n+1)/2*A052530(n+1)`
-/

namespace A317405.P1273597689863031207
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 2 * (A052530 (n + 1) : ℚ)

end

end A317405.P1273597689863031207

namespace A317405

/-- `(n+1)/2*A052530(n+1)` -/
def P1273597689863031207.Spec : Prop :=
  ∀ n, P1273597689863031207.a n = (A317405 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1273597689863031207.correct : P1273597689863031207.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P1273597689863031207.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A052530, A052530.P4486985900610601816.a]

end A317405

/-! ## A317405.P1231089310198841615

`(n+1)*A249578(3*(n+1))`
-/

namespace A317405.P1231089310198841615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * A249578 (3 * (n + 1))

end

end A317405.P1231089310198841615

namespace A317405

/-- `(n+1)*A249578(3*(n+1))` -/
def P1231089310198841615.Spec : Prop :=
  ∀ n, P1231089310198841615.a n = A317405 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1231089310198841615.correct : P1231089310198841615.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P1231089310198841615.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A249578, A249578.P17689307767235872708.a]

end A317405

/-! ## A317405.P10800656148595929241

`(n+1)/3*A005320(n+1)`
-/

namespace A317405.P10800656148595929241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / 3 * (A005320 (n + 1) : ℚ)

end

end A317405.P10800656148595929241

namespace A317405

/-- `(n+1)/3*A005320(n+1)` -/
def P10800656148595929241.Spec : Prop :=
  ∀ n, P10800656148595929241.a n = (A317405 (n + 1) : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10800656148595929241.correct : P10800656148595929241.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317405] [A317405.P10800656148595929241.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A005320, A005320.P13982231631067851633.a]

end A317405

/-! ## A317405.P5938079956985249814

`(n+1)*∑[A048788(2*n+1)]`
-/

namespace A317405.P5938079956985249814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048788 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317405.P5938079956985249814

namespace A317405

/-- `(n+1)*∑[A048788(2*n+1)]` -/
def P5938079956985249814.Spec : Prop :=
  ∀ n, P5938079956985249814.a n = A317405 (n + 1)

/-- Found by the tactic `window7_closers_references`. -/
theorem P5938079956985249814.correct : P5938079956985249814.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317405] [A317405.P5938079956985249814.f1, A317405.P5938079956985249814.a, A317405.P26191873803755320.a] [A001353, A001353.P13512861713370832559.a, A048788, A048788.P6090502968987335348.a]

end A317405

/-! ## A317405.P7139394644547191527

`(n+1)/(n+3)*A207836(n+3)`
-/

namespace A317405.P7139394644547191527
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) / (n + 3 : ℚ) * (A207836 (n + 3) : ℚ)

end

end A317405.P7139394644547191527

namespace A317405

/-- `(n+1)/(n+3)*A207836(n+3)` -/
def P7139394644547191527.Spec : Prop :=
  ∀ n, P7139394644547191527.a n = (A317405 (n + 1) : ℚ)

end A317405

/-!
# A317406: Expansion of e.g.f. sin(x/(1 - x)).

The programs for A317406, there is no canonical definition to state claims against.
-/

/-! ## A317406.P181808378807767025

`A271269(n+1)-A154449(A001530(n))`
-/

namespace A317406.P181808378807767025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271269 (n + 1) - A154449 (A001530 n).toNat

end

end A317406.P181808378807767025

/-!
# A317407: The "OOPS" numbers -- numbers with ones in all odd-numbered positions of the binary representation of n.

The programs for A317407, the canonical program `A317407.P2584308412122888384` is in `Seq.B004.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317407 has offset 1).

The definition of A317407 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 445 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A317407.P2584308412122888384

`record[A258746(n+1)]`

The canonical program, it is in `Seq.B004.C003`.
-/

namespace A317407

/-- `record[A258746(n+1)]` -/
def P2584308412122888384.Spec : Prop :=
  ∀ n, P2584308412122888384.a n = A317407 (n + 1)

theorem P2584308412122888384.correct : P2584308412122888384.Spec := by
  intro n
  simp only [A317407, Nat.add_sub_cancel]

end A317407

/-! ## A317407.P3217716366430597249

`record[A284120(A117120(n+1))]`
-/

namespace A317407.P3217716366430597249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284120 (A117120 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317407.P3217716366430597249

namespace A317407

/-- `record[A284120(A117120(n+1))]` -/
def P3217716366430597249.Spec : Prop :=
  ∀ n, P3217716366430597249.a n = A317407 (n + 1)

end A317407

/-! ## A317407.P1689809374219594108

`record[A035327(A380185(n))]`
-/

namespace A317407.P1689809374219594108
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035327 (A380185 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317407.P1689809374219594108

namespace A317407

/-- `record[A035327(A380185(n))]` -/
def P1689809374219594108.Spec : Prop :=
  ∀ n, P1689809374219594108.a n = A317407 (n + 1)

end A317407

/-! ## A317407.P697240319951776759

`A053645(A033053(2+n))`
-/

namespace A317407.P697240319951776759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053645 (A033053 (2 + n)).toNat

end

end A317407.P697240319951776759

namespace A317407

/-- `A053645(A033053(2+n))` -/
def P697240319951776759.Spec : Prop :=
  ∀ n, P697240319951776759.a n = A317407 (n + 1)

end A317407

/-! ## A317407.P1880463025783465245

`record[A006068(A154436(n+1))]`
-/

namespace A317407.P1880463025783465245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006068 (A154436 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317407.P1880463025783465245

namespace A317407

/-- `record[A006068(A154436(n+1))]` -/
def P1880463025783465245.Spec : Prop :=
  ∀ n, P1880463025783465245.a n = A317407 (n + 1)

end A317407

/-! ## A317407.P4314677474738675209

`record[A165199(A054429(n+1))]`
-/

namespace A317407.P4314677474738675209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165199 (A054429 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317407.P4314677474738675209

namespace A317407

/-- `record[A165199(A054429(n+1))]` -/
def P4314677474738675209.Spec : Prop :=
  ∀ n, P4314677474738675209.a n = A317407 (n + 1)

end A317407

/-!
# A317408: a(n) = n * Fibonacci(2n).

The programs for A317408, the canonical program `A317408.P2987593433869053727` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317408 has offset 0).

The definition of A317408 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `n*A000045(2*n)` (program `A317408.P2987593433869053727`, by `A317408.P2987593433869053727.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A317408.P10028256640135452882

`ogf((x-x^3)/(1-6x+11x^2-6x^3+x^4))`
-/

namespace A317408.P10028256640135452882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 1, 0, -1] [1, -6, 11, -6, 1] n

end

end A317408.P10028256640135452882

namespace A317408

/-- `ogf((x-x^3)/(1-6x+11x^2-6x^3+x^4))` -/
def P10028256640135452882.Spec : Prop :=
  ∀ n, P10028256640135452882.a n = A317408 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10028256640135452882.correct : P10028256640135452882.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317408] [A317408.P10028256640135452882.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a]

end A317408

/-! ## A317408.P10668422814070760855

`n*A001906(n)`
-/

namespace A317408.P10668422814070760855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A001906 n

end

end A317408.P10668422814070760855

namespace A317408

/-- `n*A001906(n)` -/
def P10668422814070760855.Spec : Prop :=
  ∀ n, P10668422814070760855.a n = A317408 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10668422814070760855.correct : P10668422814070760855.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317408] [A317408.P10668422814070760855.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A001906, A001906.P15149022156944616941.a]

end A317408

/-! ## A317408.P2987593433869053727

`n*A000045(2*n)`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A317408

/-- `n*A000045(2*n)` -/
def P2987593433869053727.Spec : Prop :=
  ∀ n, P2987593433869053727.a n = A317408 n

theorem P2987593433869053727.correct : P2987593433869053727.Spec := by
  intro n
  simp only [A317408]

end A317408

/-! ## A317408.P12910969344195208497

`6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` with `a(0)=0, a(1)=1, a(2)=6, a(3)=24`
-/

namespace A317408.P12910969344195208497
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 6, 24] fun n a =>
  6 * a (n - 1) - 11 * a (n - 2) + 6 * a (n - 3) - a (n - 4)

end

end A317408.P12910969344195208497

namespace A317408

/-- `6*a(n-1)-11*a(n-2)+6*a(n-3)-a(n-4)` -/
def P12910969344195208497.Spec : Prop :=
  ∀ n, P12910969344195208497.a n = A317408 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12910969344195208497.correct : P12910969344195208497.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317408] [A317408.P12910969344195208497.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a]

end A317408

/-! ## A317408.P10080121614140702846

`n*round((ϕ+1)^n/sqrt(5))`
-/

namespace A317408.P10080121614140702846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * SequenceMachineLib.roundAway ((Real.goldenRatio + 1) ^ n / Real.sqrt (5 : ℝ))

end

end A317408.P10080121614140702846

namespace A317408

/-- `n*round((ϕ+1)^n/sqrt(5))` -/
def P10080121614140702846.Spec : Prop :=
  ∀ n, P10080121614140702846.a n = A317408 n

end A317408

/-! ## A317408.P6013732970533920966

`∑[A377857(n+2)]`
-/

namespace A317408.P6013732970533920966
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377857 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317408.P6013732970533920966

namespace A317408

/-- `∑[A377857(n+2)]` -/
def P6013732970533920966.Spec : Prop :=
  ∀ n, P6013732970533920966.a n = A317408 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P6013732970533920966.correct : P6013732970533920966.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317408] [A317408.P6013732970533920966.f1, A317408.P6013732970533920966.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A377857, A377857.P1123388521160344201.a]

end A317408

/-! ## A317408.P15880382992021890850

`∑{#}[n, C(n, #)*A023607(#)]`
-/

namespace A317408.P15880382992021890850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (Nat.choose n k : ℤ) * A023607 k

end

end A317408.P15880382992021890850

namespace A317408

/-- `∑{#}[n, C(n, #)*A023607(#)]` -/
def P15880382992021890850.Spec : Prop :=
  ∀ n, P15880382992021890850.a n = A317408 n

end A317408

/-! ## A317408.P3908702360242020035

`∑{d}[n, A000010(#)*A088305(n)]`
-/

namespace A317408.P3908702360242020035
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), A000010 d * A088305 n

end

end A317408.P3908702360242020035

namespace A317408

/-- `∑{d}[n, A000010(#)*A088305(n)]` -/
def P3908702360242020035.Spec : Prop :=
  ∀ n, P3908702360242020035.a n = A317408 n

end A317408

/-! ## A317408.P1426969052933860563

`A045925(2*n)/2`
-/

namespace A317408.P1426969052933860563
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045925 (2 * n) : ℚ) / 2

end

end A317408.P1426969052933860563

namespace A317408

/-- `A045925(2*n)/2` -/
def P1426969052933860563.Spec : Prop :=
  ∀ n, P1426969052933860563.a n = (A317408 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P1426969052933860563.correct : P1426969052933860563.Spec := by
  intro n
  simp only [A317408, Nat.add_sub_cancel, A317408.P1426969052933860563.a, A317408.P2987593433869053727.a, A000045, A000045.P11838749114346432762.a, A045925, A045925.P2609971174242523106.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | ((try field_simp); ring_nf)

end A317408

/-! ## A317408.P17016361716027899430

`n*A097134(n)/3`
-/

namespace A317408.P17016361716027899430
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A097134 n : ℚ) / 3

end

end A317408.P17016361716027899430

namespace A317408

/-- `n*A097134(n)/3` -/
def P17016361716027899430.Spec : Prop :=
  ∀ n, P17016361716027899430.a n = (A317408 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17016361716027899430.correct : P17016361716027899430.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317408] [A317408.P17016361716027899430.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A097134, A097134.P3214108059133272328.a]

end A317408

/-! ## A317408.P3094549420992309597

`n*A111282(n+1)/2`
-/

namespace A317408.P3094549420992309597
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A111282 (n + 1) : ℚ) / 2

end

end A317408.P3094549420992309597

namespace A317408

/-- `n*A111282(n+1)/2` -/
def P3094549420992309597.Spec : Prop :=
  ∀ n, P3094549420992309597.a n = (A317408 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P3094549420992309597.correct : P3094549420992309597.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317408] [A317408.P3094549420992309597.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A111282, A111282.P8020910357550751149.a]

end A317408

/-! ## A317408.P4934795624631463756

`A001871(n)-A059509(n+1)`
-/

namespace A317408.P4934795624631463756
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001871 n - A059509 (n + 1)

end

end A317408.P4934795624631463756

namespace A317408

/-- `A001871(n)-A059509(n+1)` -/
def P4934795624631463756.Spec : Prop :=
  ∀ n, P4934795624631463756.a n = A317408 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4934795624631463756.correct : P4934795624631463756.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317408] [A317408.P4934795624631463756.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A001871, A001871.P11548629244035987798.a, A059509, A059509.P2193854242965822801.a]

end A317408

/-! ## A317408.P14313505085807341496

`A117202(n+1)-(A117202(n)+A001519(n+1))`
-/

namespace A317408.P14313505085807341496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117202 (n + 1) - (A117202 n + A001519 (n + 1))

end

end A317408.P14313505085807341496

namespace A317408

/-- `A117202(n+1)-(A117202(n)+A001519(n+1))` -/
def P14313505085807341496.Spec : Prop :=
  ∀ n, P14313505085807341496.a n = A317408 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P14313505085807341496.correct : P14313505085807341496.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317408] [A317408.P14313505085807341496.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A001519, A001519.P3024448327137573148.a, A117202, A117202.P118908068388569557.a]

end A317408

/-! ## A317408.P2040514568705755971

`n*A054888(n)/5`
-/

namespace A317408.P2040514568705755971
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A054888 n : ℚ) / 5

end

end A317408.P2040514568705755971

namespace A317408

/-- `n*A054888(n)/5` -/
def P2040514568705755971.Spec : Prop :=
  ∀ n, P2040514568705755971.a n = (A317408 n : ℚ)

end A317408

/-! ## A317408.P6539413082063207428

`n*A201157(n+1)/5`
-/

namespace A317408.P6539413082063207428
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) * A201157 (n + 1) : ℚ) / 5

end

end A317408.P6539413082063207428

namespace A317408

/-- `n*A201157(n+1)/5` -/
def P6539413082063207428.Spec : Prop :=
  ∀ n, P6539413082063207428.a n = (A317408 n : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P6539413082063207428.correct : P6539413082063207428.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317408] [A317408.P6539413082063207428.a, A317408.P2987593433869053727.a] [A000045, A000045.P11838749114346432762.a, A201157, A201157.P16464963827805204860.a]

end A317408

/-! ## A317408.P14063349104038844537

`A390525(2*n)/(2*n+1)`
-/

namespace A317408.P14063349104038844537
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A390525 (2 * n) : ℚ) / (2 * n + 1 : ℚ)

end

end A317408.P14063349104038844537

namespace A317408

/-- `A390525(2*n)/(2*n+1)` -/
def P14063349104038844537.Spec : Prop :=
  ∀ n, P14063349104038844537.a n = (A317408 n : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P14063349104038844537.correct : P14063349104038844537.Spec := by
  intro n
  simp only [A317408, Nat.add_sub_cancel, A317408.P14063349104038844537.a, A317408.P2987593433869053727.a, A000045, A000045.P11838749114346432762.a, A390525, A390525.P327141548468234781.a, A000217, A000217.P10269402890581615239.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A317408

/-! ## A317408.P852563821342308448

`∑{#}[n-1, n*C(2*n-(#+1), #)]`
-/

namespace A317408.P852563821342308448
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, n * Nat.choose ((2 * n : ℤ) - (k + 1 : ℤ)).toNat k

end

end A317408.P852563821342308448

namespace A317408

/-- `∑{#}[n-1, n*C(2*n-(#+1), #)]` -/
def P852563821342308448.Spec : Prop :=
  ∀ n, (P852563821342308448.a n : ℤ) = A317408 n

end A317408

/-!
# A317409: Expansion of e.g.f. cos(x/(1 - x)).

The programs for A317409, there is no canonical definition to state claims against.
-/

/-! ## A317409.P10987481423537279238

`A165137(n)-A000720(A203000(n))`
-/

namespace A317409.P10987481423537279238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165137 n - A000720 (A203000 n).toNat

end

end A317409.P10987481423537279238

/-! ## A317409.P5978119786951514077

`1-A034973(A112317(n+1))`
-/

namespace A317409.P5978119786951514077
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A034973 (A112317 (n + 1)).toNat

end

end A317409.P5978119786951514077

/-!
# A317410: Expansion of e.g.f. sec(x/(1 - x)).

The programs for A317410, there is no canonical definition to state claims against.
-/

/-! ## A317410.P4389514373245737080

`round(A279201(n)/lcm(n+1, n+2))`
-/

namespace A317410.P4389514373245737080
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A279201 n : ℚ) / (Nat.lcm (n + 1) (n + 2) : ℚ))

end

end A317410.P4389514373245737080

/-! ## A317410.P15481297876797152778

`A063953(A000110(n))-n`
-/

namespace A317410.P15481297876797152778
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063953 (A000110 n).toNat - (n : ℤ)

end

end A317410.P15481297876797152778

/-!
# A317411: Expansion of e.g.f. tanh(x/(1 - x)).

The programs for A317411, there is no canonical definition to state claims against.
-/

/-! ## A317411.P15756408018223243918

`∑[∑{e}[n+1, #]-∑{p}[A321511(n)², #]]`
-/

namespace A317411.P15756408018223243918
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321511 n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ p ∈ Nat.primeFactors (f2 n), Nat.factorization (f2 n) p : ℕ) : ℤ) - ((∑ p ∈ Nat.primeFactors (f3 n).natAbs, p : ℕ) : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317411.P15756408018223243918

/-! ## A317411.P14437818510001513187

`floor((A028387(n)-A003178(3*n))/4)`
-/

namespace A317411.P14437818510001513187
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A028387 n - A003178 (3 * n) : ℚ) / 4⌋

end

end A317411.P14437818510001513187

/-!
# A317413: Continued fraction for binary expansion of Liouville's number interpreted in base 2 (A092874).

The programs for A317413, there is no canonical definition to state claims against.
-/

/-! ## A317413.P7731180409213444876

`A359838(n)%A359878(3*n)²`
-/

namespace A317413.P7731180409213444876
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A359838 n) (A359878 (3 * n) ^ 2)

end

end A317413.P7731180409213444876

/-! ## A317413.P12695584700152438177

`A359838(n)%A278531(A278614(n))`
-/

namespace A317413.P12695584700152438177
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A359838 n) (A278531 (A278614 n).toNat)

end

end A317413.P12695584700152438177

/-!
# A317415: Squares visited by a (1,4)-leaper (or giraffe) on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=0.

The programs for A317415, there is no canonical definition to state claims against.
-/

/-! ## A317415.P8229103100232712007

`A317416(n+1)-1`
-/

namespace A317415.P8229103100232712007
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317416 (n + 1) - 1

end

end A317415.P8229103100232712007

/-! ## A317415.P7604133408120284432

`A023443(A317416(1+n))`
-/

namespace A317415.P7604133408120284432
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A317416 (1 + n)).toNat

end

end A317415.P7604133408120284432

/-! ## A317415.P6724369309579220570

`A023444(A317416(n+1)+1)`
-/

namespace A317415.P6724369309579220570
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A317416 (n + 1) + 1).toNat

end

end A317415.P6724369309579220570

/-! ## A317415.P7937055079831420574

`A289207(A317416(n+1)+1)`
-/

namespace A317415.P7937055079831420574
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A317416 (n + 1) + 1).toNat

end

end A317415.P7937055079831420574

/-! ## A317415.P5126362491046647685

`A140106(2*A317416(n+1))`
-/

namespace A317415.P5126362491046647685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (2 * A317416 (n + 1)).toNat

end

end A317415.P5126362491046647685

/-! ## A317415.P17923091681377689143

`(A323470(n+1)+A317416(n+1))%A323469(n+1)`
-/

namespace A317415.P17923091681377689143
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323470 (n + 1) + A317416 (n + 1)) (A323469 (n + 1))

end

end A317415.P17923091681377689143

/-!
# A317416: Squares visited by a (1,4)-leaper (or giraffe) on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=1.

The programs for A317416, there is no canonical definition to state claims against.
-/

/-! ## A317416.P14089821565406720161

`A317415(n)+1`
-/

namespace A317416.P14089821565406720161
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317415 n + 1

end

end A317416.P14089821565406720161

/-! ## A317416.P8933276022093225448

`A328399(2*A317415(n))`
-/

namespace A317416.P8933276022093225448
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328399 (2 * A317415 n).toNat

end

end A317416.P8933276022093225448

/-! ## A317416.P11215649464945898531

`A008619(2*A317415(n))`
-/

namespace A317416.P11215649464945898531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A317415 n).toNat

end

end A317416.P11215649464945898531

/-! ## A317416.P2574757774535314281

`A080513(2*A317415(n))`
-/

namespace A317416.P2574757774535314281
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080513 (2 * A317415 n).toNat

end

end A317416.P2574757774535314281

/-! ## A317416.P1973698468876041299

`A008611(3*A317415(n))`
-/

namespace A317416.P1973698468876041299
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A317415 n).toNat

end

end A317416.P1973698468876041299

/-! ## A317416.P4132850700062023780

`A008620(3*A317415(n))`
-/

namespace A317416.P4132850700062023780
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A317415 n).toNat

end

end A317416.P4132850700062023780

/-! ## A317416.P18175386391896241910

`A008621(4*A317415(n))`
-/

namespace A317416.P18175386391896241910
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * A317415 n).toNat

end

end A317416.P18175386391896241910

/-! ## A317416.P6536972964143701453

`A103221(6*A317415(n))`
-/

namespace A317416.P6536972964143701453
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (6 * A317415 n).toNat

end

end A317416.P6536972964143701453

/-!
# A317417: Numbers missing from A317415.

The programs for A317417, there is no canonical definition to state claims against.
-/

/-! ## A317417.P3920243023875491891

`A317418(n+1)-1`
-/

namespace A317417.P3920243023875491891
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317418 (n + 1) - 1

end

end A317417.P3920243023875491891

/-!
# A317418: Numbers missing from A317416.

The programs for A317418, there is no canonical definition to state claims against.
-/

/-! ## A317418.P13007493880971448024

`A317417(1+n)+1`
-/

namespace A317418.P13007493880971448024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317417 (1 + n) + 1

end

end A317418.P13007493880971448024

/-!
# A317421: a(n) = Sum_{k=1..n} binomial(n-1,k-1)*prime(k)*n!/k!.

The programs for A317421, the canonical program `A317421.P6160939922431200088` is in `Seq.B001.C012`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317421 has offset 1).

The definition of A317421 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A317421.P6160939922431200088

`∑{#}[n, C(n, #)*A000040(#+1)*(n+1)!/(#+1)!]`

The canonical program, it is in `Seq.B001.C012`.
-/

namespace A317421

/-- `∑{#}[n, C(n, #)*A000040(#+1)*(n+1)!/(#+1)!]` -/
def P6160939922431200088.Spec : Prop :=
  ∀ n, P6160939922431200088.a n = (A317421 (n + 1) : ℚ)

end A317421

/-!
# A317424: Number of nXn 0..1 arrays with every element unequal to 0, 1, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317424, there is no canonical definition to state claims against.
-/

/-! ## A317424.P10601625492811316351

`A317429(∑[4*n]+1)`
-/

namespace A317424.P10601625492811316351
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A317424.P10601625492811316351

/-! ## A317424.P10452969488625534053

`record[A317429(Δ[A235355(n)])]`
-/

namespace A317424.P10452969488625534053
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317424.P10452969488625534053

/-! ## A317424.P13138390511061780351

`record[A317429(A001844(∑{digits}[n, #]))]`
-/

namespace A317424.P13138390511061780351
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A001844 ((SequenceMachineLib.digits10 (f2 n)).map fun (x : ℕ) => x).sum).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317424.P13138390511061780351

/-! ## A317424.P11082315783135542819

`record[gcd(A114327(n), A317429(n+1))]`
-/

namespace A317424.P11082315783135542819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A114327 n) (A317429 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317424.P11082315783135542819

/-!
# A317425: Number of nX4 0..1 arrays with every element unequal to 0, 1, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317425, there is no canonical definition to state claims against.
-/

/-! ## A317425.P17038203793451807586

`A317429(∑[n+3]+7)`
-/

namespace A317425.P17038203793451807586
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A317425.P17038203793451807586

/-!
# A317426: Number of nX5 0..1 arrays with every element unequal to 0, 1, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317426, there is no canonical definition to state claims against.
-/

/-! ## A317426.P11634508423152386539

`A317429(A167499(n+3))`
-/

namespace A317426.P11634508423152386539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A167499 (n + 3)).toNat

end

end A317426.P11634508423152386539

/-! ## A317426.P7676492059641412075

`A317429(A374005(n+1))`
-/

namespace A317426.P7676492059641412075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A374005 (n + 1)).toNat

end

end A317426.P7676492059641412075

/-!
# A317427: Number of nX6 0..1 arrays with every element unequal to 0, 1, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317427, there is no canonical definition to state claims against.
-/

/-! ## A317427.P6657557022807419614

`A317429(A056115(n)+21)`
-/

namespace A317427.P6657557022807419614
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A056115 n + 21).toNat

end

end A317427.P6657557022807419614

/-! ## A317427.P13201623508335369993

`A317429(A374007(n+1))`
-/

namespace A317427.P13201623508335369993
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A374007 (n + 1)).toNat

end

end A317427.P13201623508335369993

/-!
# A317428: Number of n X 7 0..1 arrays with every element unequal to 0, 1, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317428, there is no canonical definition to state claims against.
-/

/-! ## A317428.P7124427163685384293

`A317429(A167487(n+5))`
-/

namespace A317428.P7124427163685384293
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A167487 (n + 5)).toNat

end

end A317428.P7124427163685384293

/-! ## A317428.P1682737849531728392

`A317429(A374008(n+1))`
-/

namespace A317428.P1682737849531728392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317429 (A374008 (n + 1)).toNat

end

end A317428.P1682737849531728392

/-!
# A317430: Number of nXn 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317430, there is no canonical definition to state claims against.
-/

/-! ## A317430.P2839961504456419015

`A317436(∑[4*n]+1)`
-/

namespace A317430.P2839961504456419015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A317430.P2839961504456419015

/-! ## A317430.P3787590123104374125

`record[A317436(Δ[A235355(n)])]`
-/

namespace A317430.P3787590123104374125
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317430.P3787590123104374125

/-! ## A317430.P15061735910051784757

`record[A317436(Δ[A079824(n+1)])]`
-/

namespace A317430.P15061735910051784757
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079824 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317430.P15061735910051784757

/-! ## A317430.P10898428837142498474

`record[A003982(n)*A317436(n+1)]`
-/

namespace A317430.P10898428837142498474
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A317436 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317430.P10898428837142498474

/-!
# A317431: Number of nX3 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317431, there is no canonical definition to state claims against.
-/

/-! ## A317431.P1283531891519018971

`A317436(∑[n+2]+4)`
-/

namespace A317431.P1283531891519018971
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A317431.P1283531891519018971

/-!
# A317432: Number of nX4 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317432, there is no canonical definition to state claims against.
-/

/-! ## A317432.P8716747151256942153

`A317436(∑[n+2]+n+8)`
-/

namespace A317432.P8716747151256942153
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (∑ j ∈ Finset.range (n + 1), f1 j + (n + 8))

end

end A317432.P8716747151256942153

/-!
# A317433: Number of nX5 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317433, there is no canonical definition to state claims against.
-/

/-! ## A317433.P15323528355191382496

`A317436(A374005(n+1))`
-/

namespace A317433.P15323528355191382496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (A374005 (n + 1)).toNat

end

end A317433.P15323528355191382496

/-!
# A317434: Number of nX6 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317434, there is no canonical definition to state claims against.
-/

/-! ## A317434.P7269692630399932138

`A317436(A374007(n+1))`
-/

namespace A317434.P7269692630399932138
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (A374007 (n + 1)).toNat

end

end A317434.P7269692630399932138

/-!
# A317435: Number of nX7 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317435, there is no canonical definition to state claims against.
-/

/-! ## A317435.P13689742711868169679

`A317436(A374008(n+1))`
-/

namespace A317435.P13689742711868169679
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317436 (A374008 (n + 1)).toNat

end

end A317435.P13689742711868169679

/-!
# A317436: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 3, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317436, there is no canonical definition to state claims against.
-/

/-! ## A317436.P1232052086252252978

`A316130(n+1)+A173636(A174545(n))`
-/

namespace A317436.P1232052086252252978
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (n + 1) + A173636 (A174545 n).toNat

end

end A317436.P1232052086252252978

/-! ## A317436.P10135336448549739308

`A316130(n+1)+A031298(A282230(n+1))`
-/

namespace A317436.P10135336448549739308
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (n + 1) + A031298 (A282230 (n + 1)).toNat

end

end A317436.P10135336448549739308

/-! ## A317436.P10832313502802851953

`A316130(n+1)-A305633(A334709(n+1))`
-/

namespace A317436.P10832313502802851953
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (n + 1) - A305633 (A334709 (n + 1)).toNat

end

end A317436.P10832313502802851953

/-! ## A317436.P5764447691737705234

`A316130(n+1)+A316717(A316576(n+1))²`
-/

namespace A317436.P5764447691737705234
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (n + 1) + A316717 (A316576 (n + 1)).toNat ^ 2

end

end A317436.P5764447691737705234

/-! ## A317436.P13750438322580324053

`A316130(n+1)+A011737(A022171(n))`
-/

namespace A317436.P13750438322580324053
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316130 (n + 1) + A011737 (A022171 n).toNat

end

end A317436.P13750438322580324053

/-!
# A317437: Squares visited by a (1,5)-leaper on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=0.

The programs for A317437, there is no canonical definition to state claims against.
-/

/-! ## A317437.P8320729615771796804

`A317438(n+1)-1`
-/

namespace A317437.P8320729615771796804
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317438 (n + 1) - 1

end

end A317437.P8320729615771796804

/-! ## A317437.P1380525661441038531

`xor(1, A317438(1+n))`
-/

namespace A317437.P1380525661441038531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A317438 (1 + n))

end

end A317437.P1380525661441038531

/-! ## A317437.P11673752089043661589

`A004442(A317438(n+1))`
-/

namespace A317437.P11673752089043661589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A317438 (n + 1)).toNat

end

end A317437.P11673752089043661589

/-! ## A317437.P11986630113873504368

`A023444(A317438(n+1)+1)`
-/

namespace A317437.P11986630113873504368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A317438 (n + 1) + 1).toNat

end

end A317437.P11986630113873504368

/-! ## A317437.P17636144181309727902

`A140106(2*A317438(n+1))`
-/

namespace A317437.P17636144181309727902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (2 * A317438 (n + 1)).toNat

end

end A317437.P17636144181309727902

/-! ## A317437.P14474531219258869653

`(A323470(n+1)+A317438(n+1))%A323469(n+1)`
-/

namespace A317437.P14474531219258869653
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A323470 (n + 1) + A317438 (n + 1)) (A323469 (n + 1))

end

end A317437.P14474531219258869653

/-!
# A317438: Squares visited by a (1,5)-leaper on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=1.

The programs for A317438, there is no canonical definition to state claims against.
-/

/-! ## A317438.P14980569158061535795

`A317437(n)+1`
-/

namespace A317438.P14980569158061535795
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317437 n + 1

end

end A317438.P14980569158061535795

/-! ## A317438.P10742761127527781350

`xor(1, A317437(xor(1, xor(1, n))))`
-/

namespace A317438.P10742761127527781350
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A317437 (Nat.xor 1 (Nat.xor 1 n)))

end

end A317438.P10742761127527781350

/-! ## A317438.P1640545675214867760

`A004442(A317437(n))`
-/

namespace A317438.P1640545675214867760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A317437 n).toNat

end

end A317438.P1640545675214867760

/-! ## A317438.P16767129324198857854

`A008619(2*A317437(n))`
-/

namespace A317438.P16767129324198857854
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A317437 n).toNat

end

end A317438.P16767129324198857854

/-! ## A317438.P15177480701164111255

`A145979(2*A317437(n))`
-/

namespace A317438.P15177480701164111255
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A145979 (2 * A317437 n).toNat

end

end A317438.P15177480701164111255

/-! ## A317438.P319383126355601670

`A158416(2*A317437(n))`
-/

namespace A317438.P319383126355601670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158416 (2 * A317437 n).toNat

end

end A317438.P319383126355601670

/-!
# A317442: a(1) = a(2) = 1; for n >= 3, a(n) = a(t(n)) + a(n-t(n)) where t = A000195.

The programs for A317442, there is no canonical definition to state claims against.
-/

/-! ## A317442.P10617102018209421481

`∑[A285080(A161460(n+3)+n)]`
-/

namespace A317442.P10617102018209421481
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A285080 (A161460 (n + 3) + (n : ℤ)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317442.P10617102018209421481

/-! ## A317442.P18104116020508522159

`A004526(lt[A271269(n+1), A274404(3*n+1)])`
-/

namespace A317442.P18104116020508522159
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A271269 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274404 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A317442.P18104116020508522159

/-! ## A317442.P1222277261217868606

`A008619(lt[A029842(3*n+1), A229273(n+1)])`
-/

namespace A317442.P1222277261217868606
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029842 (3 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A229273 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A317442.P1222277261217868606

/-! ## A317442.P3410383991820901410

`A065033(lt[A171917(3*n+1), n+1])`
-/

namespace A317442.P3410383991820901410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171917 (3 * n + 1)

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (SequenceMachineLib.nth (fun j => f1 j < (f2 j : ℤ)) n)

end

end A317442.P3410383991820901410

/-! ## A317442.P17476355172266075969

`∑[A010060(A089854(A189525(n+1)))]`
-/

namespace A317442.P17476355172266075969
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010060 (A089854 (A189525 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317442.P17476355172266075969

/-!
# A317443: a(n) = number of k with 1 <= k <= n-1 such that a(k) + a(n-k) is not squarefree.

The programs for A317443, there is no canonical definition to state claims against.
-/

/-! ## A317443.P12592056696479669968

`A303401(Δ[C(floor(n/2)+2, 2)]!)`
-/

namespace A317443.P12592056696479669968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (⌊(n : ℚ) / 2⌋ + 2).toNat 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303401 (Nat.factorial ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat)

end

end A317443.P12592056696479669968

/-! ## A317443.P2237582336698999950

`∑{d}[Δ[A336102(n)], A337565(#)]`
-/

namespace A317443.P2237582336698999950
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A336102 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A337565 d

end

end A317443.P2237582336698999950

/-! ## A317443.P7977145623151000656

`A265705(Δ[A184411(2^floor(n/2))])`
-/

namespace A317443.P7977145623151000656
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184411 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ))).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A265705 (f1 (n + 1) - f1 n).toNat

end

end A317443.P7977145623151000656

/-! ## A317443.P12476852603444309764

`A000120(lcm(A379152(n), (2*n)²%8))`
-/

namespace A317443.P12476852603444309764
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (Int.lcm (A379152 n) (((2 * n) ^ 2 % 8 : ℕ) : ℤ))

end

end A317443.P12476852603444309764

/-! ## A317443.P14100252807305386188

`A053735(val(n+1, 2)*A252745(n+2))`
-/

namespace A317443.P14100252807305386188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053735 ((SequenceMachineLib.valuation (n + 1) 2 : ℤ) * A252745 (n + 2)).toNat

end

end A317443.P14100252807305386188

/-!
# A317444: Number of permutations of [n] whose lengths of increasing runs are distinct Fibonacci numbers.

The programs for A317444, there is no canonical definition to state claims against.
-/

/-! ## A317444.P17798891805203335535

`A241183(A035105(n+1)+4)`
-/

namespace A317444.P17798891805203335535
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A241183 (A035105 (n + 1) + 4).toNat

end

end A317444.P17798891805203335535

/-! ## A317444.P14037949994831452188

`A290988(A303871(n)*A320832(n+1)+1)`
-/

namespace A317444.P14037949994831452188
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A290988 (A303871 n * A320832 (n + 1) + 1).toNat

end

end A317444.P14037949994831452188

/-! ## A317444.P8681731468895313793

`A185421(A005450(n+1))%A154634(n+1)`
-/

namespace A317444.P8681731468895313793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185421 (A005450 (n + 1)).toNat) (A154634 (n + 1))

end

end A317444.P8681731468895313793

/-!
# A317448: Number of permutations of [n] whose lengths of increasing runs are distinct factorial numbers.

The programs for A317448, there is no canonical definition to state claims against.
-/

/-! ## A317448.P5983647096057265009

`A326728(A326682(4*n+7))+A326690(n+1)`
-/

namespace A317448.P5983647096057265009
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A326728 (A326682 (4 * n + 7)).toNat + A326690 (n + 1)

end

end A317448.P5983647096057265009

/-!
# A317450: a(n)=(-1)^((n-2)*(n-1)/2)*2^((n-1)^2)*n^(n-3).

The programs for A317450, the canonical program `A317450.P1468489204291741729` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317450 has offset 1).

The definition of A317450 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A317450.P1468489204291741729

`(-1)^((n-1)*n/2)*2^n²*(n+1)^(n-2)`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317450

/-- `(-1)^((n-1)*n/2)*2^n²*(n+1)^(n-2)` -/
def P1468489204291741729.Spec : Prop :=
  ∀ n, P1468489204291741729.a n = (A317450 (n + 1) : ℝ)

end A317450

/-!
# A317451: a(n) = (n*A003500(n) - A231896(n))/2.

The programs for A317451, the canonical program `A317451.P2996331735550068026` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317451 has offset 0).

The definition of A317451 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A317451.P3942024803238760314

`ogf(2x/(1-8x+18x^2-8x^3+x^4))`
-/

namespace A317451.P3942024803238760314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 2] [1, -8, 18, -8, 1] n

end

end A317451.P3942024803238760314

namespace A317451

/-- `ogf(2x/(1-8x+18x^2-8x^3+x^4))` -/
def P3942024803238760314.Spec : Prop :=
  ∀ n, P3942024803238760314.a n = A317451 n

/-- Found by the tactic `generating_function`. -/
theorem P3942024803238760314.correct : P3942024803238760314.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A317451, Nat.add_sub_cancel, A317451.P3942024803238760314.a, A317451.P2996331735550068026.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A317451

/-! ## A317451.P2996331735550068026

`8*a(n-1)-18*a(n-2)+8*a(n-3)-a(n-4)` with `a(0)=0, a(1)=2, a(2)=16, a(3)=92`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317451

/-- `8*a(n-1)-18*a(n-2)+8*a(n-3)-a(n-4)` -/
def P2996331735550068026.Spec : Prop :=
  ∀ n, P2996331735550068026.a n = A317451 n

theorem P2996331735550068026.correct : P2996331735550068026.Spec := by
  intro n
  simp only [A317451]

end A317451

/-! ## A317451.P4683519824376182577

`∑[n*A052530(n)-a(n-1)]` with `a(0)=0`
-/

namespace A317451.P4683519824376182577
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  (n : ℤ) * A052530 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317451.P4683519824376182577

namespace A317451

/-- `∑[n*A052530(n)-a(n-1)]` -/
def P4683519824376182577.Spec : Prop :=
  ∀ n, P4683519824376182577.a n = A317451 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P4683519824376182577.correct : P4683519824376182577.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317451] [A317451.P4683519824376182577.f1, A317451.P4683519824376182577.a, A317451.P2996331735550068026.a] [A052530, A052530.P4486985900610601816.a]

end A317451

/-! ## A317451.P15356353752241633900

`a(n-2)+2*n*A001353(n)` with `a(0)=0, a(1)=2`
-/

namespace A317451.P15356353752241633900
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + 2 * ((n : ℤ) * A001353 n)

end

end A317451.P15356353752241633900

namespace A317451

/-- `a(n-2)+2*n*A001353(n)` -/
def P15356353752241633900.Spec : Prop :=
  ∀ n, P15356353752241633900.a n = A317451 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15356353752241633900.correct : P15356353752241633900.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317451] [A317451.P15356353752241633900.a, A317451.P2996331735550068026.a] [A001353, A001353.P13512861713370832559.a]

end A317451

/-! ## A317451.P12718863494846899843

`a(n-2)-2*n*A106707(n)` with `a(0)=0, a(1)=2`
-/

namespace A317451.P12718863494846899843
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) - 2 * ((n : ℤ) * A106707 n)

end

end A317451.P12718863494846899843

namespace A317451

/-- `a(n-2)-2*n*A106707(n)` -/
def P12718863494846899843.Spec : Prop :=
  ∀ n, P12718863494846899843.a n = A317451 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12718863494846899843.correct : P12718863494846899843.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317451] [A317451.P12718863494846899843.a, A317451.P2996331735550068026.a] [A106707, A106707.P467990136795639028.a, A001353, A001353.P13512861713370832559.a]

end A317451

/-! ## A317451.P17946180124455129121

`a(n-2)+2*n*A249578(A008585(n))` with `a(0)=0, a(1)=2`
-/

namespace A317451.P17946180124455129121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [0, 2] fun n a =>
  a (n - 2) + (2 * n : ℤ) * A249578 (A008585 n).toNat

end

end A317451.P17946180124455129121

namespace A317451

/-- `a(n-2)+2*n*A249578(A008585(n))` -/
def P17946180124455129121.Spec : Prop :=
  ∀ n, P17946180124455129121.a n = A317451 n

end A317451

/-!
# A317452: Number of n X n 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317452, there is no canonical definition to state claims against.
-/

/-! ## A317452.P4655595559688427072

`A317458(∑[4*n]+1)`
-/

namespace A317452.P4655595559688427072
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A317452.P4655595559688427072

/-! ## A317452.P6949593855836395713

`record[A317458(Δ[A235355(n)])]`
-/

namespace A317452.P6949593855836395713
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235355 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (f2 (n + 1) - f2 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317452.P6949593855836395713

/-! ## A317452.P17387818214988337519

`record[A317458(A272267(n+1))]`
-/

namespace A317452.P17387818214988337519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (A272267 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317452.P17387818214988337519

/-! ## A317452.P14893331200332377036

`record[A317458(A330613(n+1))]`
-/

namespace A317452.P14893331200332377036
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (A330613 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317452.P14893331200332377036

/-!
# A317453: Number of nX3 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317453, there is no canonical definition to state claims against.
-/

/-! ## A317453.P6678697785132585846

`A317458(∑[n+2]+4)`
-/

namespace A317453.P6678697785132585846
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A317453.P6678697785132585846

/-! ## A317453.P18319911648104204951

`record[gcd(A303913(n), A317458(n+1))]`
-/

namespace A317453.P18319911648104204951
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A303913 n) (A317458 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317453.P18319911648104204951

/-!
# A317454: Number of nX4 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317454, there is no canonical definition to state claims against.
-/

/-! ## A317454.P6744533983474178021

`A317458(∑[n+3]+7)`
-/

namespace A317454.P6744533983474178021
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (∑ j ∈ Finset.range (n + 1), f1 j + 7)

end

end A317454.P6744533983474178021

/-!
# A317455: Number of nX5 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317455, there is no canonical definition to state claims against.
-/

/-! ## A317455.P10038714057267923538

`A317458(A374005(n+1))`
-/

namespace A317455.P10038714057267923538
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (A374005 (n + 1)).toNat

end

end A317455.P10038714057267923538

/-!
# A317456: Number of nX6 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317456, there is no canonical definition to state claims against.
-/

/-! ## A317456.P4986966443685946769

`A317458(A374007(n+1))`
-/

namespace A317456.P4986966443685946769
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (A374007 (n + 1)).toNat

end

end A317456.P4986966443685946769

/-!
# A317457: Number of nX7 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317457, there is no canonical definition to state claims against.
-/

/-! ## A317457.P17223115296810191965

`A317458(A374008(n+1))`
-/

namespace A317457.P17223115296810191965
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317458 (A374008 (n + 1)).toNat

end

end A317457.P17223115296810191965

/-!
# A317458: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 1, 2, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317458, there is no canonical definition to state claims against.
-/

/-! ## A317458.P8302168458373717336

`A316176(n+1)+A186034(A022167(n))`
-/

namespace A317458.P8302168458373717336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (n + 1) + A186034 (A022167 n).toNat

end

end A317458.P8302168458373717336

/-! ## A317458.P11147298995418518458

`A316176(n+1)+A184159(A099594(n))`
-/

namespace A317458.P11147298995418518458
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (n + 1) + A184159 (A099594 n).toNat

end

end A317458.P11147298995418518458

/-! ## A317458.P4844433143559614503

`A316176(n+1)+A173920(A173917(n))`
-/

namespace A317458.P4844433143559614503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (n + 1) + A173920 (A173917 n).toNat

end

end A317458.P4844433143559614503

/-! ## A317458.P9111976083419823762

`A316176(n+1)+A237048(A016958(n))`
-/

namespace A317458.P9111976083419823762
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316176 (n + 1) + A237048 (A016958 n).toNat

end

end A317458.P9111976083419823762

/-! ## A317458.P8395661061017333327

`A316648(n+1)+A174875(A157177(n))`
-/

namespace A317458.P8395661061017333327
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316648 (n + 1) + A174875 (A157177 n).toNat

end

end A317458.P8395661061017333327

/-!
# A317459: Number of nXn 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317459, there is no canonical definition to state claims against.
-/

/-! ## A317459.P7683446971860862394

`A317465(∑[4*n]+1)`
-/

namespace A317459.P7683446971860862394
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4 * n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A317459.P7683446971860862394

/-! ## A317459.P4088138214036539129

`record[A003982(n)*A317465(n+1)]`
-/

namespace A317459.P4088138214036539129
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003982 n * A317465 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317459.P4088138214036539129

/-!
# A317460: Number of nX3 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317460, there is no canonical definition to state claims against.
-/

/-! ## A317460.P11791206530273765850

`A317465(∑[n+2]+4)`
-/

namespace A317460.P11791206530273765850
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A317460.P11791206530273765850

/-!
# A317461: Number of nX4 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317461, there is no canonical definition to state claims against.
-/

/-! ## A317461.P2496101054342982461

`A317465(A374004(n+1))`
-/

namespace A317461.P2496101054342982461
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (A374004 (n + 1)).toNat

end

end A317461.P2496101054342982461

/-! ## A317461.P18002048646194331372

`A317465(A141214(n+1))`
-/

namespace A317461.P18002048646194331372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (A141214 (n + 1)).toNat

end

end A317461.P18002048646194331372

/-!
# A317462: Number of nX5 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317462, there is no canonical definition to state claims against.
-/

/-! ## A317462.P13779846608673530221

`A317465(A374005(n+1))`
-/

namespace A317462.P13779846608673530221
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (A374005 (n + 1)).toNat

end

end A317462.P13779846608673530221

/-!
# A317463: Number of nX6 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317463, there is no canonical definition to state claims against.
-/

/-! ## A317463.P12079344010980983999

`A317465(A374007(n+1))`
-/

namespace A317463.P12079344010980983999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (A374007 (n + 1)).toNat

end

end A317463.P12079344010980983999

/-!
# A317464: Number of n X 7 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317464, there is no canonical definition to state claims against.
-/

/-! ## A317464.P3561699175821396803

`A317465(A374008(n+1))`
-/

namespace A317464.P3561699175821396803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317465 (A374008 (n + 1)).toNat

end

end A317464.P3561699175821396803

/-!
# A317465: T(n,k)=Number of nXk 0..1 arrays with every element unequal to 2, 3, 4, 5, 6, 7 or 8 king-move adjacent elements, with upper left element zero.

The programs for A317465, there is no canonical definition to state claims against.
-/

/-! ## A317465.P289919135162199189

`A321537(A091441(n+1))+A304767(n+1)`
-/

namespace A317465.P289919135162199189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321537 (A091441 (n + 1)).toNat + A304767 (n + 1)

end

end A317465.P289919135162199189

/-! ## A317465.P16518764967708086125

`A321537(A091441(n+1))+A316511(n+1)`
-/

namespace A317465.P16518764967708086125
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A321537 (A091441 (n + 1)).toNat + A316511 (n + 1)

end

end A317465.P16518764967708086125

/-!
# A317466: Squares visited by a (2,2)-leaper on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=0.

The programs for A317466, there is no canonical definition to state claims against.
-/

/-! ## A317466.P9562376739186004904

`A317467(n+1)-1`
-/

namespace A317466.P9562376739186004904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (n + 1) - 1

end

end A317466.P9562376739186004904

/-! ## A317466.P10073141747431760121

`A399158(A316884(1+n))-1`
-/

namespace A317466.P10073141747431760121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399158 (A316884 (1 + n)).toNat - 1

end

end A317466.P10073141747431760121

/-! ## A317466.P10265720037963543214

`A316967(A399158(n+1)-1)`
-/

namespace A317466.P10265720037963543214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (A399158 (n + 1) - 1).toNat

end

end A317466.P10265720037963543214

/-! ## A317466.P7520459983426957959

`filter[A316967(2*n), A152822(#)]`
-/

namespace A317466.P7520459983426957959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A317466.P7520459983426957959

/-! ## A317466.P15764296414800933590

`filter[A316967(2*n), A353494(#)]`
-/

namespace A317466.P15764296414800933590
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353494 (f1 j).toNat = 1) n)

end

end A317466.P15764296414800933590

/-! ## A317466.P11475804486560213768

`filter[A316967(2*n), A358680(#)]`
-/

namespace A317466.P11475804486560213768
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A358680 (f1 j).toNat = 1) n)

end

end A317466.P11475804486560213768

/-! ## A317466.P14244128159567749400

`filter[A316967(2*n), A374036(#)]`
-/

namespace A317466.P14244128159567749400
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374036 (f1 j).toNat = 1) n)

end

end A317466.P14244128159567749400

/-! ## A317466.P15079286062541213150

`filter[A316967(2*n), A374045(#)]`
-/

namespace A317466.P15079286062541213150
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A374045 (f1 j).toNat = 1) n)

end

end A317466.P15079286062541213150

/-! ## A317466.P4174836797124827336

`A004442(A317467(n+1))`
-/

namespace A317466.P4174836797124827336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A317467 (n + 1)).toNat

end

end A317466.P4174836797124827336

/-! ## A317466.P7400686283085015528

`A023444(A317467(n+1)+1)`
-/

namespace A317466.P7400686283085015528
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 (A317467 (n + 1) + 1).toNat

end

end A317466.P7400686283085015528

/-! ## A317466.P12439539888224441290

`A129760(A317467(n+1)+1)`
-/

namespace A317466.P12439539888224441290
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A129760 (A317467 (n + 1) + 1).toNat

end

end A317466.P12439539888224441290

/-! ## A317466.P9575877536388294523

`and(A175067(A317467(n+1)+1), A317467(n+1))`
-/

namespace A317466.P9575877536388294523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A175067 (A317467 (n + 1) + 1).toNat) (A317467 (n + 1))

end

end A317466.P9575877536388294523

/-! ## A317466.P16300831130391908000

`filter[A316967(2*n), A014577(#)]`
-/

namespace A317466.P16300831130391908000
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A014577 (f1 j).toNat = 1) n)

end

end A317466.P16300831130391908000

/-! ## A317466.P13213801859770115320

`filter[A316967(2*n), A106665(#)]`
-/

namespace A317466.P13213801859770115320
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A106665 (f1 j).toNat = 1) n)

end

end A317466.P13213801859770115320

/-! ## A317466.P6229153784278238111

`filter[A316967(2*n), A121262(#)]`
-/

namespace A317466.P6229153784278238111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A121262 (f1 j).toNat = 1) n)

end

end A317466.P6229153784278238111

/-! ## A317466.P4639840070873603265

`filter[A316967(2*n), A133872(#)]`
-/

namespace A317466.P4639840070873603265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A133872 (f1 j).toNat = 1) n)

end

end A317466.P4639840070873603265

/-! ## A317466.P2987168449764582293

`filter[A316967(2*n), A262808(#)]`
-/

namespace A317466.P2987168449764582293
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A262808 (f1 j).toNat = 1) n)

end

end A317466.P2987168449764582293

/-! ## A317466.P5921585385757774957

`filter[A316967(2*n), A305994(#)]`
-/

namespace A317466.P5921585385757774957
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A305994 (f1 j).toNat = 1) n)

end

end A317466.P5921585385757774957

/-! ## A317466.P13980010681119294037

`filter[A316967(2*n), A359379(#)]`
-/

namespace A317466.P13980010681119294037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A359379 (f1 j).toNat = 1) n)

end

end A317466.P13980010681119294037

/-! ## A317466.P7378560997228111314

`and(A181358(n), A317467(n+1))`
-/

namespace A317466.P7378560997228111314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A181358 n) (A317467 (n + 1))

end

end A317466.P7378560997228111314

/-!
# A317467: Squares visited by a (2,2)-leaper on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=1.

The programs for A317467, there is no canonical definition to state claims against.
-/

/-! ## A317467.P11253252398608277169

`A317466(n)+1`
-/

namespace A317467.P11253252398608277169
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317466 n + 1

end

end A317467.P11253252398608277169

/-! ## A317467.P16503993923786095543

`xor(1, A317466(xor(1, xor(1, n))))`
-/

namespace A317467.P16503993923786095543
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 1 (A317466 (Nat.xor 1 (Nat.xor 1 n)))

end

end A317467.P16503993923786095543

/-! ## A317467.P14720573366946732331

`A399158(A316884(1+n))`
-/

namespace A317467.P14720573366946732331
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399158 (A316884 (1 + n)).toNat

end

end A317467.P14720573366946732331

/-! ## A317467.P9695192432642764846

`A316884(A316884(A316884(n+1)))`
-/

namespace A317467.P9695192432642764846
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316884 (A316884 (A316884 (n + 1)).toNat).toNat

end

end A317467.P9695192432642764846

/-! ## A317467.P17901871203794358931

`A004442(A317466(n))`
-/

namespace A317467.P17901871203794358931
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004442 (A317466 n).toNat

end

end A317467.P17901871203794358931

/-! ## A317467.P16268822146068880245

`filter[A316884(2*n+1), A133872(#)]`
-/

namespace A317467.P16268822146068880245
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316884 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A133872 (f1 j).toNat = 1) n)

end

end A317467.P16268822146068880245

/-! ## A317467.P4107313166180404111

`filter[A316884(2*n+1), A255817(#)]`
-/

namespace A317467.P4107313166180404111
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316884 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A255817 (f1 j).toNat = 1) n)

end

end A317467.P4107313166180404111

/-!
# A317468: Numbers missing from A317466.

The programs for A317468, there is no canonical definition to state claims against.
-/

/-! ## A317468.P10279464307393313847

`comp[A317466(n)]`
-/

namespace A317468.P10279464307393313847
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317466 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A317468.P10279464307393313847

/-! ## A317468.P17613340132697473434

`A317469(1+n)-1`
-/

namespace A317468.P17613340132697473434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317469 (1 + n) - 1

end

end A317468.P17613340132697473434

/-! ## A317468.P4212427940906772545

`comp[A317467(1+n)-1]`
-/

namespace A317468.P4212427940906772545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A317468.P4212427940906772545

/-! ## A317468.P7895400599581866919

`comp[A399158(2*(n+1))]+1`
-/

namespace A317468.P7895400599581866919
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399158 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317468.P7895400599581866919

/-! ## A317468.P13200753093233334247

`eq[char[A317467(n+1)-1], A000038(n)]`
-/

namespace A317468.P13200753093233334247
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (n + 1) - 1

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A317468.P13200753093233334247

/-! ## A317468.P10281217915445021700

`A023443(A317469(n+1))`
-/

namespace A317468.P10281217915445021700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A317469 (n + 1)).toNat

end

end A317468.P10281217915445021700

/-! ## A317468.P9988813817647211634

`eq[char[A317467(n+1)], A000007(n)]-1`
-/

namespace A317468.P9988813817647211634
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n : ℤ) - 1

end

end A317468.P9988813817647211634

/-! ## A317468.P13778581973591035990

`comp[A316967(A316967(2*n))]`
-/

namespace A317468.P13778581973591035990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A316967 (A316967 (2 * n)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A317468.P13778581973591035990

/-! ## A317468.P4991631943575372380

`comp[A399158(A316884(1+n))-1]`
-/

namespace A317468.P4991631943575372380
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399158 (A316884 (1 + n)).toNat - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A317468.P4991631943575372380

/-! ## A317468.P14724594742087694148

`comp[A317619(2*n)]`
-/

namespace A317468.P14724594742087694148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317619 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A317468.P14724594742087694148

/-! ## A317468.P3451255473100714114

`∪[A223133(n), A317621(n+1)]`
-/

namespace A317468.P3451255473100714114
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A223133 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317621 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317468.P3451255473100714114

/-!
# A317469: Numbers missing from A317467.

The programs for A317469, there is no canonical definition to state claims against.
-/

/-! ## A317469.P6458358845449572583

`comp[A317466(n)]+1`
-/

namespace A317469.P6458358845449572583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317466 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317469.P6458358845449572583

/-! ## A317469.P1974667310694503366

`A317468(1+n)+1`
-/

namespace A317469.P1974667310694503366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317468 (1 + n) + 1

end

end A317469.P1974667310694503366

/-! ## A317469.P7443822865406254828

`comp[A317467(1+n)-1]+1`
-/

namespace A317469.P7443822865406254828
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317469.P7443822865406254828

/-! ## A317469.P4673356998907418573

`comp[A399158(2*n+1)-1]+1`
-/

namespace A317469.P4673356998907418573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A399158 (2 * n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317469.P4673356998907418573

/-! ## A317469.P9556466301864224591

`A020725(comp[A317466(n)])`
-/

namespace A317469.P9556466301864224591
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317466 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n)

end

end A317469.P9556466301864224591

/-! ## A317469.P4865801850473026207

`eq[char[A317467(n+1)], A000007(n)]`
-/

namespace A317469.P4865801850473026207
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A317469.P4865801850473026207

/-! ## A317469.P15112464309774727251

`eq[char[A317467(n+1)], A000038(n)]`
-/

namespace A317469.P15112464309774727251
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317467 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000038 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f3 j) n

end

end A317469.P15112464309774727251

/-! ## A317469.P8109657880522562461

`comp[A317619(2*n)]+1`
-/

namespace A317469.P8109657880522562461
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317619 (2 * n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317469.P8109657880522562461

/-! ## A317469.P2213198201885647128

`∪[A103543(n+1), A317622(n+1)]`
-/

namespace A317469.P2213198201885647128
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103543 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317469.P2213198201885647128

/-! ## A317469.P14248856207256471637

`∪[A106753(n+1), A317622(n+1)]`
-/

namespace A317469.P14248856207256471637
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106753 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317622 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317469.P14248856207256471637

/-!
# A317470: Squares visited by a (2,3)-leaper (or zebra) on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=0.

The programs for A317470, there is no canonical definition to state claims against.
-/

/-! ## A317470.P8221954509069175943

`A317471(n+1)-1`
-/

namespace A317470.P8221954509069175943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317471 (n + 1) - 1

end

end A317470.P8221954509069175943

/-! ## A317470.P14500344995146030781

`A023443(A317471(1+n))`
-/

namespace A317470.P14500344995146030781
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023443 (A317471 (1 + n)).toNat

end

end A317470.P14500344995146030781

/-! ## A317470.P7013477097192127518

`A289207(A317471(n+1)+1)`
-/

namespace A317470.P7013477097192127518
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289207 (A317471 (n + 1) + 1).toNat

end

end A317470.P7013477097192127518

/-! ## A317470.P7167358221787787414

`A023445(A317471(n+1)+2)`
-/

namespace A317470.P7167358221787787414
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023445 (A317471 (n + 1) + 2).toNat

end

end A317470.P7167358221787787414

/-! ## A317470.P2875266415681526148

`A065423(2*A317471(n+1))`
-/

namespace A317470.P2875266415681526148
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065423 (2 * A317471 (n + 1)).toNat

end

end A317470.P2875266415681526148

/-!
# A317471: Squares visited by a (2,3)-leaper (or zebra) on a spirally numbered board and moving to the lowest available unvisited square at each step, squares labelled >=1.

The programs for A317471, there is no canonical definition to state claims against.
-/

/-! ## A317471.P975251831700746549

`A317470(n)+1`
-/

namespace A317471.P975251831700746549
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317470 n + 1

end

end A317471.P975251831700746549

/-! ## A317471.P14680957180937671866

`A008619(2*A317470(n))`
-/

namespace A317471.P14680957180937671866
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (2 * A317470 n).toNat

end

end A317471.P14680957180937671866

/-! ## A317471.P16357854095140958021

`A052938(2*A317470(n))`
-/

namespace A317471.P16357854095140958021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052938 (2 * A317470 n).toNat

end

end A317471.P16357854095140958021

/-! ## A317471.P9686319350893548630

`A008611(3*A317470(n))`
-/

namespace A317471.P9686319350893548630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008611 (3 * A317470 n).toNat

end

end A317471.P9686319350893548630

/-! ## A317471.P10362548377292158799

`A008620(3*A317470(n))`
-/

namespace A317471.P10362548377292158799
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008620 (3 * A317470 n).toNat

end

end A317471.P10362548377292158799

/-! ## A317471.P8246946914464095685

`A008621(4*A317470(n))`
-/

namespace A317471.P8246946914464095685
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (4 * A317470 n).toNat

end

end A317471.P8246946914464095685

/-! ## A317471.P8985536347358562712

`A103221(6*A317470(n))`
-/

namespace A317471.P8985536347358562712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103221 (6 * A317470 n).toNat

end

end A317471.P8985536347358562712

/-!
# A317472: Numbers missing from A317470.

The programs for A317472, there is no canonical definition to state claims against.
-/

/-! ## A317472.P10591925447800195160

`A317473(n+1)-1`
-/

namespace A317472.P10591925447800195160
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317473 (n + 1) - 1

end

end A317472.P10591925447800195160

/-!
# A317473: Numbers missing from A317471.

The programs for A317473, there is no canonical definition to state claims against.
-/

/-! ## A317473.P9533956318990754941

`A317472(1+n)+1`
-/

namespace A317473.P9533956318990754941
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317472 (1 + n) + 1

end

end A317473.P9533956318990754941

/-!
# A317474: The number of solutions to sigma(x) = sigma(x+1) below 10^n, where sigma(x) is the sum of divisors function (A000203).

The programs for A317474, there is no canonical definition to state claims against.
-/

/-! ## A317474.P17372516554247050211

`A003056(A098183(n)*A115795(n+1))`
-/

namespace A317474.P17372516554247050211
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003056 (A098183 n * A115795 (n + 1)).toNat

end

end A317474.P17372516554247050211

/-! ## A317474.P9835625160773765080

`∑[A110920(A110920(n+1)+A110880(n+1))]`
-/

namespace A317474.P9835625160773765080
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110920 (A110920 (n + 1) + A110880 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317474.P9835625160773765080

/-!
# A317475: Numbers k such that k^2 | A038199(k).

The programs for A317475, there is no canonical definition to state claims against.
-/

/-! ## A317475.P15619938588338007000

`eq[n, gcd(n, A001037(n))]`
-/

namespace A317475.P15619938588338007000
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (n : ℤ) (A001037 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A317475.P15619938588338007000

/-! ## A317475.P765795502438694811

`record[and(A000118(n), A249936(n))]`
-/

namespace A317475.P765795502438694811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000118 n) (A249936 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A317475.P765795502438694811

/-! ## A317475.P12251925228836875801

`∩[A166156(n+1), A314130(n)]`
-/

namespace A317475.P12251925228836875801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166156 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A314130 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317475.P12251925228836875801

/-!
# A317478: Triangular numbers whose sum of divisors is an oblong number.

The programs for A317478, there is no canonical definition to state claims against.
-/

/-! ## A317478.P2270385715385128386

`∩[A236387(n+1), A000217(n)]`
-/

namespace A317478.P2270385715385128386
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000217 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317478.P2270385715385128386

/-! ## A317478.P2235111576845599158

`∩[A236387(n+1), A253145(n)]`
-/

namespace A317478.P2235111576845599158
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236387 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A253145 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317478.P2235111576845599158

/-! ## A317478.P9114668489682436587

`∩[A005214(n+1), A236387(n+1)]`
-/

namespace A317478.P9114668489682436587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005214 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317478.P9114668489682436587

/-! ## A317478.P1812303337472799746

`∩[A024412(n+1), A236387(n+1)]`
-/

namespace A317478.P1812303337472799746
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A024412 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317478.P1812303337472799746

/-! ## A317478.P5268748591949482438

`∩[A082667(n+1), A236387(n+1)]`
-/

namespace A317478.P5268748591949482438
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082667 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236387 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317478.P5268748591949482438

/-!
# A317479: Primes with record values of corresponding Fortunate numbers (A005235).

The programs for A317479, there is no canonical definition to state claims against.
-/

/-! ## A317479.P2206800866210893493

`eq[A132747(A213622(n+2)), A383095(n)]`
-/

namespace A317479.P2206800866210893493
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A132747 (A213622 (n + 2)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A383095 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A317479.P2206800866210893493

/-! ## A317479.P13822063759660558573

`A002267(∑[A093466(n)²])`
-/

namespace A317479.P13822063759660558573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093466 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002267 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A317479.P13822063759660558573

/-! ## A317479.P12998616725338092692

`∩[A028781(n+1), A057751(n)]`
-/

namespace A317479.P12998616725338092692
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028781 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057751 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317479.P12998616725338092692

/-! ## A317479.P10953013307416709435

`∩[A057751(n), A235986(n+1)]`
-/

namespace A317479.P10953013307416709435
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057751 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235986 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317479.P10953013307416709435

/-! ## A317479.P14139851240916459562

`∩[A028764(n+1), A176162(n+1)]`
-/

namespace A317479.P14139851240916459562
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028764 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176162 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A317479.P14139851240916459562

/-!
# A317483: Circuit rank of the n-Bruhat graph.

The programs for A317483, the canonical program `A317483.P7175087705036209346` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317483 has offset 1).

The definition of A317483 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A317483.P6435096203121240477

`(n-2)*(n+1)!/2+1`
-/

namespace A317483.P6435096203121240477
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((n : ℤ) - 2) * (Nat.factorial (n + 1) : ℤ) : ℚ) / 2 + 1

end

end A317483.P6435096203121240477

namespace A317483

/-- `(n-2)*(n+1)!/2+1` -/
def P6435096203121240477.Spec : Prop :=
  ∀ n, P6435096203121240477.a n = (A317483 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P6435096203121240477.correct : P6435096203121240477.Spec := by
  intro n
  simp only [A317483, Nat.add_sub_cancel, A317483.P6435096203121240477.a, A317483.P7175087705036209346.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A317483

/-! ## A317483.P4848453993022016387

`1+∑[n-1]*n!`
-/

namespace A317483.P4848453993022016387
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + (∑ j ∈ Finset.range (n + 1), f1 j) * (Nat.factorial n : ℤ)

end

end A317483.P4848453993022016387

namespace A317483

/-- `1+∑[n-1]*n!` -/
def P4848453993022016387.Spec : Prop :=
  ∀ n, P4848453993022016387.a n = A317483 (n + 1)

end A317483

/-! ## A317483.P10621623915273414573

`1-n!*∑[1-n]`
-/

namespace A317483.P10621623915273414573
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (Nat.factorial n : ℤ) * (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A317483.P10621623915273414573

namespace A317483

/-- `1-n!*∑[1-n]` -/
def P10621623915273414573.Spec : Prop :=
  ∀ n, P10621623915273414573.a n = A317483 (n + 1)

end A317483

/-! ## A317483.P15334818673078545782

`∑{#}[n, #*(n!-#!)]`
-/

namespace A317483.P15334818673078545782
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (k : ℤ) * ((Nat.factorial n : ℤ) - (Nat.factorial k : ℤ))

end

end A317483.P15334818673078545782

namespace A317483

/-- `∑{#}[n, #*(n!-#!)]` -/
def P15334818673078545782.Spec : Prop :=
  ∀ n, P15334818673078545782.a n = A317483 (n + 1)

end A317483

/-! ## A317483.P7175087705036209346

`(C(n, 2)-1)*n!+1`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317483

/-- `(C(n, 2)-1)*n!+1` -/
def P7175087705036209346.Spec : Prop :=
  ∀ n, P7175087705036209346.a n = A317483 (n + 1)

theorem P7175087705036209346.correct : P7175087705036209346.Spec := by
  intro n
  simp only [A317483, Nat.add_sub_cancel]

end A317483

/-! ## A317483.P12791160391804631261

`(n+1)!*(n/2-1)+1`
-/

namespace A317483.P12791160391804631261
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Nat.factorial (n + 1) : ℚ) * ((n : ℚ) / 2 - 1) + 1

end

end A317483.P12791160391804631261

namespace A317483

/-- `(n+1)!*(n/2-1)+1` -/
def P12791160391804631261.Spec : Prop :=
  ∀ n, P12791160391804631261.a n = (A317483 (n + 1) : ℚ)

/-- Found by the tactic `unfold_references`. -/
theorem P12791160391804631261.correct : P12791160391804631261.Spec := by
  intro n
  simp only [A317483, Nat.add_sub_cancel, A317483.P12791160391804631261.a, A317483.P7175087705036209346.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A317483

/-! ## A317483.P15576237440358107360

`∑[(n-1)*A018931(n+3)/2]`
-/

namespace A317483.P15576237440358107360
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1 : ℚ) * ((A018931 (n + 3) : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317483.P15576237440358107360

namespace A317483

/-- `∑[(n-1)*A018931(n+3)/2]` -/
def P15576237440358107360.Spec : Prop :=
  ∀ n, P15576237440358107360.a n = (A317483 (n + 1) : ℚ)

end A317483

/-! ## A317483.P14259846176223542258

`∑[Δ[A104150(n)]*A161680(n)]`
-/

namespace A317483.P14259846176223542258
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104150 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A161680 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317483.P14259846176223542258

namespace A317483

/-- `∑[Δ[A104150(n)]*A161680(n)]` -/
def P14259846176223542258.Spec : Prop :=
  ∀ n, P14259846176223542258.a n = A317483 (n + 1)

end A317483

/-! ## A317483.P12621040120635515973

`A139149(n+2)-(A000142(n+1)+A000142(n+1))`
-/

namespace A317483.P12621040120635515973
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139149 (n + 2) - (A000142 (n + 1) + A000142 (n + 1))

end

end A317483.P12621040120635515973

namespace A317483

/-- `A139149(n+2)-(A000142(n+1)+A000142(n+1))` -/
def P12621040120635515973.Spec : Prop :=
  ∀ n, P12621040120635515973.a n = A317483 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P12621040120635515973.correct : P12621040120635515973.Spec := by
  intro n
  simp only [A317483, Nat.add_sub_cancel, A317483.P12621040120635515973.a, A317483.P7175087705036209346.a, A000142, A000142.P3272619076580183195.a, A139149, A139149.P1109396425806441069.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | ((try field_simp); ring_nf)

end A317483

/-!
# A317486: Number of 6-cycles in the n-Bruhat graph.

The programs for A317486, there is no canonical definition to state claims against.
-/

/-! ## A317486.P464523860384804321

`A174025(Δ[∏[A000105(n)]])`
-/

namespace A317486.P464523860384804321
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000105 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174025 (f1 (n + 1) - f1 n).toNat

end

end A317486.P464523860384804321

/-! ## A317486.P7967784468408739418

`A004396(A001499(n)*A004396(n))`
-/

namespace A317486.P7967784468408739418
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004396 (A001499 n * A004396 n).toNat

end

end A317486.P7967784468408739418

/-!
# A317487: Number of 4-cycles in the n-Bruhat graph.

The programs for A317487, there is no canonical definition to state claims against.
-/

/-! ## A317487.P15495208260949216499

`3*abs(1-n)!*C(n+1, 4)`
-/

namespace A317487.P15495208260949216499
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (Nat.factorial |1 - (n : ℤ)|.toNat * Nat.choose (n + 1) 4)

end

end A317487.P15495208260949216499

/-! ## A317487.P5603244645641344180

`∑[a(n-3)+3]*∏[n+1]/4` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1, a(4)=2`
-/

namespace A317487.P5603244645641344180
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [0, 0, 0, 1, 2] fun n f1 =>
  f1 (n - 3) + 3

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (((∑ j ∈ Finset.range (n + 1), f1 j) * (∏ j ∈ Finset.range (n + 1), f2 j) : ℕ) : ℚ) / 4

end

end A317487.P5603244645641344180

/-! ## A317487.P3528538060441699231

`3*A216119(1+n)`
-/

namespace A317487.P3528538060441699231
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A216119 (1 + n)

end

end A317487.P3528538060441699231

/-! ## A317487.P8626177118323838990

`abs(1-n)!*A050534(n)`
-/

namespace A317487.P8626177118323838990
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (Nat.factorial |1 - (n : ℤ)|.toNat : ℤ) * A050534 n

end

end A317487.P8626177118323838990

/-! ## A317487.P11005864075270466059

`A050534(n)*A104150(n)`
-/

namespace A317487.P11005864075270466059
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050534 n * A104150 n

end

end A317487.P11005864075270466059

/-! ## A317487.P3992675755191283478

`A161680(C(n, 2))*A000142(abs(1-n))`
-/

namespace A317487.P3992675755191283478
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161680 (Nat.choose n 2) * A000142 |1 - (n : ℤ)|.toNat

end

end A317487.P3992675755191283478

/-! ## A317487.P17578673606126043372

`A050534(n)*A098361(A000124(n))`
-/

namespace A317487.P17578673606126043372
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050534 n * A098361 (A000124 n).toNat

end

end A317487.P17578673606126043372

/-! ## A317487.P6168518951835722029

`A047920(A161680(n))*A050534(n)`
-/

namespace A317487.P6168518951835722029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (A161680 n).toNat * A050534 n

end

end A317487.P6168518951835722029

/-! ## A317487.P6177633407777648203

`A104150(n)*A161680(A161680(n))`
-/

namespace A317487.P6177633407777648203
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104150 n * A161680 (A161680 n).toNat

end

end A317487.P6177633407777648203

/-!
# A317489: Irregular triangle read by rows. For n >= 3 and 1 <= k <= floor(n/3), T(n,k) is the number of palindromic compositions of n into k parts of size at least 3.

The programs for A317489, there is no canonical definition to state claims against.
-/

/-! ## A317489.P18149936666528966611

`2*A228570(n)-A102547(n)`
-/

namespace A317489.P18149936666528966611
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A228570 n - A102547 n

end

end A317489.P18149936666528966611

/-! ## A317489.P17392012925939050999

`A004277(A228570(n))-A102547(n)`
-/

namespace A317489.P17392012925939050999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 (A228570 n).toNat - A102547 n

end

end A317489.P17392012925939050999

/-! ## A317489.P10383370436313611908

`and(A092422(A255935(2*n)), A102547(n))`
-/

namespace A317489.P10383370436313611908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A092422 (A255935 (2 * n)).toNat) (A102547 n)

end

end A317489.P10383370436313611908

/-! ## A317489.P15305842690712195521

`A102547(n)%A102640(A315972(n))`
-/

namespace A317489.P15305842690712195521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A102547 n) (A102640 (A315972 n).toNat)

end

end A317489.P15305842690712195521

/-!
# A317490: a(n) = min {i - j} where i*j is a factorization of the n-th partial product of the semiprimes (A112141).

The programs for A317490, there is no canonical definition to state claims against.
-/

/-! ## A317490.P9688062210688159668

`A214950(A214954(n))-A023531(n)`
-/

namespace A317490.P9688062210688159668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214950 (A214954 n).toNat - A023531 n

end

end A317490.P9688062210688159668

/-! ## A317490.P7501273741828774733

`A214950(A214954(n))-A337165(n)`
-/

namespace A317490.P7501273741828774733
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214950 (A214954 n).toNat - A337165 n

end

end A317490.P7501273741828774733

/-! ## A317490.P6090931494757709969

`A001221(A352646(n))*A288872(n)`
-/

namespace A317490.P6090931494757709969
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001221 (A352646 n).toNat * A288872 n

end

end A317490.P6090931494757709969

/-!
# A317491: Number of fully normal integer partitions of n.

The programs for A317491, there is no canonical definition to state claims against.
-/

/-! ## A317491.P14312476770444427483

`A332272(n)-A070824(A233583(n+1))`
-/

namespace A317491.P14312476770444427483
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332272 n - A070824 (A233583 (n + 1)).toNat

end

end A317491.P14312476770444427483

/-! ## A317491.P9333739043757659851

`A065475(A332272(n))-A032741(n)`
-/

namespace A317491.P9333739043757659851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065475 (A332272 n).toNat - A032741 n

end

end A317491.P9333739043757659851

/-! ## A317491.P16397539563141867366

`A325937(A008574(n))+A065475(A332272(n))`
-/

namespace A317491.P16397539563141867366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325937 (A008574 n).toNat + A065475 (A332272 n).toNat

end

end A317491.P16397539563141867366

/-! ## A317491.P5679145926355442433

`A332295(n)-A083896(A000079(n))`
-/

namespace A317491.P5679145926355442433
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332295 n - A083896 (A000079 n).toNat

end

end A317491.P5679145926355442433

/-! ## A317491.P15041796452767285359

`A332295(n)-A100910(A003945(n))`
-/

namespace A317491.P15041796452767285359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A332295 n - A100910 (A003945 n).toNat

end

end A317491.P15041796452767285359

/-!
# A317492: Heinz numbers of fully normal integer partitions.

The programs for A317492, there is no canonical definition to state claims against.
-/

/-! ## A317492.P7145649173959989968

`∪[2^n, A317090(n+1)]`
-/

namespace A317492.P7145649173959989968
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317090 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = x) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P7145649173959989968

/-! ## A317492.P6019000271882499937

`comp[A317493(n+1)-1]+1`
-/

namespace A317492.P6019000271882499937
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317493 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317492.P6019000271882499937

/-! ## A317492.P6022378185973228298

`∪[A179983(n+1), A000079(n)]`
-/

namespace A317492.P6022378185973228298
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P6022378185973228298

/-! ## A317492.P18307185082270175037

`∪[A179983(1+n), A008859(n)]`
-/

namespace A317492.P18307185082270175037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008859 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P18307185082270175037

/-! ## A317492.P11913111737489781185

`∪[A179983(n+1), A008860(n)]`
-/

namespace A317492.P11913111737489781185
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008860 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P11913111737489781185

/-! ## A317492.P5083935899924136607

`∪[A179983(n+1), A008861(n)]`
-/

namespace A317492.P5083935899924136607
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008861 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P5083935899924136607

/-! ## A317492.P15226370524870859120

`∪[A179983(n+1), A008862(n)]`
-/

namespace A317492.P15226370524870859120
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008862 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P15226370524870859120

/-! ## A317492.P2525495701632378391

`∪[A179983(n+1), A008863(n)]`
-/

namespace A317492.P2525495701632378391
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008863 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P2525495701632378391

/-! ## A317492.P10193639158452016266

`∪[A179983(n+1), A020707(n)]`
-/

namespace A317492.P10193639158452016266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020707 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P10193639158452016266

/-! ## A317492.P11058020994386644942

`∪[A179983(n+1), A035001(n)]`
-/

namespace A317492.P11058020994386644942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179983 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035001 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317492.P11058020994386644942

/-!
# A317493: Heinz numbers of integer partitions that are not fully normal.

The programs for A317493, there is no canonical definition to state claims against.
-/

/-! ## A317493.P6124127717883807981

`∪[A362148(n+1), A377702(n+1)]`
-/

namespace A317493.P6124127717883807981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A362148 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317493.P6124127717883807981

/-! ## A317493.P12346211388682412035

`∪[A377702(1+n), A378767(n+1)]`
-/

namespace A317493.P12346211388682412035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A378767 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317493.P12346211388682412035

/-! ## A317493.P16726986729486469790

`∪[A377702(n+1), A391415(n+1)]`
-/

namespace A317493.P16726986729486469790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A377702 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391415 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A317493.P16726986729486469790

/-! ## A317493.P1541417493662959272

`comp[A317492(n+1)-1]+1`
-/

namespace A317493.P1541417493662959272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317492 (n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A317493.P1541417493662959272

/-!
# A317494: Triangle read by rows: T(0,0) = 1; T(n,k) = T(n-1,k) + 2 * T(n-3,k-1) for k = 0..floor(n/3); T(n,k)=0 for n or k < 0.

The programs for A317494, there is no canonical definition to state claims against.
-/

/-! ## A317494.P1315301017122915880

`abs(A317505(n))`
-/

namespace A317494.P1315301017122915880
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A317505 n|

end

end A317494.P1315301017122915880

/-! ## A317494.P18273340904318890477

`lcm((-1)^n, A317505(round(sqrt(n²+1))))`
-/

namespace A317494.P18273340904318890477
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((-1) ^ n) (A317505 (SequenceMachineLib.roundAway (Real.sqrt (n ^ 2 + 1 : ℝ))).toNat)

end

end A317494.P18273340904318890477

/-! ## A317494.P8847284043102764077

`gcd(A000038(n), A317505(n))`
-/

namespace A317494.P8847284043102764077
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A317505 n)

end

end A317494.P8847284043102764077

/-! ## A317494.P16568150730894979529

`∑{d}[A317505(n), A000010(#)]`
-/

namespace A317494.P16568150730894979529
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A317494.P16568150730894979529

/-! ## A317494.P1714075274941115813

`∏{d}[A317505(n), A014963(#)]`
-/

namespace A317494.P1714075274941115813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317505 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ d ∈ Nat.divisors (f1 n).natAbs, A014963 d

end

end A317494.P1714075274941115813

/-! ## A317494.P16051304862951096784

`gcd(A010815(n), A317505(A010815(n)+n))`
-/

namespace A317494.P16051304862951096784
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A010815 n) (A317505 (A010815 n + (n : ℤ)).toNat)

end

end A317494.P16051304862951096784

/-! ## A317494.P6027966354322109623

`lcm(A020985(n)*A317505(n), A020985(n))`
-/

namespace A317494.P6027966354322109623
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n * A317505 n) (A020985 n)

end

end A317494.P6027966354322109623

/-!
# A317495: Triangle read by rows: T(0,0) = 1; T(n,k) =2 * T(n-1,k) + T(n-3,k-1) for k = 0..floor(n/3); T(n,k)=0 for n or k < 0.

The programs for A317495, there is no canonical definition to state claims against.
-/

/-! ## A317495.P911047759492052186

`abs(A317504(n))`
-/

namespace A317495.P911047759492052186
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |A317504 n|

end

end A317495.P911047759492052186

/-! ## A317495.P11495162992297852007

`gcd(A000038(n), A317504(n))`
-/

namespace A317495.P11495162992297852007
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000038 n) (A317504 n)

end

end A317495.P11495162992297852007

/-! ## A317495.P5731232170629356479

`lcm(A020985(n), A317504(n))`
-/

namespace A317495.P5731232170629356479
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A020985 n) (A317504 n)

end

end A317495.P5731232170629356479

/-! ## A317495.P13086182916167124052

`lcm(-A317504(n), A062379(n+1))`
-/

namespace A317495.P13086182916167124052
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (-A317504 n) (A062379 (n + 1))

end

end A317495.P13086182916167124052

/-! ## A317495.P219747511360067369

`∑{d}[A317504(n), A000010(#)]`
-/

namespace A317495.P219747511360067369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A317504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, A000010 d

end

end A317495.P219747511360067369

/-!
# A317496: Triangle T(n,k) = T(n-1,k) + 3*T(n-3,k-1) for k = 0..floor(n/3) with T(0,0) = 1, T(n,k) = 0 for n or k < 0, read by rows.

The programs for A317496, there is no canonical definition to state claims against.
-/

/-! ## A317496.P4498951320126929363

`A000244(A073189(n))*A102547(n)`
-/

namespace A317496.P4498951320126929363
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000244 (A073189 n).toNat * A102547 n

end

end A317496.P4498951320126929363

/-! ## A317496.P292203264699735793

`(2*A228570(n)-A317489(n+3))*A000244(A073189(n))`
-/

namespace A317496.P292203264699735793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * A228570 n - A317489 (n + 3)) * A000244 (A073189 n).toNat

end

end A317496.P292203264699735793

/-! ## A317496.P7166071618950930265

`∏{e}[A351641(3*n+1)^3, #]`
-/

namespace A317496.P7166071618950930265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A351641 (3 * n + 1) ^ 3

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f1 n).natAbs, Nat.factorization (f1 n).natAbs p

end

end A317496.P7166071618950930265

/-! ## A317496.P520026460838007153

`gcd(A000203(A157268(3*n)), A004092(3*(n+1)))`
-/

namespace A317496.P520026460838007153
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A000203 (A157268 (3 * n)).toNat) (A004092 (3 * (n + 1)))

end

end A317496.P520026460838007153

/-! ## A317496.P10196223749411314352

`A318772(lt[A318771(3*(n+1)), A318776(3*n+1)])`
-/

namespace A317496.P10196223749411314352
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318771 (3 * (n + 1))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318776 (3 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A318772 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A317496.P10196223749411314352

/-!
# A317497: Triangle T(n,k) = 3*T(n-1,k) + T(n-3,k-1) for k = 0..floor(n/3) with T(0,0) = 1 and T(n,k) = 0 for n or k < 0, read by rows.

The programs for A317497, there is no canonical definition to state claims against.
-/

/-! ## A317497.P3087413748981041146

`A317502(n)/A122803(A073189(n))`
-/

namespace A317497.P3087413748981041146
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A317502 n : ℚ) / (A122803 (A073189 n).toNat : ℚ)

end

end A317497.P3087413748981041146

/-!
# A317498: Triangle read by rows of coefficients in expansions of (-2 + 3*x)^n, where n is nonnegative integer.

The programs for A317498, the canonical program `A317498.P17443201946331365386` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317498 has offset 0).

The definition of A317498 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A317498.P17443201946331365386

`(-2)^(row(n)-col(n))*3^col(n)/((row(n)-col(n))!*col(n)!)*row(n)!`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317498

/-- `(-2)^(row(n)-col(n))*3^col(n)/((row(n)-col(n))!*col(n)!)*row(n)!` -/
def P17443201946331365386.Spec : Prop :=
  ∀ n, P17443201946331365386.a n = (A317498 n : ℚ)

end A317498

/-! ## A317498.P10969943170428721309

`3*T(n-1,k-1)-2*T(n-1,k)` with `a(0)=1`
-/

namespace A317498.P10969943170428721309
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * SequenceMachineLib.triUpLeft a n - 2 * SequenceMachineLib.triUp a n

end

end A317498.P10969943170428721309

namespace A317498

/-- `3*T(n-1,k-1)-2*T(n-1,k)` -/
def P10969943170428721309.Spec : Prop :=
  ∀ n, P10969943170428721309.a n = A317498 n

end A317498

/-! ## A317498.P15453102744946648014

`T(n-1,k-1)-(T(n-1,k)-T(n-1,k-1))/(1-1/2)` with `a(0)=1`
-/

namespace A317498.P15453102744946648014
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (SequenceMachineLib.triUp a n - SequenceMachineLib.triUpLeft a n) / (1 - (1 : ℚ) / 2)

end

end A317498.P15453102744946648014

namespace A317498

/-- `T(n-1,k-1)-(T(n-1,k)-T(n-1,k-1))/(1-1/2)` -/
def P15453102744946648014.Spec : Prop :=
  ∀ n, P15453102744946648014.a n = (A317498 n : ℚ)

end A317498

/-! ## A317498.P2364017151693455313

`A303901(∑[2*n]%comp[∑[n]])`
-/

namespace A317498.P2364017151693455313
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A303901 ((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

end

end A317498.P2364017151693455313

namespace A317498

/-- `A303901(∑[2*n]%comp[∑[n]])` -/
def P2364017151693455313.Spec : Prop :=
  ∀ n, P2364017151693455313.a n = A317498 n

end A317498

/-! ## A317498.P15841995619193886489

`(and(2, comp[∑[n]]+n)-1)*A013620(n)`
-/

namespace A317498.P15841995619193886489
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.land 2 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n + n) : ℤ) - 1) * A013620 n

end

end A317498.P15841995619193886489

namespace A317498

/-- `(and(2, comp[∑[n]]+n)-1)*A013620(n)` -/
def P15841995619193886489.Spec : Prop :=
  ∀ n, P15841995619193886489.a n = A317498 n

end A317498

/-! ## A317498.P15112002344436914558

`2^(row(n)-col(n))*3^col(n)*A130595(n)`
-/

namespace A317498.P15112002344436914558
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ) : ℤ) * (3 ^ SequenceMachineLib.triCol n : ℚ) * (A130595 n : ℚ)

end

end A317498.P15112002344436914558

namespace A317498

/-- `2^(row(n)-col(n))*3^col(n)*A130595(n)` -/
def P15112002344436914558.Spec : Prop :=
  ∀ n, P15112002344436914558.a n = (A317498 n : ℚ)

end A317498

/-! ## A317498.P190365129448933114

`A013620(n)*A097807(n)`
-/

namespace A317498.P190365129448933114
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A013620 n * A097807 n

end

end A317498.P190365129448933114

namespace A317498

/-- `A013620(n)*A097807(n)` -/
def P190365129448933114.Spec : Prop :=
  ∀ n, P190365129448933114.a n = A317498 n

end A317498

/-! ## A317498.P7374447900493486696

`A036561(n)*A130595(n)`
-/

namespace A317498.P7374447900493486696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 n * A130595 n

end

end A317498.P7374447900493486696

namespace A317498

/-- `A036561(n)*A130595(n)` -/
def P7374447900493486696.Spec : Prop :=
  ∀ n, P7374447900493486696.a n = A317498 n

end A317498

/-! ## A317498.P15748203047333689397

`(A230445(n)+1)*A130595(n)`
-/

namespace A317498.P15748203047333689397
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A230445 n + 1) * A130595 n

end

end A317498.P15748203047333689397

namespace A317498

/-- `(A230445(n)+1)*A130595(n)` -/
def P15748203047333689397.Spec : Prop :=
  ∀ n, P15748203047333689397.a n = A317498 n

end A317498

/-! ## A317498.P3140273177373816791

`(A094617(n+1)-1)*A130595(n)`
-/

namespace A317498.P3140273177373816791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A094617 (n + 1) - 1) * A130595 n

end

end A317498.P3140273177373816791

namespace A317498

/-- `(A094617(n+1)-1)*A130595(n)` -/
def P3140273177373816791.Spec : Prop :=
  ∀ n, P3140273177373816791.a n = A317498 n

end A317498

/-!
# A317499: Coefficients in expansion of 1/(1 + 2*x - 3*x^3).

The programs for A317499, the canonical program `A317499.P9497918988111552798` is in `Seq.B000.C046`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A317499 has offset 0).

The definition of A317499 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 420 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A317499.P7458072214509111496

`ogf(1/(1+2x-3x^3))`
-/

namespace A317499.P7458072214509111496
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 2, 0, -3] n

end

end A317499.P7458072214509111496

namespace A317499

/-- `ogf(1/(1+2x-3x^3))` -/
def P7458072214509111496.Spec : Prop :=
  ∀ n, P7458072214509111496.a n = A317499 n

/-- Found by the tactic `generating_function`. -/
theorem P7458072214509111496.correct : P7458072214509111496.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A317499, Nat.add_sub_cancel, A317499.P7458072214509111496.a, A317499.P9497918988111552798.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 2 - 1 = m + 1 by omega, show m + 1 < m + 2 by omega, show m + 2 - 2 = m by omega, show m < m + 2 by omega, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A317499

/-! ## A317499.P9497918988111552798

`1-3*(a(n-1)+a(n-2))` with `a(0)=1, a(1)=-2`

The canonical program, it is in `Seq.B000.C046`.
-/

namespace A317499

/-- `1-3*(a(n-1)+a(n-2))` -/
def P9497918988111552798.Spec : Prop :=
  ∀ n, P9497918988111552798.a n = A317499 n

theorem P9497918988111552798.correct : P9497918988111552798.Spec := by
  intro n
  simp only [A317499]

end A317499

/-! ## A317499.P18230025063646866318

`1-3*a(n-1)-3*a(n-2)` with `a(0)=1, a(1)=-2`
-/

namespace A317499.P18230025063646866318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -2] fun n a =>
  1 - 3 * a (n - 1) - 3 * a (n - 2)

end

end A317499.P18230025063646866318

namespace A317499

/-- `1-3*a(n-1)-3*a(n-2)` -/
def P18230025063646866318.Spec : Prop :=
  ∀ n, P18230025063646866318.a n = A317499 n

/-- Found by the tactic `unfold_ring`. -/
theorem P18230025063646866318.correct : P18230025063646866318.Spec := by
  intro n
  simp only [A317499, Nat.add_sub_cancel, A317499.P18230025063646866318.a, A317499.P9497918988111552798.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A317499

/-! ## A317499.P5320438714766130706

`∑[A000748(n)]`
-/

namespace A317499.P5320438714766130706
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000748 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P5320438714766130706

namespace A317499

/-- `∑[A000748(n)]` -/
def P5320438714766130706.Spec : Prop :=
  ∀ n, P5320438714766130706.a n = A317499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5320438714766130706.correct : P5320438714766130706.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317499] [A317499.P5320438714766130706.f1, A317499.P5320438714766130706.a, A317499.P9497918988111552798.a] [A000748, A000748.P15350044384259342850.a]

end A317499

/-! ## A317499.P17566450644699651976

`∑[A057077(2*n)*A057083(n)]`
-/

namespace A317499.P17566450644699651976
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A057077 (2 * n) * A057083 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P17566450644699651976

namespace A317499

/-- `∑[A057077(2*n)*A057083(n)]` -/
def P17566450644699651976.Spec : Prop :=
  ∀ n, P17566450644699651976.a n = A317499 n

end A317499

/-! ## A317499.P8138063220691955495

`∑[(1-2*A000035(n))*A057083(n)]`
-/

namespace A317499.P8138063220691955495
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - 2 * A000035 n) * A057083 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P8138063220691955495

namespace A317499

/-- `∑[(1-2*A000035(n))*A057083(n)]` -/
def P8138063220691955495.Spec : Prop :=
  ∀ n, P8138063220691955495.a n = A317499 n

/-- Found by the tactic `window7_closers_references`. -/
theorem P8138063220691955495.correct : P8138063220691955495.Spec := by
  sequence_tactic Tactics.window7_closers_references [A317499] [A317499.P8138063220691955495.f1, A317499.P8138063220691955495.a, A317499.P9497918988111552798.a] [A000035, A000035.P2023072528413494694.a, A057083, A057083.P4678687838836719194.a]

end A317499

/-! ## A317499.P17390769432316228272

`∑[A123877(n)-a(n-1)-a(n-1)]` with `a(0)=1`
-/

namespace A317499.P17390769432316228272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A123877 n - f1 (n - 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P17390769432316228272

namespace A317499

/-- `∑[A123877(n)-a(n-1)-a(n-1)]` -/
def P17390769432316228272.Spec : Prop :=
  ∀ n, P17390769432316228272.a n = A317499 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17390769432316228272.correct : P17390769432316228272.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A317499] [A317499.P17390769432316228272.f1, A317499.P17390769432316228272.a, A317499.P9497918988111552798.a] [A123877, A123877.P16576122408399591432.a]

end A317499

/-! ## A317499.P6251537881085327948

`∑[ogf(1/(1+3x+3x^2))]`
-/

namespace A317499.P6251537881085327948
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, 3, 3] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P6251537881085327948

namespace A317499

/-- `∑[ogf(1/(1+3x+3x^2))]` -/
def P6251537881085327948.Spec : Prop :=
  ∀ n, P6251537881085327948.a n = A317499 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6251537881085327948.correct : P6251537881085327948.Spec := by
  sequence_tactic Tactics.keepers_merged [A317499] [A317499.P6251537881085327948.f1, A317499.P6251537881085327948.a, A317499.P9497918988111552798.a] []

end A317499

/-! ## A317499.P7393046799937844385

`∑[∑[A123877(n)-A123877(n+2)]]`
-/

namespace A317499.P7393046799937844385
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123877 n - A123877 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P7393046799937844385

namespace A317499

/-- `∑[∑[A123877(n)-A123877(n+2)]]` -/
def P7393046799937844385.Spec : Prop :=
  ∀ n, P7393046799937844385.a n = A317499 n

end A317499

/-! ## A317499.P6992180794476055448

`∑[A123877(n+3)/3]`
-/

namespace A317499.P6992180794476055448
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A123877 (n + 3) : ℚ) / 3

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P6992180794476055448

namespace A317499

/-- `∑[A123877(n+3)/3]` -/
def P6992180794476055448.Spec : Prop :=
  ∀ n, P6992180794476055448.a n = (A317499 n : ℚ)

end A317499

/-! ## A317499.P2502395732450492733

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A166578(#)]`
-/

namespace A317499.P2502395732450492733
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A166578 k : ℚ)

end

end A317499.P2502395732450492733

namespace A317499

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A166578(#)]` -/
def P2502395732450492733.Spec : Prop :=
  ∀ n, P2502395732450492733.a n = (A317499 n : ℚ)

end A317499

/-! ## A317499.P9280433418415662221

`∑[A039912(A307394(∑[n+2]))]`
-/

namespace A317499.P9280433418415662221
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A039912 (A307394 (∑ j ∈ Finset.range (n + 1), f2 j)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P9280433418415662221

namespace A317499

/-- `∑[A039912(A307394(∑[n+2]))]` -/
def P9280433418415662221.Spec : Prop :=
  ∀ n, P9280433418415662221.a n = A317499 n

end A317499

/-! ## A317499.P12168621551565144951

`∑[A307047(∑[n+3])]`
-/

namespace A317499.P12168621551565144951
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A307047 (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A317499.P12168621551565144951

namespace A317499

/-- `∑[A307047(∑[n+3])]` -/
def P12168621551565144951.Spec : Prop :=
  ∀ n, P12168621551565144951.a n = A317499 n

end A317499

