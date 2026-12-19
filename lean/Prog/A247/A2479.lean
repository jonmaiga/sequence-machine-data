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
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C033
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C040
import Seq.B000.C041
import Seq.B000.C042
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C048
import Seq.B000.C049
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
import Seq.B003.C000
import Seq.B003.C001
import Seq.B003.C004
import Seq.B003.C005
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B004.C004
import Seq.B005.C000
import Seq.B005.C002
import Seq.B006.C000
import Seq.B007.C000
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
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.offset_window_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A247900: First differences of A247681.

The programs for A247900, the canonical program `A247900.P2650157319539952679` is in `Seq.B004.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247900 has offset 1).

The definition of A247900 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247900.P2650157319539952679

`Δ[A247681(1+n)]`

The canonical program, it is in `Seq.B004.C002`.
-/

namespace A247900

/-- `Δ[A247681(1+n)]` -/
def P2650157319539952679.Spec : Prop :=
  ∀ n, P2650157319539952679.a n = A247900 (n + 1)

theorem P2650157319539952679.correct : P2650157319539952679.Spec := by
  intro n
  simp only [A247900, Nat.add_sub_cancel]

end A247900

/-! ## A247900.P7631672387042327455

`Δ[record[A247681(A291769(n))]]`
-/

namespace A247900.P7631672387042327455
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247681 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247900.P7631672387042327455

namespace A247900

/-- `Δ[record[A247681(A291769(n))]]` -/
def P7631672387042327455.Spec : Prop :=
  ∀ n, P7631672387042327455.a n = A247900 (n + 1)

end A247900

/-! ## A247900.P7858243084634650288

`A247681(n+2)-A247681(n+1)`
-/

namespace A247900.P7858243084634650288
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247681 (n + 2) - A247681 (n + 1)

end

end A247900.P7858243084634650288

namespace A247900

/-- `A247681(n+2)-A247681(n+1)` -/
def P7858243084634650288.Spec : Prop :=
  ∀ n, P7858243084634650288.a n = A247900 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P7858243084634650288.correct : P7858243084634650288.Spec := by
  intro n
  simp only [A247900, Nat.add_sub_cancel, A247900.P7858243084634650288.a, A247900.P2650157319539952679.f1, A247900.P2650157319539952679.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A247900

/-! ## A247900.P11079267660360315527

`Δ[A161705(A153400(1+n))]`
-/

namespace A247900.P11079267660360315527
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161705 (A153400 (1 + n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247900.P11079267660360315527

namespace A247900

/-- `Δ[A161705(A153400(1+n))]` -/
def P11079267660360315527.Spec : Prop :=
  ∀ n, P11079267660360315527.a n = A247900 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11079267660360315527.correct : P11079267660360315527.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247900] [A247900.P11079267660360315527.f1, A247900.P11079267660360315527.a, A247900.P2650157319539952679.f1, A247900.P2650157319539952679.a] [A153400, A153400.P3865027653638314094.f1, A153400.P3865027653638314094.a, A161705, A161705.P9285490780148837046.a, A247681, A247681.P8027396333428645478.a, A111094, A111094.P3574472597700097243.a, A061237, A061237.P5052601919176040914.f1, A061237.P5052601919176040914.a]

end A247900

/-! ## A247900.P6444914806982430255

`Δ[record[A171435(A161705(n))]]`
-/

namespace A247900.P6444914806982430255
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A161705 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247900.P6444914806982430255

namespace A247900

/-- `Δ[record[A171435(A161705(n))]]` -/
def P6444914806982430255.Spec : Prop :=
  ∀ n, P6444914806982430255.a n = A247900 (n + 1)

end A247900

/-! ## A247900.P12629296237188485823

`Δ[record[A171435(A239129(n+1)+2)]]`
-/

namespace A247900.P12629296237188485823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A239129 (n + 1) + 2).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247900.P12629296237188485823

namespace A247900

/-- `Δ[record[A171435(A239129(n+1)+2)]]` -/
def P12629296237188485823.Spec : Prop :=
  ∀ n, P12629296237188485823.a n = A247900 (n + 1)

end A247900

/-! ## A247900.P9583450067214915986

`Δ[filter[a(n-1)+18, A005171(#)]]` with `a(0)=1`
-/

namespace A247900.P9583450067214915986
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f2 =>
  f2 (n - 1) + 18

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A005171 (f2 j) = 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A247900.P9583450067214915986

namespace A247900

/-- `Δ[filter[a(n-1)+18, A005171(#)]]` -/
def P9583450067214915986.Spec : Prop :=
  ∀ n, P9583450067214915986.a n = A247900 (n + 1)

end A247900

/-!
# A247901: First differences of A247682.

The programs for A247901, the canonical program `A247901.P14797329199047248057` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247901 has offset 1).

The definition of A247901 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247901.P14797329199047248057

`Δ[A247682(1+n)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A247901

/-- `Δ[A247682(1+n)]` -/
def P14797329199047248057.Spec : Prop :=
  ∀ n, P14797329199047248057.a n = A247901 (n + 1)

theorem P14797329199047248057.correct : P14797329199047248057.Spec := by
  intro n
  simp only [A247901, Nat.add_sub_cancel]

end A247901

/-! ## A247901.P3720900916693078109

`Δ[record[A247682(A291769(n))]]`
-/

namespace A247901.P3720900916693078109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247682 (A291769 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247901.P3720900916693078109

namespace A247901

/-- `Δ[record[A247682(A291769(n))]]` -/
def P3720900916693078109.Spec : Prop :=
  ∀ n, P3720900916693078109.a n = A247901 (n + 1)

end A247901

/-! ## A247901.P16212326209089698131

`A247682(n+2)-A247682(n+1)`
-/

namespace A247901.P16212326209089698131
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247682 (n + 2) - A247682 (n + 1)

end

end A247901.P16212326209089698131

namespace A247901

/-- `A247682(n+2)-A247682(n+1)` -/
def P16212326209089698131.Spec : Prop :=
  ∀ n, P16212326209089698131.a n = A247901 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P16212326209089698131.correct : P16212326209089698131.Spec := by
  intro n
  simp only [A247901, Nat.add_sub_cancel, A247901.P16212326209089698131.a, A247901.P14797329199047248057.f1, A247901.P14797329199047248057.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A247901

/-! ## A247901.P17166984589964082786

`A247682(A020725(n+1))%A247682(n+1)`
-/

namespace A247901.P17166984589964082786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247682 (A020725 (n + 1)).toNat) (A247682 (n + 1))

end

end A247901.P17166984589964082786

namespace A247901

/-- `A247682(A020725(n+1))%A247682(n+1)` -/
def P17166984589964082786.Spec : Prop :=
  ∀ n, P17166984589964082786.a n = A247901 (n + 1)

end A247901

/-! ## A247901.P2069204533036696123

`Δ[record[A171435(A242215(n+4))]]`
-/

namespace A247901.P2069204533036696123
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A242215 (n + 4)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247901.P2069204533036696123

namespace A247901

/-- `Δ[record[A171435(A242215(n+4))]]` -/
def P2069204533036696123.Spec : Prop :=
  ∀ n, P2069204533036696123.a n = A247901 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2069204533036696123.correct : P2069204533036696123.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247901] [A247901.P2069204533036696123.f2, A247901.P2069204533036696123.f1, A247901.P2069204533036696123.a, A247901.P14797329199047248057.f1, A247901.P14797329199047248057.a] [A171435, A171435.P10205191891954420849.f1, A171435.P10205191891954420849.a, A242215, A242215.P1960096412807353825.a, A247682, A247682.P4172309602348026969.f1, A247682.P4172309602348026969.a, A000265, A000265.P16482698636471710744.a]

end A247901

/-! ## A247901.P15857178946766213535

`Δ[∩[A092256(1+n), A017221(n)]]`
-/

namespace A247901.P15857178946766213535
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092256 (1 + n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017221 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A247901.P15857178946766213535

namespace A247901

/-- `Δ[∩[A092256(1+n), A017221(n)]]` -/
def P15857178946766213535.Spec : Prop :=
  ∀ n, P15857178946766213535.a n = A247901 (n + 1)

end A247901

/-! ## A247901.P4545868915079583643

`Δ[record[A247682(A128227(n))]]`
-/

namespace A247901.P4545868915079583643
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247682 (A128227 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247901.P4545868915079583643

namespace A247901

/-- `Δ[record[A247682(A128227(n))]]` -/
def P4545868915079583643.Spec : Prop :=
  ∀ n, P4545868915079583643.a n = A247901 (n + 1)

end A247901

/-! ## A247901.P3836247620440529650

`Δ[record[A247682(A257212(n))]]`
-/

namespace A247901.P3836247620440529650
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247682 (A257212 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247901.P3836247620440529650

namespace A247901

/-- `Δ[record[A247682(A257212(n))]]` -/
def P3836247620440529650.Spec : Prop :=
  ∀ n, P3836247620440529650.a n = A247901 (n + 1)

end A247901

/-!
# A247902: First differences of A247683.

The programs for A247902, the canonical program `A247902.P10788922885650217353` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247902 has offset 1).

The definition of A247902 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 9999 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247902.P10788922885650217353

`Δ[A247683(1+n)]`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A247902

/-- `Δ[A247683(1+n)]` -/
def P10788922885650217353.Spec : Prop :=
  ∀ n, P10788922885650217353.a n = A247902 (n + 1)

theorem P10788922885650217353.correct : P10788922885650217353.Spec := by
  intro n
  simp only [A247902, Nat.add_sub_cancel]

end A247902

/-! ## A247902.P12790345981432062133

`A247683(n+2)-A247683(1+n)`
-/

namespace A247902.P12790345981432062133
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247683 (n + 2) - A247683 (1 + n)

end

end A247902.P12790345981432062133

namespace A247902

/-- `A247683(n+2)-A247683(1+n)` -/
def P12790345981432062133.Spec : Prop :=
  ∀ n, P12790345981432062133.a n = A247902 (n + 1)

/-- Found by the tactic `unfold_ring`. -/
theorem P12790345981432062133.correct : P12790345981432062133.Spec := by
  intro n
  simp only [A247902, Nat.add_sub_cancel, A247902.P12790345981432062133.a, A247902.P10788922885650217353.f1, A247902.P10788922885650217353.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A247902

/-! ## A247902.P9686760304268117355

`Δ[record[A247683(A158416(n))]]`
-/

namespace A247902.P9686760304268117355
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247683 (A158416 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247902.P9686760304268117355

namespace A247902

/-- `Δ[record[A247683(A158416(n))]]` -/
def P9686760304268117355.Spec : Prop :=
  ∀ n, P9686760304268117355.a n = A247902 (n + 1)

end A247902

/-! ## A247902.P2070872415571387873

`Δ[record[A171435(A239129(n+1)+8)]]`
-/

namespace A247902.P2070872415571387873
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A239129 (n + 1) + 8).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247902.P2070872415571387873

namespace A247902

/-- `Δ[record[A171435(A239129(n+1)+8)]]` -/
def P2070872415571387873.Spec : Prop :=
  ∀ n, P2070872415571387873.a n = A247902 (n + 1)

end A247902

/-! ## A247902.P3392898860764735882

`Δ[∩[A091300(n+1), A017245(n)]]`
-/

namespace A247902.P3392898860764735882
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091300 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017245 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∧ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A247902.P3392898860764735882

namespace A247902

/-- `Δ[∩[A091300(n+1), A017245(n)]]` -/
def P3392898860764735882.Spec : Prop :=
  ∀ n, P3392898860764735882.a n = A247902 (n + 1)

end A247902

/-! ## A247902.P11913614393020868763

`Δ[filter[18*n+7, A005171(#)]]`
-/

namespace A247902.P11913614393020868763
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  18 * n + 7

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => A005171 (f2 j) = 1) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ)

end

end A247902.P11913614393020868763

namespace A247902

/-- `Δ[filter[18*n+7, A005171(#)]]` -/
def P11913614393020868763.Spec : Prop :=
  ∀ n, P11913614393020868763.a n = A247902 (n + 1)

end A247902

/-! ## A247902.P11621669363300303874

`Δ[record[A171435(A016777(6*n+8))]]`
-/

namespace A247902.P11621669363300303874
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A171435 (A016777 (6 * n + 8)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247902.P11621669363300303874

namespace A247902

/-- `Δ[record[A171435(A016777(6*n+8))]]` -/
def P11621669363300303874.Spec : Prop :=
  ∀ n, P11621669363300303874.a n = A247902 (n + 1)

end A247902

/-! ## A247902.P15267716974189200852

`Δ[record[A191558(A239129(n+1)+8)]]`
-/

namespace A247902.P15267716974189200852
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191558 (A239129 (n + 1) + 8).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247902.P15267716974189200852

namespace A247902

/-- `Δ[record[A191558(A239129(n+1)+8)]]` -/
def P15267716974189200852.Spec : Prop :=
  ∀ n, P15267716974189200852.a n = A247902 (n + 1)

end A247902

/-! ## A247902.P13293915331744167430

`Δ[record[A288469(A239129(n+1)+8)]]`
-/

namespace A247902.P13293915331744167430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288469 (A239129 (n + 1) + 8).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247902.P13293915331744167430

namespace A247902

/-- `Δ[record[A288469(A239129(n+1)+8)]]` -/
def P13293915331744167430.Spec : Prop :=
  ∀ n, P13293915331744167430.a n = A247902 (n + 1)

end A247902

/-!
# A247903: Start with a single square; at n-th generation add a square at each expandable vertex (this is the "vertex to side" version); a(n) is the sum of all label values at n-th generation. (See comment for construction rules.)

The programs for A247903, the canonical program `A247903.P6717913669892192534` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247903 has offset 0).

The definition of A247903 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A247903.P1398025123397057902

`ogf((1+3x+2x^2+2x^3)/(1-2x-x^2+4x^3-2x^4))`
-/

namespace A247903.P1398025123397057902
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3, 2, 2] [1, -2, -1, 4, -2] n

end

end A247903.P1398025123397057902

namespace A247903

/-- `ogf((1+3x+2x^2+2x^3)/(1-2x-x^2+4x^3-2x^4))` -/
def P1398025123397057902.Spec : Prop :=
  ∀ n, P1398025123397057902.a n = A247903 n

/-- Found by the tactic `generating_function`. -/
theorem P1398025123397057902.correct : P1398025123397057902.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247903, Nat.add_sub_cancel, A247903.P1398025123397057902.a, A247903.P6717913669892192534.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A247903

/-! ## A247903.P6717913669892192534

`2*a(n-1)+a(n-2)-4*a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=5, a(2)=13, a(3)=29`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247903

/-- `2*a(n-1)+a(n-2)-4*a(n-3)+2*a(n-4)` -/
def P6717913669892192534.Spec : Prop :=
  ∀ n, P6717913669892192534.a n = A247903 n

theorem P6717913669892192534.correct : P6717913669892192534.Spec := by
  intro n
  simp only [A247903]

end A247903

/-! ## A247903.P13687661246316913790

`∑[2*(a(n-2)+4)]` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A247903.P13687661246316913790
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 8] fun n f1 =>
  2 * (f1 (n - 2) + 4)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247903.P13687661246316913790

namespace A247903

/-- `∑[2*(a(n-2)+4)]` -/
def P13687661246316913790.Spec : Prop :=
  ∀ n, (P13687661246316913790.a n : ℤ) = A247903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13687661246316913790.correct : P13687661246316913790.Spec := by
  sequence_tactic Tactics.keepers_merged [A247903] [A247903.P13687661246316913790.f1, A247903.P13687661246316913790.a, A247903.P6717913669892192534.a] []

end A247903

/-! ## A247903.P12725604628252399672

`∑[∑[2*a(n-2)]]` with `a(0)=1, a(1)=3, a(2)=4, a(3)=8`
-/

namespace A247903.P12725604628252399672
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 4, 8] fun n f2 =>
  2 * f2 (n - 2)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247903.P12725604628252399672

namespace A247903

/-- `∑[∑[2*a(n-2)]]` -/
def P12725604628252399672.Spec : Prop :=
  ∀ n, (P12725604628252399672.a n : ℤ) = A247903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12725604628252399672.correct : P12725604628252399672.Spec := by
  sequence_tactic Tactics.keepers_merged [A247903] [A247903.P12725604628252399672.f2, A247903.P12725604628252399672.f1, A247903.P12725604628252399672.a, A247903.P6717913669892192534.a] []

end A247903

/-! ## A247903.P2998675171426896287

`2*(a(n-2)+4*n)-5` with `a(0)=1, a(1)=5`
-/

namespace A247903.P2998675171426896287
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * (a (n - 2) + (4 * n : ℤ)) - 5

end

end A247903.P2998675171426896287

namespace A247903

/-- `2*(a(n-2)+4*n)-5` -/
def P2998675171426896287.Spec : Prop :=
  ∀ n, P2998675171426896287.a n = A247903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P2998675171426896287.correct : P2998675171426896287.Spec := by
  sequence_tactic Tactics.keepers_merged [A247903] [A247903.P2998675171426896287.a, A247903.P6717913669892192534.a] []

end A247903

/-! ## A247903.P17301810512789920587

`∑[a(n-2)+a(n-2)+8]` with `a(0)=1, a(1)=4, a(2)=8`
-/

namespace A247903.P17301810512789920587
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 8] fun n f1 =>
  f1 (n - 2) + (f1 (n - 2) + 8)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247903.P17301810512789920587

namespace A247903

/-- `∑[a(n-2)+a(n-2)+8]` -/
def P17301810512789920587.Spec : Prop :=
  ∀ n, (P17301810512789920587.a n : ℤ) = A247903 n

/-- Found by the tactic `keepers_merged`. -/
theorem P17301810512789920587.correct : P17301810512789920587.Spec := by
  sequence_tactic Tactics.keepers_merged [A247903] [A247903.P17301810512789920587.f1, A247903.P17301810512789920587.a, A247903.P6717913669892192534.a] []

end A247903

/-! ## A247903.P621639151867041495

`2*A276677(n+1)-3`
-/

namespace A247903.P621639151867041495
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A276677 (n + 1) - 3

end

end A247903.P621639151867041495

namespace A247903

/-- `2*A276677(n+1)-3` -/
def P621639151867041495.Spec : Prop :=
  ∀ n, P621639151867041495.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P621639151867041495.correct : P621639151867041495.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P621639151867041495.a, A247903.P6717913669892192534.a] [A276677, A276677.P13548950270199122373.a]

end A247903

/-! ## A247903.P10377887876429529444

`∑[2*A347789(n+1)]+1`
-/

namespace A247903.P10377887876429529444
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A347789 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247903.P10377887876429529444

namespace A247903

/-- `∑[2*A347789(n+1)]+1` -/
def P10377887876429529444.Spec : Prop :=
  ∀ n, P10377887876429529444.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10377887876429529444.correct : P10377887876429529444.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P10377887876429529444.f1, A247903.P10377887876429529444.a, A247903.P6717913669892192534.a] [A347789, A347789.P16837584105902591356.a]

end A247903

/-! ## A247903.P11534734060371529254

`∑[A288732(2*n)-2]+1`
-/

namespace A247903.P11534734060371529254
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A288732 (2 * n) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247903.P11534734060371529254

namespace A247903

/-- `∑[A288732(2*n)-2]+1` -/
def P11534734060371529254.Spec : Prop :=
  ∀ n, P11534734060371529254.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11534734060371529254.correct : P11534734060371529254.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P11534734060371529254.f1, A247903.P11534734060371529254.a, A247903.P6717913669892192534.a] [A288732, A288732.P2978209834823806513.a]

end A247903

/-! ## A247903.P818868075012895178

`∑[4*(A052955(n)-1)]+1`
-/

namespace A247903.P818868075012895178
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  4 * (A052955 n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247903.P818868075012895178

namespace A247903

/-- `∑[4*(A052955(n)-1)]+1` -/
def P818868075012895178.Spec : Prop :=
  ∀ n, P818868075012895178.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P818868075012895178.correct : P818868075012895178.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P818868075012895178.f1, A247903.P818868075012895178.a, A247903.P6717913669892192534.a] [A052955, A052955.P5313474801376957548.a]

end A247903

/-! ## A247903.P11024996171868090398

`2*∑[A029744(n+4)-4]+1`
-/

namespace A247903.P11024996171868090398
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (n + 4) - 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A247903.P11024996171868090398

namespace A247903

/-- `2*∑[A029744(n+4)-4]+1` -/
def P11024996171868090398.Spec : Prop :=
  ∀ n, P11024996171868090398.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11024996171868090398.correct : P11024996171868090398.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P11024996171868090398.f1, A247903.P11024996171868090398.a, A247903.P6717913669892192534.a] [A029744, A029744.P1115822501332250061.a]

end A247903

/-! ## A247903.P7565890226492855188

`2*∑[∑[∑[A131575(n)]]-1]+1`
-/

namespace A247903.P7565890226492855188
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A247903.P7565890226492855188

namespace A247903

/-- `2*∑[∑[∑[A131575(n)]]-1]+1` -/
def P7565890226492855188.Spec : Prop :=
  ∀ n, P7565890226492855188.a n = A247903 n

end A247903

/-! ## A247903.P7997926601069729605

`∑[∑[A029744(A265283(n))]]`
-/

namespace A247903.P7997926601069729605
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029744 (A265283 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247903.P7997926601069729605

namespace A247903

/-- `∑[∑[A029744(A265283(n))]]` -/
def P7997926601069729605.Spec : Prop :=
  ∀ n, P7997926601069729605.a n = A247903 n

end A247903

/-! ## A247903.P5315428292404136610

`∑[A061776(n)+A347789(n+1)/2]`
-/

namespace A247903.P5315428292404136610
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A061776 n : ℚ) + (A347789 (n + 1) : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247903.P5315428292404136610

namespace A247903

/-- `∑[A061776(n)+A347789(n+1)/2]` -/
def P5315428292404136610.Spec : Prop :=
  ∀ n, P5315428292404136610.a n = (A247903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5315428292404136610.correct : P5315428292404136610.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P5315428292404136610.f1, A247903.P5315428292404136610.a, A247903.P6717913669892192534.a] [A061776, A061776.P6419063357440924845.a, A347789, A347789.P16837584105902591356.a]

end A247903

/-! ## A247903.P9186357690754000654

`A061777(n)+A247905(n)-A247619(n)`
-/

namespace A247903.P9186357690754000654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A061777 n + (A247905 n - A247619 n)

end

end A247903.P9186357690754000654

namespace A247903

/-- `A061777(n)+A247905(n)-A247619(n)` -/
def P9186357690754000654.Spec : Prop :=
  ∀ n, P9186357690754000654.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9186357690754000654.correct : P9186357690754000654.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P9186357690754000654.a, A247903.P6717913669892192534.a] [A061777, A061777.P5924743191704226321.a, A247619, A247619.P7380383791181226722.a, A247905, A247905.P5380540676079125116.a, A027383, A027383.P10469167402787846246.a]

end A247903

/-! ## A247903.P375865023251149805

`(A247619(n)+A061777(n))/2`
-/

namespace A247903.P375865023251149805
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247619 n + A061777 n : ℚ) / 2

end

end A247903.P375865023251149805

namespace A247903

/-- `(A247619(n)+A061777(n))/2` -/
def P375865023251149805.Spec : Prop :=
  ∀ n, P375865023251149805.a n = (A247903 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P375865023251149805.correct : P375865023251149805.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P375865023251149805.a, A247903.P6717913669892192534.a] [A061777, A061777.P5924743191704226321.a, A247619, A247619.P7380383791181226722.a, A027383, A027383.P10469167402787846246.a]

end A247903

/-! ## A247903.P16880414855622742651

`2*A247619(n)-A247905(n)`
-/

namespace A247903.P16880414855622742651
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A247619 n - A247905 n

end

end A247903.P16880414855622742651

namespace A247903

/-- `2*A247619(n)-A247905(n)` -/
def P16880414855622742651.Spec : Prop :=
  ∀ n, P16880414855622742651.a n = A247903 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16880414855622742651.correct : P16880414855622742651.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247903] [A247903.P16880414855622742651.a, A247903.P6717913669892192534.a] [A247619, A247619.P7380383791181226722.a, A247905, A247905.P5380540676079125116.a, A027383, A027383.P10469167402787846246.a]

end A247903

/-!
# A247904: Start with a single pentagon; at n-th generation add a pentagon at each expandable vertex (this is the "vertex to side" version); a(n) is the sum of all label values at n-th generation. (See comment for construction rules.)

The programs for A247904, the canonical program `A247904.P15407429314126461153` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247904 has offset 0).

The definition of A247904 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A247904.P11731221802273296295

`ogf((1+2x+2x^2)/(1-4x+5x^2-2x^3))`
-/

namespace A247904.P11731221802273296295
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2] [1, -4, 5, -2] n

end

end A247904.P11731221802273296295

namespace A247904

/-- `ogf((1+2x+2x^2)/(1-4x+5x^2-2x^3))` -/
def P11731221802273296295.Spec : Prop :=
  ∀ n, P11731221802273296295.a n = A247904 n

/-- Found by the tactic `generating_function`. -/
theorem P11731221802273296295.correct : P11731221802273296295.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247904, Nat.add_sub_cancel, A247904.P11731221802273296295.a, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      rw [SequenceMachineLib.ogf_apply]
      simp (disch := omega) only [Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_zero, ih]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num [SequenceMachineLib.roundAway]
      try decide
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags (n := m + 3) _ _ (by simp) (by simp)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [ih]
      first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A247904

/-! ## A247904.P15407429314126461153

`10*2^n-(5*n+9)`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247904

/-- `10*2^n-(5*n+9)` -/
def P15407429314126461153.Spec : Prop :=
  ∀ n, P15407429314126461153.a n = A247904 n

theorem P15407429314126461153.correct : P15407429314126461153.Spec := by
  intro n
  simp only [A247904]

end A247904

/-! ## A247904.P18278349954879168602

`5*A000225(n)+a(n-1)` with `a(0)=1`
-/

namespace A247904.P18278349954879168602
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  5 * A000225 n + a (n - 1)

end

end A247904.P18278349954879168602

namespace A247904

/-- `5*A000225(n)+a(n-1)` -/
def P18278349954879168602.Spec : Prop :=
  ∀ n, P18278349954879168602.a n = A247904 n

/-- Found by the tactic `recursion_induction_references`. -/
theorem P18278349954879168602.correct : P18278349954879168602.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A247904, Nat.add_sub_cancel, A247904.P18278349954879168602.a, A247904.P15407429314126461153.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
      try ((try field_simp); ring_nf)
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A247904, Nat.add_sub_cancel, A247904.P18278349954879168602.a, A247904.P15407429314126461153.a, A000225, A000225.P6535533121115206393.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith | ((try field_simp); ring_nf)

end A247904

/-! ## A247904.P7294893057441417273

`4*a(n-1)-5*a(n-2)+2*a(n-3)` with `a(0)=1, a(1)=6, a(2)=21`
-/

namespace A247904.P7294893057441417273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 6, 21] fun n a =>
  4 * a (n - 1) - 5 * a (n - 2) + 2 * a (n - 3)

end

end A247904.P7294893057441417273

namespace A247904

/-- `4*a(n-1)-5*a(n-2)+2*a(n-3)` -/
def P7294893057441417273.Spec : Prop :=
  ∀ n, P7294893057441417273.a n = A247904 n

/-- Found by the tactic `recursion_induction`. -/
theorem P7294893057441417273.correct : P7294893057441417273.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A247904, Nat.add_sub_cancel, A247904.P7294893057441417273.a, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A247904, Nat.add_sub_cancel, A247904.P7294893057441417273.a, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [h1, h2, h3]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A247904

/-! ## A247904.P1842163444622835418

`∑[ogf((1+2x+2x^2)/(1-3x+2x^2))]`
-/

namespace A247904.P1842163444622835418
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 2] [1, -3, 2] n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P1842163444622835418

namespace A247904

/-- `∑[ogf((1+2x+2x^2)/(1-3x+2x^2))]` -/
def P1842163444622835418.Spec : Prop :=
  ∀ n, P1842163444622835418.a n = A247904 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1842163444622835418.correct : P1842163444622835418.Spec := by
  sequence_tactic Tactics.keepers_merged [A247904] [A247904.P1842163444622835418.f1, A247904.P1842163444622835418.a, A247904.P15407429314126461153.a] []

end A247904

/-! ## A247904.P16091556117608349700

`∑[or(1, 5*(2^n-1))]`
-/

namespace A247904.P16091556117608349700
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 1 (5 * ((2 ^ n : ℤ) - 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P16091556117608349700

namespace A247904

/-- `∑[or(1, 5*(2^n-1))]` -/
def P16091556117608349700.Spec : Prop :=
  ∀ n, P16091556117608349700.a n = A247904 n

end A247904

/-! ## A247904.P7958421257704449911

`∑[2*a(n-1)+5]` with `a(0)=1, a(1)=5`
-/

namespace A247904.P7958421257704449911
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 * f1 (n - 1) + 5

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P7958421257704449911

namespace A247904

/-- `∑[2*a(n-1)+5]` -/
def P7958421257704449911.Spec : Prop :=
  ∀ n, (P7958421257704449911.a n : ℤ) = A247904 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7958421257704449911.correct : P7958421257704449911.Spec := by
  sequence_tactic Tactics.keepers_merged [A247904] [A247904.P7958421257704449911.f1, A247904.P7958421257704449911.a, A247904.P15407429314126461153.a] []

end A247904

/-! ## A247904.P480100562485525761

`∑[∑[2*a(n-1)]]` with `a(0)=1, a(1)=4, a(2)=10`
-/

namespace A247904.P480100562485525761
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [1, 4, 10] fun n f2 =>
  2 * f2 (n - 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P480100562485525761

namespace A247904

/-- `∑[∑[2*a(n-1)]]` -/
def P480100562485525761.Spec : Prop :=
  ∀ n, (P480100562485525761.a n : ℤ) = A247904 n

/-- Found by the tactic `keepers_merged`. -/
theorem P480100562485525761.correct : P480100562485525761.Spec := by
  sequence_tactic Tactics.keepers_merged [A247904] [A247904.P480100562485525761.f2, A247904.P480100562485525761.f1, A247904.P480100562485525761.a, A247904.P15407429314126461153.a] []

end A247904

/-! ## A247904.P8768741169019005831

`5*n+2*a(n-1)-1` with `a(0)=1`
-/

namespace A247904.P8768741169019005831
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (5 * n : ℤ) + 2 * a (n - 1) - 1

end

end A247904.P8768741169019005831

namespace A247904

/-- `5*n+2*a(n-1)-1` -/
def P8768741169019005831.Spec : Prop :=
  ∀ n, P8768741169019005831.a n = A247904 n

/-- Found by the tactic `recursion_induction`. -/
theorem P8768741169019005831.correct : P8768741169019005831.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      simp [A247904, Nat.add_sub_cancel, A247904.P8768741169019005831.a, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 1 =>
      have h1 := ih m (by omega)
      simp only [A247904, Nat.add_sub_cancel, A247904.P8768741169019005831.a, A247904.P15407429314126461153.a, SequenceMachineLib.memo_apply] at h1 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 1 - 1 = m by omega, show m < m + 1 by omega, ↓reduceIte]
      push_cast at h1 ⊢
      rw [h1]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A247904

/-! ## A247904.P12384714996756607720

`∑[a(n-1)+a(n-1)+5]` with `a(0)=1, a(1)=5`
-/

namespace A247904.P12384714996756607720
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) + 5)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P12384714996756607720

namespace A247904

/-- `∑[a(n-1)+a(n-1)+5]` -/
def P12384714996756607720.Spec : Prop :=
  ∀ n, (P12384714996756607720.a n : ℤ) = A247904 n

/-- Found by the tactic `offset_window_closers`. -/
theorem P12384714996756607720.correct : P12384714996756607720.Spec := by
  sequence_tactic Tactics.offset_window_closers [A247904] [A247904.P12384714996756607720.f1, A247904.P12384714996756607720.a, A247904.P15407429314126461153.a] []

end A247904

/-! ## A247904.P8208340981010648643

`∑[A270810(n+2)-1]`
-/

namespace A247904.P8208340981010648643
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270810 (n + 2) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P8208340981010648643

namespace A247904

/-- `∑[A270810(n+2)-1]` -/
def P8208340981010648643.Spec : Prop :=
  ∀ n, P8208340981010648643.a n = A247904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8208340981010648643.correct : P8208340981010648643.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247904] [A247904.P8208340981010648643.f1, A247904.P8208340981010648643.a, A247904.P15407429314126461153.a] [A270810, A270810.P8587742924493596411.a]

end A247904

/-! ## A247904.P3145549028890845780

`∑[A164143(n+3)-5]`
-/

namespace A247904.P3145549028890845780
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164143 (n + 3) - 5

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P3145549028890845780

namespace A247904

/-- `∑[A164143(n+3)-5]` -/
def P3145549028890845780.Spec : Prop :=
  ∀ n, P3145549028890845780.a n = A247904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3145549028890845780.correct : P3145549028890845780.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247904] [A247904.P3145549028890845780.f1, A247904.P3145549028890845780.a, A247904.P15407429314126461153.a] [A164143, A164143.P1851592452922551319.a]

end A247904

/-! ## A247904.P9764342570373945911

`∑[2*A131051(n+1)-1]`
-/

namespace A247904.P9764342570373945911
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A131051 (n + 1) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P9764342570373945911

namespace A247904

/-- `∑[2*A131051(n+1)-1]` -/
def P9764342570373945911.Spec : Prop :=
  ∀ n, P9764342570373945911.a n = A247904 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9764342570373945911.correct : P9764342570373945911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247904] [A247904.P9764342570373945911.f1, A247904.P9764342570373945911.a, A247904.P15407429314126461153.a] [A131051, A131051.P13950999472243714415.a]

end A247904

/-! ## A247904.P3015938142872976024

`∑[abs(2-(A134067(n)+A000225(n)))]`
-/

namespace A247904.P3015938142872976024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |2 - (A134067 n + A000225 n)|

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P3015938142872976024

namespace A247904

/-- `∑[abs(2-(A134067(n)+A000225(n)))]` -/
def P3015938142872976024.Spec : Prop :=
  ∀ n, P3015938142872976024.a n = A247904 n

end A247904

/-! ## A247904.P17302896165675443873

`∑[char[A214336(n)]+5*A000225(n)]`
-/

namespace A247904.P17302896165675443873
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A214336 n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f2 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) + 5 * A000225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P17302896165675443873

namespace A247904

/-- `∑[char[A214336(n)]+5*A000225(n)]` -/
def P17302896165675443873.Spec : Prop :=
  ∀ n, P17302896165675443873.a n = A247904 n

end A247904

/-! ## A247904.P4831980306472721262

`∑[∑[A029746(2*n+1)]-A029746(2*n)]`
-/

namespace A247904.P4831980306472721262
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029746 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - A029746 (2 * n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247904.P4831980306472721262

namespace A247904

/-- `∑[∑[A029746(2*n+1)]-A029746(2*n)]` -/
def P4831980306472721262.Spec : Prop :=
  ∀ n, P4831980306472721262.a n = A247904 n

/-- Found by the tactic `offset_window_closers_references`. -/
theorem P4831980306472721262.correct : P4831980306472721262.Spec := by
  sequence_tactic Tactics.offset_window_closers_references [A247904] [A247904.P4831980306472721262.f2, A247904.P4831980306472721262.f1, A247904.P4831980306472721262.a, A247904.P15407429314126461153.a] [A029746, A029746.P15943029397173327638.a]

end A247904

/-!
# A247905: Start with a single hexagon; at n-th generation add a hexagon at each expandable vertex (this is the "vertex to side" version); a(n) is the sum of all label values at n-th generation. (See comment for construction rules.)

The programs for A247905, the canonical program `A247905.P5380540676079125116` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247905 has offset 0).

The definition of A247905 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A247905.P4195769265970187235

`ogf((1+5x+4x^2+2x^3)/(1-2x-x^2+4x^3-2x^4))`
-/

namespace A247905.P4195769265970187235
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 5, 4, 2] [1, -2, -1, 4, -2] n

end

end A247905.P4195769265970187235

namespace A247905

/-- `ogf((1+5x+4x^2+2x^3)/(1-2x-x^2+4x^3-2x^4))` -/
def P4195769265970187235.Spec : Prop :=
  ∀ n, P4195769265970187235.a n = A247905 n

/-- Found by the tactic `generating_function`. -/
theorem P4195769265970187235.correct : P4195769265970187235.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247905, Nat.add_sub_cancel, A247905.P4195769265970187235.a, A247905.P5380540676079125116.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A247905

/-! ## A247905.P5380540676079125116

`2*a(n-1)+a(n-2)-4*a(n-3)+2*a(n-4)` with `a(0)=1, a(1)=7, a(2)=19, a(3)=43`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247905

/-- `2*a(n-1)+a(n-2)-4*a(n-3)+2*a(n-4)` -/
def P5380540676079125116.Spec : Prop :=
  ∀ n, P5380540676079125116.a n = A247905 n

theorem P5380540676079125116.correct : P5380540676079125116.Spec := by
  intro n
  simp only [A247905]

end A247905

/-! ## A247905.P10356709795331008452

`∑[∑[2*a(n-2)]-3]+1` with `a(0)=3, a(1)=6`
-/

namespace A247905.P10356709795331008452
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.rec [3, 6] fun n f2 =>
  2 * f2 (n - 2)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) - 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247905.P10356709795331008452

namespace A247905

/-- `∑[∑[2*a(n-2)]-3]+1` -/
def P10356709795331008452.Spec : Prop :=
  ∀ n, P10356709795331008452.a n = A247905 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10356709795331008452.correct : P10356709795331008452.Spec := by
  sequence_tactic Tactics.keepers_merged [A247905] [A247905.P10356709795331008452.f2, A247905.P10356709795331008452.f1, A247905.P10356709795331008452.a, A247905.P5380540676079125116.a] []

end A247905

/-! ## A247905.P3701391239396151919

`2*A061777(n)-1`
-/

namespace A247905.P3701391239396151919
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A061777 n - 1

end

end A247905.P3701391239396151919

namespace A247905

/-- `2*A061777(n)-1` -/
def P3701391239396151919.Spec : Prop :=
  ∀ n, P3701391239396151919.a n = A247905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3701391239396151919.correct : P3701391239396151919.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247905] [A247905.P3701391239396151919.a, A247905.P5380540676079125116.a] [A061777, A061777.P5924743191704226321.a]

end A247905

/-! ## A247905.P18300194658944758589

`∑[2*A061776(n)]-1`
-/

namespace A247905.P18300194658944758589
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A061776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - 1

end

end A247905.P18300194658944758589

namespace A247905

/-- `∑[2*A061776(n)]-1` -/
def P18300194658944758589.Spec : Prop :=
  ∀ n, P18300194658944758589.a n = A247905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18300194658944758589.correct : P18300194658944758589.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247905] [A247905.P18300194658944758589.f1, A247905.P18300194658944758589.a, A247905.P5380540676079125116.a] [A061776, A061776.P6419063357440924845.a]

end A247905

/-! ## A247905.P12890473599807160657

`∑[∑[A033484(ceil(n/2))]]+n²`
-/

namespace A247905.P12890473599807160657
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033484 ⌈(n : ℚ) / 2⌉.toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + (n ^ 2 : ℤ)

end

end A247905.P12890473599807160657

namespace A247905

/-- `∑[∑[A033484(ceil(n/2))]]+n²` -/
def P12890473599807160657.Spec : Prop :=
  ∀ n, P12890473599807160657.a n = A247905 n

end A247905

/-! ## A247905.P10931692809191866988

`3*∑[∑[∑[A131575(n)]]-1]+1`
-/

namespace A247905.P10931692809191866988
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131575 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * (∑ j ∈ Finset.range (n + 1), f1 j) + 1

end

end A247905.P10931692809191866988

namespace A247905

/-- `3*∑[∑[∑[A131575(n)]]-1]+1` -/
def P10931692809191866988.Spec : Prop :=
  ∀ n, P10931692809191866988.a n = A247905 n

end A247905

/-! ## A247905.P4623807687616151850

`∑[A040000(n)*A061776(n)]`
-/

namespace A247905.P4623807687616151850
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040000 n * A061776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247905.P4623807687616151850

namespace A247905

/-- `∑[A040000(n)*A061776(n)]` -/
def P4623807687616151850.Spec : Prop :=
  ∀ n, P4623807687616151850.a n = A247905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4623807687616151850.correct : P4623807687616151850.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247905] [A247905.P4623807687616151850.f1, A247905.P4623807687616151850.a, A247905.P5380540676079125116.a] [A040000, A040000.P13981935369101830614.a, A061776, A061776.P6419063357440924845.a]

end A247905

/-! ## A247905.P14398984539033375134

`∑[A036453(n+1)*A061776(n)]`
-/

namespace A247905.P14398984539033375134
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036453 (n + 1) * A061776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247905.P14398984539033375134

namespace A247905

/-- `∑[A036453(n+1)*A061776(n)]` -/
def P14398984539033375134.Spec : Prop :=
  ∀ n, P14398984539033375134.a n = A247905 n

end A247905

/-! ## A247905.P10582865993034511219

`∑[A014963(A001316(n))*A061776(n)]`
-/

namespace A247905.P10582865993034511219
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (A001316 n).toNat * A061776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247905.P10582865993034511219

namespace A247905

/-- `∑[A014963(A001316(n))*A061776(n)]` -/
def P10582865993034511219.Spec : Prop :=
  ∀ n, P10582865993034511219.a n = A247905 n

end A247905

/-! ## A247905.P14507256680069375568

`∑[A020639(A008458(n))*A061776(n)]`
-/

namespace A247905.P14507256680069375568
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008458 n).toNat * A061776 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247905.P14507256680069375568

namespace A247905

/-- `∑[A020639(A008458(n))*A061776(n)]` -/
def P14507256680069375568.Spec : Prop :=
  ∀ n, P14507256680069375568.a n = A247905 n

end A247905

/-! ## A247905.P18417920250476465377

`A247619(n)+A247903(n)-A061777(n)`
-/

namespace A247905.P18417920250476465377
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247619 n + (A247903 n - A061777 n)

end

end A247905.P18417920250476465377

namespace A247905

/-- `A247619(n)+A247903(n)-A061777(n)` -/
def P18417920250476465377.Spec : Prop :=
  ∀ n, P18417920250476465377.a n = A247905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18417920250476465377.correct : P18417920250476465377.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247905] [A247905.P18417920250476465377.a, A247905.P5380540676079125116.a] [A061777, A061777.P5924743191704226321.a, A247619, A247619.P7380383791181226722.a, A247903, A247903.P6717913669892192534.a, A027383, A027383.P10469167402787846246.a]

end A247905

/-! ## A247905.P11767393067587615782

`2*A247619(n)-A247903(n)`
-/

namespace A247905.P11767393067587615782
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A247619 n - A247903 n

end

end A247905.P11767393067587615782

namespace A247905

/-- `2*A247619(n)-A247903(n)` -/
def P11767393067587615782.Spec : Prop :=
  ∀ n, P11767393067587615782.a n = A247905 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11767393067587615782.correct : P11767393067587615782.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247905] [A247905.P11767393067587615782.a, A247905.P5380540676079125116.a] [A247619, A247619.P7380383791181226722.a, A247903, A247903.P6717913669892192534.a, A027383, A027383.P10469167402787846246.a]

end A247905

/-!
# A247907: Expansion of (1 + x) / ((1 - x^4) * (1 - x - x^5)) in powers of x.

The programs for A247907, the canonical program `A247907.P5769273545584373281` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247907 has offset 0).

The definition of A247907 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x-x^4+x^9))` (program `A247907.P5769273545584373281`, by `A247907.P5769273545584373281.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247907.P5922029334003601519

`ogf(1/(1-2x+2x^2-2x^3+x^4-x^5+x^6-x^7+x^8))`
-/

namespace A247907.P5922029334003601519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -2, 2, -2, 1, -1, 1, -1, 1] n

end

end A247907.P5922029334003601519

namespace A247907

/-- `ogf(1/(1-2x+2x^2-2x^3+x^4-x^5+x^6-x^7+x^8))` -/
def P5922029334003601519.Spec : Prop :=
  ∀ n, P5922029334003601519.a n = A247907 n

/-- Found by the tactic `common_recurrence`. -/
theorem P5922029334003601519.correct : P5922029334003601519.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247907, Nat.add_sub_cancel, A247907.P5922029334003601519.a, A247907.P5769273545584373281.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] [1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -2, 2, -2, 1, -1, 1, -1, 1] [1, 1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247907

/-! ## A247907.P5769273545584373281

`ogf((1+x)/(1-x-x^4+x^9))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247907

/-- `ogf((1+x)/(1-x-x^4+x^9))` -/
def P5769273545584373281.Spec : Prop :=
  ∀ n, P5769273545584373281.a n = A247907 n

theorem P5769273545584373281.correct : P5769273545584373281.Spec := by
  intro n
  simp only [A247907]

end A247907

/-! ## A247907.P10131411900898785144

`∑[∑[A017899(n)]-a(n-2)]` with `a(0)=1, a(1)=1`
-/

namespace A247907.P10131411900898785144
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017899 n

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n f1 =>
  ∑ j ∈ Finset.range (n + 1), f2 j - f1 (n - 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247907.P10131411900898785144

namespace A247907

/-- `∑[∑[A017899(n)]-a(n-2)]` -/
def P10131411900898785144.Spec : Prop :=
  ∀ n, P10131411900898785144.a n = A247907 n

end A247907

/-! ## A247907.P4578400077942351771

`2*A233522(n)-A017830(n)`
-/

namespace A247907.P4578400077942351771
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A233522 n - A017830 n

end

end A247907.P4578400077942351771

namespace A247907

/-- `2*A233522(n)-A017830(n)` -/
def P4578400077942351771.Spec : Prop :=
  ∀ n, P4578400077942351771.a n = A247907 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4578400077942351771.correct : P4578400077942351771.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247907, Nat.add_sub_cancel, A247907.P4578400077942351771.a, A247907.P5769273545584373281.a, A017830, A017830.P14796567076091573829.a, A233522, A233522.P8961407996369992403.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] [1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] [1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, 0, 0, 0, -1, -1, -1, -1, -1] [1, -1] [1, -1, 0, 0, -1, 0, 0, 0, 0, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247907

/-! ## A247907.P9119935999155089406

`∑[A003520(n+1)-Δ[A193771(n)]]`
-/

namespace A247907.P9119935999155089406
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193771 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003520 (n + 1) - (f2 (n + 1) - f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247907.P9119935999155089406

namespace A247907

/-- `∑[A003520(n+1)-Δ[A193771(n)]]` -/
def P9119935999155089406.Spec : Prop :=
  ∀ n, P9119935999155089406.a n = A247907 n

end A247907

/-! ## A247907.P17882076702834936754

`∑[A003520(n+1)-A017818(n+1)]`
-/

namespace A247907.P17882076702834936754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003520 (n + 1) - A017818 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247907.P17882076702834936754

namespace A247907

/-- `∑[A003520(n+1)-A017818(n+1)]` -/
def P17882076702834936754.Spec : Prop :=
  ∀ n, P17882076702834936754.a n = A247907 n

end A247907

/-! ## A247907.P9574018449329425048

`A003520(n)+A193771(n)-A017818(n)`
-/

namespace A247907.P9574018449329425048
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003520 n + (A193771 n - A017818 n)

end

end A247907.P9574018449329425048

namespace A247907

/-- `A003520(n)+A193771(n)-A017818(n)` -/
def P9574018449329425048.Spec : Prop :=
  ∀ n, P9574018449329425048.a n = A247907 n

end A247907

/-!
# A247908: Least number k such that e - 2*k/u(2*k) < 1/n^n, where u is defined as in Comments.

The programs for A247908, there is no canonical definition to state claims against.
-/

/-! ## A247908.P18279169128402941862

`floor(A247914(1+n)/2)+1`
-/

namespace A247908.P18279169128402941862
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A247914 (1 + n) : ℚ) / 2⌋ + 1

end

end A247908.P18279169128402941862

/-! ## A247908.P12550248542561764768

`comp[comp[A247909(n+1)]+n]-n`
-/

namespace A247908.P12550248542561764768
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247909 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ (x : ℤ)) n + n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)

end

end A247908.P12550248542561764768

/-! ## A247908.P14493254114592021164

`A008619(A247914(1+n))`
-/

namespace A247908.P14493254114592021164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A247914 (1 + n)).toNat

end

end A247908.P14493254114592021164

/-! ## A247908.P6747178536017657818

`A065033(A247914(n+1)+1)`
-/

namespace A247908.P6747178536017657818
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A247914 (n + 1) + 1).toNat

end

end A247908.P6747178536017657818

/-! ## A247908.P5195891155151991791

`A110654(A247914(n+1)+1)`
-/

namespace A247908.P5195891155151991791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A247914 (n + 1) + 1).toNat

end

end A247908.P5195891155151991791

/-! ## A247908.P6521682665898728710

`A004526(A247914(n+1)+2)`
-/

namespace A247908.P6521682665898728710
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A247914 (n + 1) + 2).toNat

end

end A247908.P6521682665898728710

/-! ## A247908.P2713851657860208670

`A247914(n+1)+1-A247911(n+1)`
-/

namespace A247908.P2713851657860208670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1) + (1 - A247911 (n + 1))

end

end A247908.P2713851657860208670

/-! ## A247908.P11920288862092635581

`fp[A247910(n+1)]+1`
-/

namespace A247908.P11920288862092635581
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A247908.P11920288862092635581

/-!
# A247909: Numbers k such that A247908(k+1) = A247908(k).

The programs for A247909, there is no canonical definition to state claims against.
-/

/-! ## A247909.P9118833479167926411

`A247915(2*(1+n))`
-/

namespace A247909.P9118833479167926411
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (2 * (1 + n))

end

end A247909.P9118833479167926411

/-! ## A247909.P5679005363776734811

`record[A247915(xor(1, n)+1)]`
-/

namespace A247909.P5679005363776734811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (Nat.xor 1 n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247909.P5679005363776734811

/-! ## A247909.P2416784610675442299

`record[A247915(2*A110654(or(2, n)))]`
-/

namespace A247909.P2416784610675442299
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (2 * A110654 (Nat.lor 2 n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247909.P2416784610675442299

/-! ## A247909.P3256279129022287705

`record[A247915(or(2, n)-A110654(n))]`
-/

namespace A247909.P3256279129022287705
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 ((Nat.lor 2 n : ℤ) - A110654 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247909.P3256279129022287705

/-! ## A247909.P7587007936489024399

`∑[runs[A247908(n+1)-n]]`
-/

namespace A247909.P7587007936489024399
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (n + 1) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247909.P7587007936489024399

/-! ## A247909.P9836557509588401927

`A247908(a(n-1)+3)+n` with `a(0)=3`
-/

namespace A247909.P9836557509588401927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [3] fun n a =>
  A247908 (a (n - 1) + 3).toNat + (n : ℤ)

end

end A247909.P9836557509588401927

/-! ## A247909.P1177639099596830668

`A247908(A247912(n+1)+2)+n`
-/

namespace A247909.P1177639099596830668
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (A247912 (n + 1) + 2).toNat + (n : ℤ)

end

end A247909.P1177639099596830668

/-! ## A247909.P11588979490485587378

`∩[A247913(n+1), A247915(n+1)]`
-/

namespace A247909.P11588979490485587378
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247913 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247909.P11588979490485587378

/-! ## A247909.P8118361841810594046

`∩[A247910(n+1)+1, comp[A247910(n+1)]]`
-/

namespace A247909.P8118361841810594046
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1) + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A247909.P8118361841810594046

/-!
# A247910: Numbers k such that A247908(k+1) = A247908(k) + 1.

The programs for A247910, there is no canonical definition to state claims against.
-/

/-! ## A247910.P16027154457916944272

`∑[runs[A247908(1+n)]]`
-/

namespace A247910.P16027154457916944272
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (1 + n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247910.P16027154457916944272

/-! ## A247910.P4250527468180207205

`fp[A247908(n+1)-1]`
-/

namespace A247910.P4250527468180207205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (n + 1) - 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A247910.P4250527468180207205

/-! ## A247910.P7654789358252637288

`comp[A247909(1+n)-1]+1`
-/

namespace A247910.P7654789358252637288
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247909 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A247910.P7654789358252637288

/-! ## A247910.P13548144891887839783

`comp[A247915(2*(n+1))-1]+1`
-/

namespace A247910.P13548144891887839783
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (2 * (n + 1)) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A247910.P13548144891887839783

/-! ## A247910.P1896825908071634335

`comp[floor(A247914(n+1)/2+n)]-n`
-/

namespace A247910.P1896825908071634335
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A247914 (n + 1) : ℚ) / 2 + (n : ℚ)⌋

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n : ℤ) - (n : ℤ)

end

end A247910.P1896825908071634335

/-! ## A247910.P1430264793173505869

`∑[runs[A008619(A247914(1+n))]]`
-/

namespace A247910.P1430264793173505869
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A247914 (1 + n)).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247910.P1430264793173505869

/-! ## A247910.P14431149899875836461

`record[(n+1)^(A247908(n+2)-A247908(n+1))]`
-/

namespace A247910.P14431149899875836461
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A247908 (n + 2) - A247908 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247910.P14431149899875836461

/-! ## A247910.P2411241739109453185

`A247913(n+1)+n+1-A247908(A247913(n+1))`
-/

namespace A247910.P2411241739109453185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247913 (n + 1) + ((n + 1 : ℤ) - A247908 (A247913 (n + 1)).toNat)

end

end A247910.P2411241739109453185

/-! ## A247910.P517643451882387519

`∪[A247912(n+1), A247916(n+1)]`
-/

namespace A247910.P517643451882387519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247912 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247916 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247910.P517643451882387519

/-! ## A247910.P4846382466340300209

`comp[n%2*A247915(n+1)]`
-/

namespace A247910.P4846382466340300209
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n % 2 : ℕ) : ℤ) * A247915 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A247910.P4846382466340300209

/-! ## A247910.P327249885104718434

`comp[A059841(n)*A247915(n+2)]`
-/

namespace A247910.P327249885104718434
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A247915 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A247910.P327249885104718434

/-!
# A247911: Least number k such that (2*k+1)/u(2*k+1) - e < 1/n^n, where u is defined as in Comments.

The programs for A247911, there is no canonical definition to state claims against.
-/

/-! ## A247911.P12587547839231710844

`ceil(A247914(1+n)/2)`
-/

namespace A247911.P12587547839231710844
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A247914 (1 + n) : ℚ) / 2⌉

end

end A247911.P12587547839231710844

/-! ## A247911.P10058200611221624687

`∑[char[comp[A247912(1+n)]]]`
-/

namespace A247911.P10058200611221624687
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247912 (1 + n)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247911.P10058200611221624687

/-! ## A247911.P9584864820696344262

`A065033(A247914(1+n))`
-/

namespace A247911.P9584864820696344262
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065033 (A247914 (1 + n)).toNat

end

end A247911.P9584864820696344262

/-! ## A247911.P2917044355565661482

`A004526(A247914(1+n)+1)`
-/

namespace A247911.P2917044355565661482
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A247914 (1 + n) + 1).toNat

end

end A247911.P2917044355565661482

/-! ## A247911.P7234306492140273242

`A008619(A247914(n+1)-1)`
-/

namespace A247911.P7234306492140273242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A247914 (n + 1) - 1).toNat

end

end A247911.P7234306492140273242

/-! ## A247911.P6361592121065190087

`A140106(A247914(n+1)+1)+1`
-/

namespace A247911.P6361592121065190087
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140106 (A247914 (n + 1) + 1).toNat + 1

end

end A247911.P6361592121065190087

/-! ## A247911.P15853913529858261146

`A247908(A247914(n+1)%2+n)`
-/

namespace A247911.P15853913529858261146
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (Int.tmod (A247914 (n + 1)) 2 + (n : ℤ)).toNat

end

end A247911.P15853913529858261146

/-! ## A247911.P9128552923179584687

`A247914(n+1)+1-A247908(n+1)`
-/

namespace A247911.P9128552923179584687
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1) + (1 - A247908 (n + 1))

end

end A247911.P9128552923179584687

/-! ## A247911.P15553268581081467137

`∑[char[A247913(n+1)]]+1`
-/

namespace A247911.P15553268581081467137
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247913 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247911.P15553268581081467137

/-! ## A247911.P10571417902544409403

`fp[A247913(n+1)]+1`
-/

namespace A247911.P10571417902544409403
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247913 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 + 1

end

end A247911.P10571417902544409403

/-!
# A247912: Numbers k such that A247911(k+1) = A247911(k).

The programs for A247912, there is no canonical definition to state claims against.
-/

/-! ## A247912.P9335986130719411084

`A247915(Δ[n²])`
-/

namespace A247912.P9335986130719411084
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A247912.P9335986130719411084

/-! ## A247912.P5527710374026922402

`record[A059841(n)*A247915(n+1)]`
-/

namespace A247912.P5527710374026922402
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A247915 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247912.P5527710374026922402

/-! ## A247912.P4960650659411450282

`record[A247915(n+1)/A010873(2*n+1)]`
-/

namespace A247912.P4960650659411450282
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247915 (n + 1) : ℚ) / (A010873 (2 * n + 1) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247912.P4960650659411450282

/-! ## A247912.P12582877528136225314

`∑[runs[A247911(n+1)-n]]`
-/

namespace A247912.P12582877528136225314
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (n + 1) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247912.P12582877528136225314

/-! ## A247912.P4927009728720651813

`A247911(a(n-1)+3)+n` with `a(0)=2`
-/

namespace A247912.P4927009728720651813
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [2] fun n a =>
  A247911 (a (n - 1) + 3).toNat + (n : ℤ)

end

end A247912.P4927009728720651813

/-! ## A247912.P1976059712163160366

`A247911(A247909(n+1)-1)+n`
-/

namespace A247912.P1976059712163160366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (A247909 (n + 1) - 1).toNat + (n : ℤ)

end

end A247912.P1976059712163160366

/-! ## A247912.P5498368645942577213

`∩[A247910(n+1), A247915(n+1)]`
-/

namespace A247912.P5498368645942577213
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247912.P5498368645942577213

/-! ## A247912.P17917630331041119067

`A247910(A247911(A247909(n+1)-1))`
-/

namespace A247912.P17917630331041119067
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (A247911 (A247909 (n + 1) - 1).toNat).toNat

end

end A247912.P17917630331041119067

/-!
# A247913: Numbers k such that A247911(k+1) = A247911(k) + 1.

The programs for A247913, there is no canonical definition to state claims against.
-/

/-! ## A247913.P1105386480359498109

`∑[runs[A247911(n+1)]]`
-/

namespace A247913.P1105386480359498109
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247913.P1105386480359498109

/-! ## A247913.P15384210312703068053

`comp[A247912(1+n)-1]+1`
-/

namespace A247913.P15384210312703068053
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247912 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A247913.P15384210312703068053

/-! ## A247913.P13484132042097108436

`comp[A247915(2*n+1)-1]+1`
-/

namespace A247913.P13484132042097108436
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247915 (2 * n + 1) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A247913.P13484132042097108436

/-! ## A247913.P3299720539165505223

`∑[runs[A008619(A247914(n+1)+1)]]`
-/

namespace A247913.P3299720539165505223
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A247914 (n + 1) + 1).toNat

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247913.P3299720539165505223

/-! ## A247913.P2109293208641375164

`record[(n+1)^(A247911(n+2)-A247911(n+1))]`
-/

namespace A247913.P2109293208641375164
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℚ) ^ (A247911 (n + 2) - A247911 (n + 1) : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247913.P2109293208641375164

/-! ## A247913.P8150245634937993624

`lt[A247911(A000038(n)+n), A247911(n+1)]`
-/

namespace A247913.P8150245634937993624
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (A000038 n + (n : ℤ)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247911 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A247913.P8150245634937993624

/-! ## A247913.P11303192874086079904

`A247910(n+1)+val(n+1, A247911(A247910(n+1)+1))`
-/

namespace A247913.P11303192874086079904
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1) + (SequenceMachineLib.valuation (n + 1) (A247911 (A247910 (n + 1) + 1).toNat).toNat : ℤ)

end

end A247913.P11303192874086079904

/-! ## A247913.P431454457780496736

`∪[A247909(n+1), A247916(n+1)]`
-/

namespace A247913.P431454457780496736
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247909 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247916 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247913.P431454457780496736

/-! ## A247913.P13283229236121614035

`comp[A059841(n)*A247915(n+1)]`
-/

namespace A247913.P13283229236121614035
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 n * A247915 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A247913.P13283229236121614035

/-!
# A247914: Least number k such that |(k+1)/u(k+1) - e| < 1/n^n, where u is defined as in Comments.

The programs for A247914, there is no canonical definition to state claims against.
-/

/-! ## A247914.P12426054008091689881

`A247908(n+1)+A247911(n+1)-1`
-/

namespace A247914.P12426054008091689881
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (n + 1) + (A247911 (n + 1) - 1)

end

end A247914.P12426054008091689881

/-! ## A247914.P15722832520245397210

`A247908(n+1)+A023443(A247911(n+1))`
-/

namespace A247914.P15722832520245397210
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (n + 1) + A023443 (A247911 (n + 1)).toNat

end

end A247914.P15722832520245397210

/-! ## A247914.P12284511233694387366

`∑[char[A247916(n+1)]+1]`
-/

namespace A247914.P12284511233694387366
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247916 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (if ∃ j, f2 j = (n : ℤ) then 1 else 0) + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247914.P12284511233694387366

/-! ## A247914.P14783151396665184936

`A259361(A247911(n+1)²)+A247908(n+1)`
-/

namespace A247914.P14783151396665184936
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A247911 (n + 1) ^ 2).toNat + A247908 (n + 1)

end

end A247914.P14783151396665184936

/-! ## A247914.P16762697989534259542

`A259361(A247908(n+1)*A247911(n+1))+A247911(n+1)`
-/

namespace A247914.P16762697989534259542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259361 (A247908 (n + 1) * A247911 (n + 1)).toNat + A247911 (n + 1)

end

end A247914.P16762697989534259542

/-! ## A247914.P13453463480331886861

`A247908(n+1)+A002265(A233473(n))`
-/

namespace A247914.P13453463480331886861
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247908 (n + 1) + A002265 (A233473 n).toNat

end

end A247914.P13453463480331886861

/-!
# A247915: Numbers k such that A247914(k+1) = A247914(k) + 1.

The programs for A247915, there is no canonical definition to state claims against.
-/

/-! ## A247915.P17335639675778379411

`∪[A247909(n+1), A247912(n+1)]`
-/

namespace A247915.P17335639675778379411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247909 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247912 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247915.P17335639675778379411

/-! ## A247915.P16959789723003745571

`eq[1, Δ[A247914(n+1)]]+1`
-/

namespace A247915.P16959789723003745571
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A247915.P16959789723003745571

/-! ## A247915.P1759987372843671982

`eq[1, Δ[A247914(A028310(n))]]`
-/

namespace A247915.P1759987372843671982
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247915.P1759987372843671982

/-! ## A247915.P5423875038615244511

`A020725(eq[1, Δ[A247914(n+1)]])`
-/

namespace A247915.P5423875038615244511
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020725 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n)

end

end A247915.P5423875038615244511

/-! ## A247915.P1107737103619345958

`eq[1, A247914(n+1)-A247914(A028310(n))]`
-/

namespace A247915.P1107737103619345958
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1) - A247914 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247915.P1107737103619345958

/-! ## A247915.P2828198174122415081

`eq[1, A247914(n+1)-A247914(A233583(n+1))]`
-/

namespace A247915.P2828198174122415081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1) - A247914 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247915.P2828198174122415081

/-! ## A247915.P11653353561671200074

`eq[1, Δ[A247914(A233583(n+1))]]`
-/

namespace A247915.P11653353561671200074
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (A233583 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247915.P11653353561671200074

/-! ## A247915.P3260910475575465863

`∪[A247909(n+1), A247911(a(n-1)+3)+n]` with `a(0)=2`
-/

namespace A247915.P3260910475575465863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247909 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f2 =>
  A247911 (f2 (n - 1) + 3).toNat + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247915.P3260910475575465863

/-! ## A247915.P17540313295321659995

`comp[A247916(1+n)-1]+1`
-/

namespace A247915.P17540313295321659995
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247916 (1 + n) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A247915.P17540313295321659995

/-!
# A247916: Numbers k such that A247914(k+1) = A247914(k) + 1.

The programs for A247916, there is no canonical definition to state claims against.
-/

/-! ## A247916.P18227359883231439422

`∑[runs[A247914(1+n)-n]]`
-/

namespace A247916.P18227359883231439422
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (1 + n) - (n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) (n + 1) - SequenceMachineLib.nth (fun j => j = 0 ∨ f2 j ≠ f2 (j - 1)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247916.P18227359883231439422

/-! ## A247916.P2112740210280900092

`eq[2, Δ[A247914(A028310(n))]]`
-/

namespace A247916.P2112740210280900092
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (A028310 n).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247916.P2112740210280900092

/-! ## A247916.P18089105083008247555

`∩[A247910(n+1), A247913(n+1)]`
-/

namespace A247916.P18089105083008247555
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247913 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247916.P18089105083008247555

/-! ## A247916.P9902290784188326421

`∩[A247910(n+1), comp[A247912(n+1)]]`
-/

namespace A247916.P9902290784188326421
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247910 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247912 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f3 j ≠ (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = x) n

end

end A247916.P9902290784188326421

/-! ## A247916.P11014945086095147503

`eq[2, A247914(n+1)-A247914(A028310(n))]`
-/

namespace A247916.P11014945086095147503
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247914 (n + 1) - A247914 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247916.P11014945086095147503

/-!
# A247917: Expansion of 1 / (1 + x - x^3) in powers of x.

The programs for A247917, the canonical program `A247917.P12149414272013412902` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247917 has offset 0).

The definition of A247917 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+x-x^3))` (program `A247917.P12149414272013412902`, by `A247917.P12149414272013412902.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247917.P12149414272013412902

`ogf(1/(1+x-x^3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247917

/-- `ogf(1/(1+x-x^3))` -/
def P12149414272013412902.Spec : Prop :=
  ∀ n, P12149414272013412902.a n = A247917 n

theorem P12149414272013412902.correct : P12149414272013412902.Spec := by
  intro n
  simp only [A247917]

end A247917

/-! ## A247917.P1744514780733922971

`A176971(n+3)`
-/

namespace A247917.P1744514780733922971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176971 (n + 3)

end

end A247917.P1744514780733922971

namespace A247917

/-- `A176971(n+3)` -/
def P1744514780733922971.Spec : Prop :=
  ∀ n, P1744514780733922971.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1744514780733922971.correct : P1744514780733922971.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P1744514780733922971.a, A247917.P12149414272013412902.a, A176971, A176971.P7047627818100232272.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P1048329276801402457

`-A104769(n+1)`
-/

namespace A247917.P1048329276801402457
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -A104769 (n + 1)

end

end A247917.P1048329276801402457

namespace A247917

/-- `-A104769(n+1)` -/
def P1048329276801402457.Spec : Prop :=
  ∀ n, P1048329276801402457.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1048329276801402457.correct : P1048329276801402457.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P1048329276801402457.a, A247917.P12149414272013412902.a, A104769, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P16522782284054465709

`(-1)^n*A050935(n+3)`
-/

namespace A247917.P16522782284054465709
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * A050935 (n + 3)

end

end A247917.P16522782284054465709

namespace A247917

/-- `(-1)^n*A050935(n+3)` -/
def P16522782284054465709.Spec : Prop :=
  ∀ n, P16522782284054465709.a n = A247917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16522782284054465709.correct : P16522782284054465709.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247917] [A247917.P16522782284054465709.a, A247917.P12149414272013412902.a] [A050935, A050935.P3233222883992199911.a]

end A247917

/-! ## A247917.P11671612940125030946

`a(n-3)-a(n-1)` with `a(0)=1, a(1)=-1, a(2)=1`
-/

namespace A247917.P11671612940125030946
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 1] fun n a =>
  a (n - 3) - a (n - 1)

end

end A247917.P11671612940125030946

namespace A247917

/-- `a(n-3)-a(n-1)` -/
def P11671612940125030946.Spec : Prop :=
  ∀ n, P11671612940125030946.a n = A247917 n

/-- Found by the tactic `generating_function`. -/
theorem P11671612940125030946.correct : P11671612940125030946.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P11671612940125030946.a, A247917.P12149414272013412902.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A247917

/-! ## A247917.P16329016844925765908

`∑[A104769(n+5)]`
-/

namespace A247917.P16329016844925765908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 (n + 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247917.P16329016844925765908

namespace A247917

/-- `∑[A104769(n+5)]` -/
def P16329016844925765908.Spec : Prop :=
  ∀ n, P16329016844925765908.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P16329016844925765908.correct : P16329016844925765908.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P16329016844925765908.f1, A247917.P16329016844925765908.a, A247917.P12149414272013412902.a, A104769, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 4 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1] [1, 1, 0, -1] [1, -1] [1, 0, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, Finset.sum_range_succ]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P12255496053277708817

`1-A077905(n+4)`
-/

namespace A247917.P12255496053277708817
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A077905 (n + 4)

end

end A247917.P12255496053277708817

namespace A247917

/-- `1-A077905(n+4)` -/
def P12255496053277708817.Spec : Prop :=
  ∀ n, P12255496053277708817.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12255496053277708817.correct : P12255496053277708817.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P12255496053277708817.a, A247917.P12149414272013412902.a, A077905, A077905.P8208939492686418724.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 7 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 7) [1] [1, 1, 0, -1] [1, 0, -1, -1, 1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega, show m + 7 - 7 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, 0, -1, -1, 1] [1, 1, 0, -1] [1, 1, -1, -3, 0, 2, 1, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P941032898284878478

`Δ[A077905(abs(1-n))]`
-/

namespace A247917.P941032898284878478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A077905 |1 - (n : ℤ)|.toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247917.P941032898284878478

namespace A247917

/-- `Δ[A077905(abs(1-n))]` -/
def P941032898284878478.Spec : Prop :=
  ∀ n, P941032898284878478.a n = A247917 n

end A247917

/-! ## A247917.P16828558006077076786

`A176971(n)-a(n-1)` with `a(0)=1`
-/

namespace A247917.P16828558006077076786
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A176971 n - a (n - 1)

end

end A247917.P16828558006077076786

namespace A247917

/-- `A176971(n)-a(n-1)` -/
def P16828558006077076786.Spec : Prop :=
  ∀ n, P16828558006077076786.a n = A247917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16828558006077076786.correct : P16828558006077076786.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247917] [A247917.P16828558006077076786.a, A247917.P12149414272013412902.a] [A176971, A176971.P7047627818100232272.a]

end A247917

/-! ## A247917.P9557104631318143303

`A247919(n+3)+A247919(n)`
-/

namespace A247917.P9557104631318143303
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247919 (n + 3) + A247919 n

end

end A247917.P9557104631318143303

namespace A247917

/-- `A247919(n+3)+A247919(n)` -/
def P9557104631318143303.Spec : Prop :=
  ∀ n, P9557104631318143303.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P9557104631318143303.correct : P9557104631318143303.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P9557104631318143303.a, A247917.P12149414272013412902.a, A247919, A247919.P16282304646640840309.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, 1, 0, -1] [1, 0, 0, 0, 1, -1] [1, 1, 0, -1, 1, 0, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 11) [1] [1, 0, 0, 0, 1, -1] [1, 1, 0, -1] [1, 1, 0, -1, 1, 0, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 11 - 1 = m + 10 by omega, show m + 11 - 2 = m + 9 by omega, show m + 11 - 3 = m + 8 by omega, show m + 11 - 4 = m + 7 by omega, show m + 11 - 5 = m + 6 by omega, show m + 11 - 6 = m + 5 by omega, show m + 11 - 7 = m + 4 by omega, show m + 11 - 8 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [1] [1, 0, 0, 0, 1, -1] [1, 1, 0, -1] [1, 1, 0, -1, 1, 0, -1, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P3505161142146077118

`A104769(n+5)-A104769(n)`
-/

namespace A247917.P3505161142146077118
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 (n + 5) - A104769 n

end

end A247917.P3505161142146077118

namespace A247917

/-- `A104769(n+5)-A104769(n)` -/
def P3505161142146077118.Spec : Prop :=
  ∀ n, P3505161142146077118.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3505161142146077118.correct : P3505161142146077118.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P3505161142146077118.a, A247917.P12149414272013412902.a, A104769, A104769.P13020420248925921246.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P4858340989968420683

`Δ[Δ[A078013(n)]*A033999(n)]`
-/

namespace A247917.P4858340989968420683
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078013 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) - f2 n) * A033999 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247917.P4858340989968420683

namespace A247917

/-- `Δ[Δ[A078013(n)]*A033999(n)]` -/
def P4858340989968420683.Spec : Prop :=
  ∀ n, P4858340989968420683.a n = A247917 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4858340989968420683.correct : P4858340989968420683.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247917] [A247917.P4858340989968420683.f2, A247917.P4858340989968420683.f1, A247917.P4858340989968420683.a, A247917.P12149414272013412902.a] [A033999, A033999.P17703899380244199787.a, A078013, A078013.P13412860991180577886.a]

end A247917

/-! ## A247917.P14171038093342417832

`A050935(n+3)*A156872(2*n)`
-/

namespace A247917.P14171038093342417832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050935 (n + 3) * A156872 (2 * n)

end

end A247917.P14171038093342417832

namespace A247917

/-- `A050935(n+3)*A156872(2*n)` -/
def P14171038093342417832.Spec : Prop :=
  ∀ n, P14171038093342417832.a n = A247917 n

end A247917

/-! ## A247917.P1421288838002175814

`Δ[A104769(n)-A104770(n)]`
-/

namespace A247917.P1421288838002175814
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104769 n - A104770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247917.P1421288838002175814

namespace A247917

/-- `Δ[A104769(n)-A104770(n)]` -/
def P1421288838002175814.Spec : Prop :=
  ∀ n, P1421288838002175814.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1421288838002175814.correct : P1421288838002175814.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P1421288838002175814.f1, A247917.P1421288838002175814.a, A247917.P12149414272013412902.a, A104769, A104769.P13020420248925921246.a, A104770, A104770.P17769809335594638599.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P10563597819835032356

`A104770(n+2)+A104769(n+3)`
-/

namespace A247917.P10563597819835032356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104770 (n + 2) + A104769 (n + 3)

end

end A247917.P10563597819835032356

namespace A247917

/-- `A104770(n+2)+A104769(n+3)` -/
def P10563597819835032356.Spec : Prop :=
  ∀ n, P10563597819835032356.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P10563597819835032356.correct : P10563597819835032356.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P10563597819835032356.a, A247917.P12149414272013412902.a, A104769, A104769.P13020420248925921246.a, A104770, A104770.P17769809335594638599.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 6) [0, -1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P13862818477272457327

`Δ[A104771(n)-2*A104770(n)]`
-/

namespace A247917.P13862818477272457327
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104771 n - 2 * A104770 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247917.P13862818477272457327

namespace A247917

/-- `Δ[A104771(n)-2*A104770(n)]` -/
def P13862818477272457327.Spec : Prop :=
  ∀ n, P13862818477272457327.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P13862818477272457327.correct : P13862818477272457327.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P13862818477272457327.f1, A247917.P13862818477272457327.a, A247917.P12149414272013412902.a, A104770, A104770.P17769809335594638599.a, A104771, A104771.P7213436736650707971.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P1390087819623516252

`A104770(n+1)-A104771(n+1)`
-/

namespace A247917.P1390087819623516252
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104770 (n + 1) - A104771 (n + 1)

end

end A247917.P1390087819623516252

namespace A247917

/-- `A104770(n+1)-A104771(n+1)` -/
def P1390087819623516252.Spec : Prop :=
  ∀ n, P1390087819623516252.a n = A247917 n

/-- Found by the tactic `common_recurrence`. -/
theorem P1390087819623516252.correct : P1390087819623516252.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247917, Nat.add_sub_cancel, A247917.P1390087819623516252.a, A247917.P12149414272013412902.a, A104770, A104770.P17769809335594638599.a, A104771, A104771.P7213436736650707971.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 3 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 3) [1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, -1, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 4) [1, 0, 1] [1, 1, 0, -1] [1] [1, 1, 0, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247917

/-! ## A247917.P1945503285221407532

`∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A005251(#)]`
-/

namespace A247917.P1945503285221407532
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1), (-1 : ℚ) ^ ((n + 1 : ℤ) - (k : ℤ) : ℤ) * (Nat.choose (n + 1) k : ℚ) * (A005251 k : ℚ)

end

end A247917.P1945503285221407532

namespace A247917

/-- `∑{#}[n+1, (-1)^(n+1-#)*C(n+1, #)*A005251(#)]` -/
def P1945503285221407532.Spec : Prop :=
  ∀ n, P1945503285221407532.a n = (A247917 n : ℚ)

end A247917

/-!
# A247918: Expansion of (1 + x) / ((1 - x^4) * (1 + x^4 - x^5)) in powers of x.

The programs for A247918, the canonical program `A247918.P17141036969238108405` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247918 has offset 0).

The definition of A247918 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1+x)/(1-x^5-x^8+x^9))` (program `A247918.P17141036969238108405`, by `A247918.P17141036969238108405.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247918.P3007014346975503339

`ogf(1/(1-x+x^2-x^3+x^4-2x^5+2x^6-2x^7+x^8))`
-/

namespace A247918.P3007014346975503339
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1] [1, -1, 1, -1, 1, -2, 2, -2, 1] n

end

end A247918.P3007014346975503339

namespace A247918

/-- `ogf(1/(1-x+x^2-x^3+x^4-2x^5+2x^6-2x^7+x^8))` -/
def P3007014346975503339.Spec : Prop :=
  ∀ n, P3007014346975503339.a n = A247918 n

/-- Found by the tactic `common_recurrence`. -/
theorem P3007014346975503339.correct : P3007014346975503339.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247918, Nat.add_sub_cancel, A247918.P3007014346975503339.a, A247918.P17141036969238108405.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 9 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1, 1] [1, 0, 0, 0, 0, -1, 0, 0, -1, 1] [1] [1, 0, 0, 0, 0, -1, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 9) [1] [1, -1, 1, -1, 1, -2, 2, -2, 1] [1, 1] [1, 0, 0, 0, 0, -1, 0, 0, -1, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247918

/-! ## A247918.P17141036969238108405

`ogf((1+x)/(1-x^5-x^8+x^9))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247918

/-- `ogf((1+x)/(1-x^5-x^8+x^9))` -/
def P17141036969238108405.Spec : Prop :=
  ∀ n, P17141036969238108405.a n = A247918 n

theorem P17141036969238108405.correct : P17141036969238108405.Spec := by
  intro n
  simp only [A247918]

end A247918

/-! ## A247918.P958938976408860390

`A257543(abs(1-n))+A257543(n)`
-/

namespace A247918.P958938976408860390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257543 |1 - (n : ℤ)|.toNat + A257543 n

end

end A247918.P958938976408860390

namespace A247918

/-- `A257543(abs(1-n))+A257543(n)` -/
def P958938976408860390.Spec : Prop :=
  ∀ n, P958938976408860390.a n = A247918 n

end A247918

/-! ## A247918.P3809647806476035645

`-∑[A257543(abs(2-n))-A257543(n)]`
-/

namespace A247918.P3809647806476035645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257543 |2 - (n : ℤ)|.toNat - A257543 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A247918.P3809647806476035645

namespace A247918

/-- `-∑[A257543(abs(2-n))-A257543(n)]` -/
def P3809647806476035645.Spec : Prop :=
  ∀ n, P3809647806476035645.a n = A247918 n

end A247918

/-! ## A247918.P1214943275365764494

`A088435(n+1)-A088423(A088405(2*n+5))`
-/

namespace A247918.P1214943275365764494
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A088435 (n + 1) - A088423 (A088405 (2 * n + 5)).toNat

end

end A247918.P1214943275365764494

namespace A247918

/-- `A088435(n+1)-A088423(A088405(2*n+5))` -/
def P1214943275365764494.Spec : Prop :=
  ∀ n, P1214943275365764494.a n = A247918 n

end A247918

/-!
# A247919: Expansion of 1 / (1 + x^4 - x^5) in powers of x.

The programs for A247919, the canonical program `A247919.P16282304646640840309` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247919 has offset 0).

The definition of A247919 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+x^4-x^5))` (program `A247919.P16282304646640840309`, by `A247919.P16282304646640840309.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247919.P16282304646640840309

`ogf(1/(1+x^4-x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247919

/-- `ogf(1/(1+x^4-x^5))` -/
def P16282304646640840309.Spec : Prop :=
  ∀ n, P16282304646640840309.a n = A247919 n

theorem P16282304646640840309.correct : P16282304646640840309.Spec := by
  intro n
  simp only [A247919]

end A247919

/-! ## A247919.P7184146547753263783

`a(n-5)-a(n-4)` with `a(0)=1, a(1)=0, a(2)=0, a(3)=0, a(4)=-1`
-/

namespace A247919.P7184146547753263783
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0, 0, -1] fun n a =>
  a (n - 5) - a (n - 4)

end

end A247919.P7184146547753263783

namespace A247919

/-- `a(n-5)-a(n-4)` -/
def P7184146547753263783.Spec : Prop :=
  ∀ n, P7184146547753263783.a n = A247919 n

/-- Found by the tactic `generating_function`. -/
theorem P7184146547753263783.correct : P7184146547753263783.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247919, Nat.add_sub_cancel, A247919.P7184146547753263783.a, A247919.P16282304646640840309.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A247919

/-! ## A247919.P16502956929988682557

`A176971(n)-a(n-3)` with `a(0)=1, a(1)=0, a(2)=0`
-/

namespace A247919.P16502956929988682557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0, 0] fun n a =>
  A176971 n - a (n - 3)

end

end A247919.P16502956929988682557

namespace A247919

/-- `A176971(n)-a(n-3)` -/
def P16502956929988682557.Spec : Prop :=
  ∀ n, P16502956929988682557.a n = A247919 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16502956929988682557.correct : P16502956929988682557.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247919] [A247919.P16502956929988682557.a, A247919.P16282304646640840309.a] [A176971, A176971.P7047627818100232272.a]

end A247919

/-! ## A247919.P17628594211368989582

`∑[A257543(n)-A257543(n+4)]`
-/

namespace A247919.P17628594211368989582
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257543 n - A257543 (n + 4)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247919.P17628594211368989582

namespace A247919

/-- `∑[A257543(n)-A257543(n+4)]` -/
def P17628594211368989582.Spec : Prop :=
  ∀ n, P17628594211368989582.a n = A247919 n

end A247919

/-! ## A247919.P3213076849688787494

`Δ[A225181(n)+A046080(A318576(n+1))]`
-/

namespace A247919.P3213076849688787494
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A225181 n + A046080 (A318576 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247919.P3213076849688787494

namespace A247919

/-- `Δ[A225181(n)+A046080(A318576(n+1))]` -/
def P3213076849688787494.Spec : Prop :=
  ∀ n, P3213076849688787494.a n = A247919 n

end A247919

/-!
# A247920: Expansion of 1 / (1 + x + x^2 - x^5) in powers of x.

The programs for A247920, the canonical program `A247920.P1922355456261199187` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247920 has offset 0).

The definition of A247920 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf(1/(1+x+x^2-x^5))` (program `A247920.P1922355456261199187`, by `A247920.P1922355456261199187.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247920.P1922355456261199187

`ogf(1/(1+x+x^2-x^5))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247920

/-- `ogf(1/(1+x+x^2-x^5))` -/
def P1922355456261199187.Spec : Prop :=
  ∀ n, P1922355456261199187.a n = A247920 n

theorem P1922355456261199187.correct : P1922355456261199187.Spec := by
  intro n
  simp only [A247920]

end A247920

/-! ## A247920.P10833726533720043603

`a(n-5)-(a(n-1)+a(n-2))` with `a(0)=1, a(1)=-1, a(2)=0, a(3)=1, a(4)=-1`
-/

namespace A247920.P10833726533720043603
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0, 1, -1] fun n a =>
  a (n - 5) - (a (n - 1) + a (n - 2))

end

end A247920.P10833726533720043603

namespace A247920

/-- `a(n-5)-(a(n-1)+a(n-2))` -/
def P10833726533720043603.Spec : Prop :=
  ∀ n, P10833726533720043603.a n = A247920 n

/-- Found by the tactic `generating_function`. -/
theorem P10833726533720043603.correct : P10833726533720043603.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247920, Nat.add_sub_cancel, A247920.P10833726533720043603.a, A247920.P1922355456261199187.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A247920

/-! ## A247920.P2651986248722794826

`a(n-5)-a(n-1)-a(n-2)` with `a(0)=1, a(1)=-1, a(2)=0, a(3)=1, a(4)=-1`
-/

namespace A247920.P2651986248722794826
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, -1, 0, 1, -1] fun n a =>
  a (n - 5) - a (n - 1) - a (n - 2)

end

end A247920.P2651986248722794826

namespace A247920

/-- `a(n-5)-a(n-1)-a(n-2)` -/
def P2651986248722794826.Spec : Prop :=
  ∀ n, P2651986248722794826.a n = A247920 n

/-- Found by the tactic `generating_function`. -/
theorem P2651986248722794826.correct : P2651986248722794826.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247920, Nat.add_sub_cancel, A247920.P2651986248722794826.a, A247920.P1922355456261199187.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 5 = m by omega, show m < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A247920

/-! ## A247920.P12898034833998208266

`Δ[A247918(n)-A247919(n)]`
-/

namespace A247920.P12898034833998208266
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247918 n - A247919 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A247920.P12898034833998208266

namespace A247920

/-- `Δ[A247918(n)-A247919(n)]` -/
def P12898034833998208266.Spec : Prop :=
  ∀ n, P12898034833998208266.a n = A247920 n

end A247920

/-!
# A247921: Number of length n+4 0..2 arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247921, there is no canonical definition to state claims against.
-/

/-! ## A247921.P5535785296962968572

`A247927(∑[n+2])`
-/

namespace A247921.P5535785296962968572
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A247921.P5535785296962968572

/-! ## A247921.P7874267568070241255

`record[A247927(A000096(A137734(n)))]`
-/

namespace A247921.P7874267568070241255
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A000096 (A137734 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247921.P7874267568070241255

/-! ## A247921.P14673390805875967248

`record[A247927(A000096(A324347(n)))]`
-/

namespace A247921.P14673390805875967248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A000096 (A324347 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247921.P14673390805875967248

/-! ## A247921.P18365461949043063583

`record[A247927(A000096(A058933(n+1)))]`
-/

namespace A247921.P18365461949043063583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A000096 (A058933 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247921.P18365461949043063583

/-! ## A247921.P9276310620798758634

`record[A247927(A000096(A080786(n+1)))]`
-/

namespace A247921.P9276310620798758634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A000096 (A080786 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247921.P9276310620798758634

/-! ## A247921.P568424751572018725

`record[A247927(A000096(A345994(n+1)))]`
-/

namespace A247921.P568424751572018725
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A000096 (A345994 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247921.P568424751572018725

/-!
# A247922: Number of length n+4 0..3 arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247922, there is no canonical definition to state claims against.
-/

/-! ## A247922.P15168246739524567813

`A247927(∑[n+3]+1)`
-/

namespace A247922.P15168246739524567813
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A247922.P15168246739524567813

/-!
# A247923: Number of length n+4 0..4 arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247923, there is no canonical definition to state claims against.
-/

/-! ## A247923.P7068199458584815700

`A247927(A027379(n+2))`
-/

namespace A247923.P7068199458584815700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A027379 (n + 2)).toNat

end

end A247923.P7068199458584815700

/-!
# A247924: Number of length n+4 0..5 arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247924, there is no canonical definition to state claims against.
-/

/-! ## A247924.P10240012001682506531

`A247927(A046691(n+3))`
-/

namespace A247924.P10240012001682506531
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A046691 (n + 3)).toNat

end

end A247924.P10240012001682506531

/-!
# A247925: Number of length n+4 0..6 arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247925, there is no canonical definition to state claims against.
-/

/-! ## A247925.P15791502871385865195

`A247927(A052905(3+n))`
-/

namespace A247925.P15791502871385865195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A052905 (3 + n)).toNat

end

end A247925.P15791502871385865195

/-!
# A247926: Number of length n+4 0..7 arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247926, there is no canonical definition to state claims against.
-/

/-! ## A247926.P18300866485446926126

`A247927(A055999(n+4))`
-/

namespace A247926.P18300866485446926126
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A055999 (n + 4)).toNat

end

end A247926.P18300866485446926126

/-!
# A247928: Number of length 1+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247928, there is no canonical definition to state claims against.
-/

/-! ## A247928.P1817730048769809022

`(n+2)^5-A247405(n+1)`
-/

namespace A247928.P1817730048769809022
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 5 : ℤ) - A247405 (n + 1)

end

end A247928.P1817730048769809022

/-! ## A247928.P5059595570182201991

`A247927(∑[n]+1)`
-/

namespace A247928.P5059595570182201991
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A247928.P5059595570182201991

/-! ## A247928.P5236344896489368878

`record[root(A247927(n+1), A059268(n))]`
-/

namespace A247928.P5236344896489368878
noncomputable section

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (A247927 (n + 1) : ℝ) ^ (1 / (A059268 n : ℝ))

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247928.P5236344896489368878

/-! ## A247928.P11290254171770862015

`record[gcd(A002262(n), A247927(n+1))]`
-/

namespace A247928.P11290254171770862015
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (A002262 n) (A247927 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247928.P11290254171770862015

/-! ## A247928.P7091146711959096446

`record[A247927(n+1)/A340156(n+2)]`
-/

namespace A247928.P7091146711959096446
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247927 (n + 1) : ℚ) / (A340156 (n + 2) : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247928.P7091146711959096446

/-! ## A247928.P2237089173133306009

`record[(2-A080786(n+1))*A247927(n+1)]`
-/

namespace A247928.P2237089173133306009
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 - A080786 (n + 1)) * A247927 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247928.P2237089173133306009

/-!
# A247929: Number of length 2+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247929, there is no canonical definition to state claims against.
-/

/-! ## A247929.P2028650304308748972

`A247927(∑[n+1]+2)`
-/

namespace A247929.P2028650304308748972
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A247929.P2028650304308748972

/-!
# A247930: Number of length 3+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247930, there is no canonical definition to state claims against.
-/

/-! ## A247930.P12234861705293172303

`A247927(∑[n+2]+4)`
-/

namespace A247930.P12234861705293172303
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A247930.P12234861705293172303

/-!
# A247931: Number of length 4+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247931, there is no canonical definition to state claims against.
-/

/-! ## A247931.P13676619307368693116

`A247927(A052905(n)+9)`
-/

namespace A247931.P13676619307368693116
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A052905 n + 9).toNat

end

end A247931.P13676619307368693116

/-!
# A247932: Number of length 5+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247932, there is no canonical definition to state claims against.
-/

/-! ## A247932.P18392259578418240901

`A247927(A167499(n+3))`
-/

namespace A247932.P18392259578418240901
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A167499 (n + 3)).toNat

end

end A247932.P18392259578418240901

/-!
# A247933: Number of length 6+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247933, there is no canonical definition to state claims against.
-/

/-! ## A247933.P3172943601573835581

`A247927(A167499(n+4)+1)`
-/

namespace A247933.P3172943601573835581
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A167499 (n + 4) + 1).toNat

end

end A247933.P3172943601573835581

/-!
# A247934: Number of length 7+4 0..n arrays with some disjoint pairs in every consecutive five terms having the same sum.

The programs for A247934, there is no canonical definition to state claims against.
-/

/-! ## A247934.P9368000259056195360

`A247927(A167499(n+5)+2)`
-/

namespace A247934.P9368000259056195360
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247927 (A167499 (n + 5) + 2).toNat

end

end A247934.P9368000259056195360

/-!
# A247936: Riordan array ((1-2x)/(1-3x), 2x).

The programs for A247936, the canonical program `A247936.P1205865927388379957` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247936 has offset 0).

The definition of A247936 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A247936.P1205865927388379957

`A133494(row(n)-col(n))*2^col(n)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A247936

/-- `A133494(row(n)-col(n))*2^col(n)` -/
def P1205865927388379957.Spec : Prop :=
  ∀ n, P1205865927388379957.a n = A247936 n

theorem P1205865927388379957.correct : P1205865927388379957.Spec := by
  intro n
  simp only [A247936]

end A247936

/-! ## A247936.P8505687002158438633

`gcd(2*T(n-1,k-1), 3*T(n-1,k))` with `a(0)=1, a(1)=1`
-/

namespace A247936.P8505687002158438633
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 1] fun n a =>
  Nat.gcd (2 * SequenceMachineLib.triUpLeft a n) (3 * SequenceMachineLib.triUp a n)

end

end A247936.P8505687002158438633

namespace A247936

/-- `gcd(2*T(n-1,k-1), 3*T(n-1,k))` -/
def P8505687002158438633.Spec : Prop :=
  ∀ n, (P8505687002158438633.a n : ℤ) = A247936 n

end A247936

/-! ## A247936.P5111744172866975468

`3*T(n-1,k)-Δ[2*T(n-1,k-1)]` with `a(0)=1`
-/

namespace A247936.P5111744172866975468
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1] fun n f1 =>
  2 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  3 * SequenceMachineLib.triUp a n - ((f1 (n + 1) : ℤ) - (f1 n : ℤ))

end

end A247936.P5111744172866975468

namespace A247936

/-- `3*T(n-1,k)-Δ[2*T(n-1,k-1)]` -/
def P5111744172866975468.Spec : Prop :=
  ∀ n, P5111744172866975468.a n = A247936 n

end A247936

/-! ## A247936.P8674410305814666178

`2*abs(T(n-2,k-1)+T(n-1,k-1)-T(n-1,k))+T(n-1,k)` with `a(0)=1, a(1)=1`
-/

namespace A247936.P8674410305814666178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  2 * |SequenceMachineLib.triUp2Left a n + SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp a n| + SequenceMachineLib.triUp a n

end

end A247936.P8674410305814666178

namespace A247936

/-- `2*abs(T(n-2,k-1)+T(n-1,k-1)-T(n-1,k))+T(n-1,k)` -/
def P8674410305814666178.Spec : Prop :=
  ∀ n, P8674410305814666178.a n = A247936 n

end A247936

/-! ## A247936.P7530968799257796474

`lcm(3, A175840(n))/3`
-/

namespace A247936.P7530968799257796474
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (Int.lcm 3 (A175840 n) : ℚ) / 3

end

end A247936.P7530968799257796474

namespace A247936

/-- `lcm(3, A175840(n))/3` -/
def P7530968799257796474.Spec : Prop :=
  ∀ n, P7530968799257796474.a n = (A247936 n : ℚ)

end A247936

/-! ## A247936.P5747771100292424291

`A038220(n)/A131111(n)`
-/

namespace A247936.P5747771100292424291
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038220 n : ℚ) / (A131111 n : ℚ)

end

end A247936.P5747771100292424291

namespace A247936

/-- `A038220(n)/A131111(n)` -/
def P5747771100292424291.Spec : Prop :=
  ∀ n, P5747771100292424291.a n = (A247936 n : ℚ)

end A247936

/-! ## A247936.P9227419123256963328

`lcm(A059268(n), A152570(n))`
-/

namespace A247936.P9227419123256963328
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A059268 n) (A152570 n)

end

end A247936.P9227419123256963328

namespace A247936

/-- `lcm(A059268(n), A152570(n))` -/
def P9227419123256963328.Spec : Prop :=
  ∀ n, (P9227419123256963328.a n : ℤ) = A247936 n

end A247936

/-! ## A247936.P11671014438272583367

`A356036(n)/A130459(n+1)`
-/

namespace A247936.P11671014438272583367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A356036 n : ℚ) / (A130459 (n + 1) : ℚ)

end

end A247936.P11671014438272583367

namespace A247936

/-- `A356036(n)/A130459(n+1)` -/
def P11671014438272583367.Spec : Prop :=
  ∀ n, P11671014438272583367.a n = (A247936 n : ℚ)

end A247936

/-! ## A247936.P14440307049488458075

`A036561(A056942(n+1)%(n+1))`
-/

namespace A247936.P14440307049488458075
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (Int.tmod (A056942 (n + 1)) (n + 1 : ℤ)).toNat

end

end A247936.P14440307049488458075

namespace A247936

/-- `A036561(A056942(n+1)%(n+1))` -/
def P14440307049488458075.Spec : Prop :=
  ∀ n, P14440307049488458075.a n = A247936 n

end A247936

/-! ## A247936.P8905995650189922594

`A038220(n)/gcd(A038220(n), A134059(n))`
-/

namespace A247936.P8905995650189922594
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A038220 n : ℚ) / (Int.gcd (A038220 n) (A134059 n) : ℚ)

end

end A247936.P8905995650189922594

namespace A247936

/-- `A038220(n)/gcd(A038220(n), A134059(n))` -/
def P8905995650189922594.Spec : Prop :=
  ∀ n, P8905995650189922594.a n = (A247936 n : ℚ)

end A247936

/-! ## A247936.P10933377105508350479

`A036561(A056943(n+1))`
-/

namespace A247936.P10933377105508350479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036561 (A056943 (n + 1)).toNat

end

end A247936.P10933377105508350479

namespace A247936

/-- `A036561(A056943(n+1))` -/
def P10933377105508350479.Spec : Prop :=
  ∀ n, P10933377105508350479.a n = A247936 n

end A247936

/-! ## A247936.P10907417185738961851

`A175840(n)%A175840(n+1)`
-/

namespace A247936.P10907417185738961851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A175840 n) (A175840 (n + 1))

end

end A247936.P10907417185738961851

namespace A247936

/-- `A175840(n)%A175840(n+1)` -/
def P10907417185738961851.Spec : Prop :=
  ∀ n, P10907417185738961851.a n = A247936 n

end A247936

/-! ## A247936.P13461305424292997020

`A153279(A061579(n))`
-/

namespace A247936.P13461305424292997020
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A153279 (A061579 n).toNat

end

end A247936.P13461305424292997020

namespace A247936

/-- `A153279(A061579(n))` -/
def P13461305424292997020.Spec : Prop :=
  ∀ n, P13461305424292997020.a n = A247936 n

end A247936

/-! ## A247936.P11269381172595945038

`A340368(A099884(n))`
-/

namespace A247936.P11269381172595945038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A340368 (A099884 n).toNat

end

end A247936.P11269381172595945038

namespace A247936

/-- `A340368(A099884(n))` -/
def P11269381172595945038.Spec : Prop :=
  ∀ n, P11269381172595945038.a n = A247936 n

end A247936

/-!
# A247938: Sum of divisors of 2^prime(n)-1.

The programs for A247938, the canonical program `A247938.P2429314974595596227` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247938 has offset 1).

The definition of A247938 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A247938.P2429314974595596227

`A000203(A001348(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A247938

/-- `A000203(A001348(n+1))` -/
def P2429314974595596227.Spec : Prop :=
  ∀ n, P2429314974595596227.a n = A247938 (n + 1)

theorem P2429314974595596227.correct : P2429314974595596227.Spec := by
  intro n
  simp only [A247938, Nat.add_sub_cancel]

end A247938

/-! ## A247938.P15264545577180433296

`A000203(2^A000040(n+1)-1)`
-/

namespace A247938.P15264545577180433296
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway ((2 : ℚ) ^ (A000040 (n + 1) : ℤ) - 1)).toNat

end

end A247938.P15264545577180433296

namespace A247938

/-- `A000203(2^A000040(n+1)-1)` -/
def P15264545577180433296.Spec : Prop :=
  ∀ n, P15264545577180433296.a n = A247938 (n + 1)

end A247938

/-! ## A247938.P3203307519492441429

`A075708(Δ[A007504(n)])`
-/

namespace A247938.P3203307519492441429
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007504 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075708 (f1 (n + 1) - f1 n).toNat

end

end A247938.P3203307519492441429

namespace A247938

/-- `A075708(Δ[A007504(n)])` -/
def P3203307519492441429.Spec : Prop :=
  ∀ n, P3203307519492441429.a n = A247938 (n + 1)

end A247938

/-! ## A247938.P14882560701657386148

`∑{d}[A001348(n+1), #]`
-/

namespace A247938.P14882560701657386148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001348 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247938.P14882560701657386148

namespace A247938

/-- `∑{d}[A001348(n+1), #]` -/
def P14882560701657386148.Spec : Prop :=
  ∀ n, (P14882560701657386148.a n : ℤ) = A247938 (n + 1)

end A247938

/-!
# A247939: Sum of divisors of 2^prime(n)+1.

The programs for A247939, the canonical program `A247939.P5337322857846998931` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247939 has offset 1).

The definition of A247939 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A247939.P5337322857846998931

`A000203(A098640(n+1))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A247939

/-- `A000203(A098640(n+1))` -/
def P5337322857846998931.Spec : Prop :=
  ∀ n, P5337322857846998931.a n = A247939 (n + 1)

theorem P5337322857846998931.correct : P5337322857846998931.Spec := by
  intro n
  simp only [A247939, Nat.add_sub_cancel]

end A247939

/-! ## A247939.P1788813475669146731

`A000203(1+2^A000040(n+1))`
-/

namespace A247939.P1788813475669146731
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (SequenceMachineLib.roundAway (1 + (2 : ℚ) ^ (A000040 (n + 1) : ℤ))).toNat

end

end A247939.P1788813475669146731

namespace A247939

/-- `A000203(1+2^A000040(n+1))` -/
def P1788813475669146731.Spec : Prop :=
  ∀ n, P1788813475669146731.a n = A247939 (n + 1)

/-- Found by the tactic `unfold_references`. -/
theorem P1788813475669146731.correct : P1788813475669146731.Spec := by
  intro n
  simp only [A247939, Nat.add_sub_cancel, A247939.P1788813475669146731.a, A247939.P5337322857846998931.a, A000040, A000040.P3917089138138407011.f1, A000040.P3917089138138407011.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A098640, A098640.P11497382748667525451.a, SequenceMachineLib.memo_apply]
  try push_cast
  first | ring1 | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1) | ((try field_simp); ring_nf)

end A247939

/-! ## A247939.P5819252037421455839

`A069061(p?[comp[n²]])`
-/

namespace A247939.P5819252037421455839
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069061 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A247939.P5819252037421455839

namespace A247939

/-- `A069061(p?[comp[n²]])` -/
def P5819252037421455839.Spec : Prop :=
  ∀ n, P5819252037421455839.a n = A247939 (n + 1)

end A247939

/-! ## A247939.P16479004653172038109

`A324552(A000040(n+1))+2`
-/

namespace A247939.P16479004653172038109
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A324552 (A000040 (n + 1)).toNat + 2

end

end A247939.P16479004653172038109

namespace A247939

/-- `A324552(A000040(n+1))+2` -/
def P16479004653172038109.Spec : Prop :=
  ∀ n, P16479004653172038109.a n = A247939 (n + 1)

end A247939

/-!
# A247941: Primes p such that all of p - m^2, m = 2, 4, 6, 8, 10, are (positive) primes.

The programs for A247941, there is no canonical definition to state claims against.
-/

/-! ## A247941.P7446040303575923915

`∩[A165294(n+1), A246874(n+1)]`
-/

namespace A247941.P7446040303575923915
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A165294 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246874 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247941.P7446040303575923915

/-!
# A247944: 2-dimensional array T(n, k) listed by antidiagonals for n >= 2, k >= 1 giving the number of acyclic paths of length k in the graph G(n) whose vertices are the integer lattice points (p, q) with 0 <= p, q < n and with an edge between v and w iff the line segment [v, w] contains no other integer lattice points.

The programs for A247944, there is no canonical definition to state claims against.
-/

/-! ## A247944.P1103663472047624951

`A175181(A058696(2*(n+1))+floor(n/(xor(n, n+1)+1)))`
-/

namespace A247944.P1103663472047624951
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175181 (A058696 (2 * (n + 1)) + ⌊(n : ℚ) / (Nat.xor n (n + 1) + 1 : ℚ)⌋).toNat

end

end A247944.P1103663472047624951

/-!
# A247945: Lexicographically earliest permutation of the positive integers such that a(n) contains the a(n)-th digit of the sequence, for all n.

The programs for A247945, there is no canonical definition to state claims against.
-/

/-! ## A247945.P17299113620713517021

`∑[∏{p}[A075314(n+1), A232550(#)]]`
-/

namespace A247945.P17299113620713517021
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A075314 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n).natAbs, A232550 p

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247945.P17299113620713517021

/-! ## A247945.P15874589157449911516

`∑[A232550(A006530(A075314(n+1)))]`
-/

namespace A247945.P15874589157449911516
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A232550 (A006530 (A075314 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247945.P15874589157449911516

/-! ## A247945.P9213938785824654029

`A058183(n+1)-A340988(A216338(n+4))`
-/

namespace A247945.P9213938785824654029
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A058183 (n + 1) - A340988 ((A216338 (n + 4)).toNat + 91)

end

end A247945.P9213938785824654029

/-! ## A247945.P14007650969911818261

`A240357(A367224(3*(n+1)))+A058183(n+1)`
-/

namespace A247945.P14007650969911818261
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A240357 (A367224 (3 * (n + 1))).toNat + A058183 (n + 1)

end

end A247945.P14007650969911818261

/-!
# A247946: Primes in the tetranacci sequence A000288.

The programs for A247946, there is no canonical definition to state claims against.
-/

/-! ## A247946.P14732371404853815469

`A000288(A247561(n+1))`
-/

namespace A247946.P14732371404853815469
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000288 (A247561 (n + 1)).toNat

end

end A247946.P14732371404853815469

/-! ## A247946.P4009368545933392981

`p?[2*a(n-1)-a(n-5)]` with `a(0)=1, a(1)=1, a(2)=1, a(3)=1, a(4)=4`
-/

namespace A247946.P4009368545933392981
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1, 1, 1, 1, 4] fun n f1 =>
  2 * f1 (n - 1) - f1 (n - 5)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247946.P4009368545933392981

/-! ## A247946.P3096967512404893138

`p?[a(n-1)+a(n-1)-a(n-5)]` with `a(0)=0, a(1)=1, a(2)=1, a(3)=1, a(4)=1, a(5)=4`
-/

namespace A247946.P3096967512404893138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0, 1, 1, 1, 1, 4] fun n f1 =>
  f1 (n - 1) + (f1 (n - 1) - f1 (n - 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247946.P3096967512404893138

/-!
# A247947: Four-digit odd semiprimes with all digits distinct.

The programs for A247947, the canonical program `A247947.P8063435483031804943` is in `Seq.B009.C000`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247947 has offset 1).

The definition of A247947 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 863 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247947.P8063435483031804943

`filter[A031969(1+n), A353480(#)]`

The canonical program, it is in `Seq.B009.C000`.
-/

namespace A247947

/-- `filter[A031969(1+n), A353480(#)]` -/
def P8063435483031804943.Spec : Prop :=
  ∀ n, P8063435483031804943.a n = A247947 (n + 1)

theorem P8063435483031804943.correct : P8063435483031804943.Spec := by
  intro n
  simp only [A247947, Nat.add_sub_cancel]

end A247947

/-! ## A247947.P5660422531013597411

`∩[A031969(n+1), A046315(n+1)]`
-/

namespace A247947.P5660422531013597411
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046315 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247947.P5660422531013597411

namespace A247947

/-- `∩[A031969(n+1), A046315(n+1)]` -/
def P5660422531013597411.Spec : Prop :=
  ∀ n, (P5660422531013597411.a n : ℤ) = A247947 (n + 1)

end A247947

/-! ## A247947.P14928353825273524316

`∩[A031969(n+1), A100484(n+1)-A131634(n+1)]`
-/

namespace A247947.P14928353825273524316
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100484 (n + 1) - A131634 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247947.P14928353825273524316

namespace A247947

/-- `∩[A031969(n+1), A100484(n+1)-A131634(n+1)]` -/
def P14928353825273524316.Spec : Prop :=
  ∀ n, (P14928353825273524316.a n : ℤ) = A247947 (n + 1)

end A247947

/-! ## A247947.P12121514329685849939

`∩[A031969(n+1), A282844(n+1)-A100484(n+1)]`
-/

namespace A247947.P12121514329685849939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282844 (n + 1) - A100484 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247947.P12121514329685849939

namespace A247947

/-- `∩[A031969(n+1), A282844(n+1)-A100484(n+1)]` -/
def P12121514329685849939.Spec : Prop :=
  ∀ n, (P12121514329685849939.a n : ℤ) = A247947 (n + 1)

end A247947

/-! ## A247947.P16514776982094256148

`∩[A031969(n+1), A282844(n+1)-A001747(n+2)]`
-/

namespace A247947.P16514776982094256148
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282844 (n + 1) - A001747 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247947.P16514776982094256148

namespace A247947

/-- `∩[A031969(n+1), A282844(n+1)-A001747(n+2)]` -/
def P16514776982094256148.Spec : Prop :=
  ∀ n, (P16514776982094256148.a n : ℤ) = A247947 (n + 1)

end A247947

/-! ## A247947.P11192367199321784189

`∩[A031969(n+1), A282844(n+1)-2*A000040(n+1)]`
-/

namespace A247947.P11192367199321784189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031969 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282844 (n + 1) - 2 * A000040 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247947.P11192367199321784189

namespace A247947

/-- `∩[A031969(n+1), A282844(n+1)-2*A000040(n+1)]` -/
def P11192367199321784189.Spec : Prop :=
  ∀ n, (P11192367199321784189.a n : ℤ) = A247947 (n + 1)

end A247947

/-!
# A247948: Five-digit odd semiprimes with all digits distinct.

The programs for A247948, there is no canonical definition to state claims against.
-/

/-! ## A247948.P7034013494881060098

`record[A000265(A235693(n+1))]`
-/

namespace A247948.P7034013494881060098
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000265 (A235693 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247948.P7034013494881060098

/-! ## A247948.P831304311984704420

`filter[A235693(n+1), A322980(#)]`
-/

namespace A247948.P831304311984704420
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A322980 (f1 j).toNat = 1) n)

end

end A247948.P831304311984704420

/-! ## A247948.P2871866863310883028

`filter[A235693(n+1), A356163(#)]`
-/

namespace A247948.P2871866863310883028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A356163 (f1 j).toNat = 1) n)

end

end A247948.P2871866863310883028

/-! ## A247948.P6051943941476789237

`filter[A235693(n+1), A035263(#)]`
-/

namespace A247948.P6051943941476789237
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A035263 (f1 j).toNat = 1) n)

end

end A247948.P6051943941476789237

/-! ## A247948.P5368395753407192514

`filter[A235693(n+1), A093719(#)]`
-/

namespace A247948.P5368395753407192514
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A093719 (f1 j).toNat = 1) n)

end

end A247948.P5368395753407192514

/-! ## A247948.P6069004205142769620

`filter[A235693(n+1), A105234(#)]`
-/

namespace A247948.P6069004205142769620
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A105234 (f1 j).toNat = 1) n)

end

end A247948.P6069004205142769620

/-! ## A247948.P14138002723655150449

`filter[A235693(n+1), A152822(#)]`
-/

namespace A247948.P14138002723655150449
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A152822 (f1 j).toNat = 1) n)

end

end A247948.P14138002723655150449

/-! ## A247948.P3480038336773064424

`filter[A235693(n+1), A353374(#)]`
-/

namespace A247948.P3480038336773064424
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353374 (f1 j).toNat = 1) n)

end

end A247948.P3480038336773064424

/-! ## A247948.P2065600421162849051

`filter[A235693(n+1), A353480(#)]`
-/

namespace A247948.P2065600421162849051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A247948.P2065600421162849051

/-! ## A247948.P2181956646443156526

`filter[A235693(n+1), A353557(#)]`
-/

namespace A247948.P2181956646443156526
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A235693 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353557 (f1 j).toNat = 1) n)

end

end A247948.P2181956646443156526

/-! ## A247948.P5462410335670389732

`record[A090395(A235693(2*n-(n-1)))]`
-/

namespace A247948.P5462410335670389732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090395 (A235693 ((2 * n : ℤ) - ((n : ℤ) - 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247948.P5462410335670389732

/-! ## A247948.P656635289645880583

`filter[A031987(n+1), A353480(#)]`
-/

namespace A247948.P656635289645880583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A031987 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A353480 (f1 j).toNat = 1) n)

end

end A247948.P656635289645880583

/-!
# A247951: a(n) = Product_{i=1..n} sigma_2(i).

The programs for A247951, there is no canonical definition to state claims against.
-/

/-! ## A247951.P18308430337839024129

`∏[∑{d}[1+n, #²]]`
-/

namespace A247951.P18308430337839024129
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n), d ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A247951.P18308430337839024129

/-! ## A247951.P6865052032759972569

`exp(∑[log(∑{d}[n+1, #²])])`
-/

namespace A247951.P6865052032759972569
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.log ((∑ d ∈ Nat.divisors (f2 n), d ^ 2 : ℕ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.exp (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A247951.P6865052032759972569

/-! ## A247951.P11111227023747961047

`2^∑[log2(∑{d}[n+1, #²])]`
-/

namespace A247951.P11111227023747961047
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 ((∑ d ∈ Nat.divisors (f2 n), d ^ 2 : ℕ) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  (2 : ℝ) ^ (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A247951.P11111227023747961047

/-! ## A247951.P15102124168589384055

`∑{d}[1+n, #²]*a(n-1)` with `a(0)=1`
-/

namespace A247951.P15102124168589384055
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℕ := SequenceMachineLib.rec [1] fun n a =>
  (∑ d ∈ Nat.divisors (f1 n), d ^ 2) * a (n - 1)

end

end A247951.P15102124168589384055

/-! ## A247951.P17699951965335129701

`floor(∑{d}[n+1, #^(4/2)])*a(n-1)` with `a(0)=1`
-/

namespace A247951.P17699951965335129701
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ⌊∑ d ∈ Nat.divisors (f1 n), (d : ℝ) ^ ((4 : ℚ) / 2 : ℝ)⌋ * a (n - 1)

end

end A247951.P17699951965335129701

/-!
# A247952: Numbers k such that 2^k + 31 is prime.

The programs for A247952, there is no canonical definition to state claims against.
-/

/-! ## A247952.P4881943534217573409

`2*A262971(n+1)`
-/

namespace A247952.P4881943534217573409
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A262971 (n + 1)

end

end A247952.P4881943534217573409

/-! ## A247952.P8043874277919947666

`record[2*A262971(A134478(n))]`
-/

namespace A247952.P8043874277919947666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A262971 (A134478 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247952.P8043874277919947666

/-! ## A247952.P14645751114039596651

`record[2*A262971(A152271(n))]`
-/

namespace A247952.P14645751114039596651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A262971 (A152271 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247952.P14645751114039596651

/-! ## A247952.P1115795074244114183

`A262971(n+1)+A262971(A005496(n))`
-/

namespace A247952.P1115795074244114183
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262971 (n + 1) + A262971 (A005496 n).toNat

end

end A247952.P1115795074244114183

/-! ## A247952.P14305241097873003791

`A262971(n+1)+A262971(A005555(n))`
-/

namespace A247952.P14305241097873003791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262971 (n + 1) + A262971 (A005555 n).toNat

end

end A247952.P14305241097873003791

/-!
# A247953: Numbers k such that 2^k + 33 is prime.

The programs for A247953, there is no canonical definition to state claims against.
-/

/-! ## A247953.P7197604024519201944

`val(Δ[A176926(n+1)], 2)`
-/

namespace A247953.P7197604024519201944
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A176926 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f1 (n + 1) - f1 n).toNat 2

end

end A247953.P7197604024519201944

/-!
# A247954: a(n) = sigma(sigma(2n-1)).

The programs for A247954, the canonical program `A247954.P8800431049220336536` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247954 has offset 1).

The definition of A247954 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `A000203(A000203(2*(n+1)-1))` (program `A247954.P8800431049220336536`, by `A247954.P8800431049220336536.correct`, the sequences it uses are verified). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247954.P3147669815751345927

`A000203(A008438(n))`
-/

namespace A247954.P3147669815751345927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A008438 n).toNat

end

end A247954.P3147669815751345927

namespace A247954

/-- `A000203(A008438(n))` -/
def P3147669815751345927.Spec : Prop :=
  ∀ n, P3147669815751345927.a n = A247954 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3147669815751345927.correct : P3147669815751345927.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247954] [A247954.P3147669815751345927.a, A247954.P8800431049220336536.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A008438, A008438.P15910146822394179905.a]

end A247954

/-! ## A247954.P8800431049220336536

`A000203(A000203(2*(n+1)-1))`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A247954

/-- `A000203(A000203(2*(n+1)-1))` -/
def P8800431049220336536.Spec : Prop :=
  ∀ n, P8800431049220336536.a n = A247954 (n + 1)

theorem P8800431049220336536.correct : P8800431049220336536.Spec := by
  intro n
  simp only [A247954, Nat.add_sub_cancel]

end A247954

/-! ## A247954.P11123436793123845115

`A051027(2*n+1)`
-/

namespace A247954.P11123436793123845115
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051027 (2 * n + 1)

end

end A247954.P11123436793123845115

namespace A247954

/-- `A051027(2*n+1)` -/
def P11123436793123845115.Spec : Prop :=
  ∀ n, P11123436793123845115.a n = A247954 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11123436793123845115.correct : P11123436793123845115.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A247954] [A247954.P11123436793123845115.a, A247954.P8800431049220336536.a] [A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A051027, A051027.P5984083100296461897.a]

end A247954

/-! ## A247954.P3838834555334558409

`∑{d}[∑{d}[Δ[n²], #], #]`
-/

namespace A247954.P3838834555334558409
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f3 (n + 1) : ℤ) - (f3 n : ℤ)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f2 n).natAbs, d

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n), d

end

end A247954.P3838834555334558409

namespace A247954

/-- `∑{d}[∑{d}[Δ[n²], #], #]` -/
def P3838834555334558409.Spec : Prop :=
  ∀ n, (P3838834555334558409.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P504538997894739605

`∑{d}[(-1)^n*∑{d}[2*n+1, #], #]`
-/

namespace A247954.P504538997894739605
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (-1) ^ n * ((∑ d ∈ Nat.divisors (f2 n), d : ℕ) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P504538997894739605

namespace A247954

/-- `∑{d}[(-1)^n*∑{d}[2*n+1, #], #]` -/
def P504538997894739605.Spec : Prop :=
  ∀ n, (P504538997894739605.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P13132444757706673676

`∑{d}[A008438(n), #]`
-/

namespace A247954.P13132444757706673676
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008438 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P13132444757706673676

namespace A247954

/-- `∑{d}[A008438(n), #]` -/
def P13132444757706673676.Spec : Prop :=
  ∀ n, (P13132444757706673676.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P663555104654974523

`∑{d}[A121613(n), #]`
-/

namespace A247954.P663555104654974523
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121613 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P663555104654974523

namespace A247954

/-- `∑{d}[A121613(n), #]` -/
def P663555104654974523.Spec : Prop :=
  ∀ n, (P663555104654974523.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P7288031990717174747

`A000203(∑{d}[2*n+1, #])`
-/

namespace A247954.P7288031990717174747
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (∑ d ∈ Nat.divisors (f1 n), d)

end

end A247954.P7288031990717174747

namespace A247954

/-- `A000203(∑{d}[2*n+1, #])` -/
def P7288031990717174747.Spec : Prop :=
  ∀ n, P7288031990717174747.a n = A247954 (n + 1)

/-- Found by the tactic `offset_window_closers`. -/
theorem P7288031990717174747.correct : P7288031990717174747.Spec := by
  sequence_tactic Tactics.offset_window_closers [A247954] [A247954.P7288031990717174747.f1, A247954.P7288031990717174747.a, A247954.P8800431049220336536.a] []

end A247954

/-! ## A247954.P14824104923703699280

`∑{d}[A115607(2*n+1), #]`
-/

namespace A247954.P14824104923703699280
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115607 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P14824104923703699280

namespace A247954

/-- `∑{d}[A115607(2*n+1), #]` -/
def P14824104923703699280.Spec : Prop :=
  ∀ n, (P14824104923703699280.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P2736071013425782620

`A353802(2*n+1)-A353803(2*n+1)`
-/

namespace A247954.P2736071013425782620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353802 (2 * n + 1) - A353803 (2 * n + 1)

end

end A247954.P2736071013425782620

namespace A247954

/-- `A353802(2*n+1)-A353803(2*n+1)` -/
def P2736071013425782620.Spec : Prop :=
  ∀ n, P2736071013425782620.a n = A247954 (n + 1)

end A247954

/-! ## A247954.P6707812288529909398

`A353804(2*n+1)*A353805(2*n+1)`
-/

namespace A247954.P6707812288529909398
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A353804 (2 * n + 1) * A353805 (2 * n + 1)

end

end A247954.P6707812288529909398

namespace A247954

/-- `A353804(2*n+1)*A353805(2*n+1)` -/
def P6707812288529909398.Spec : Prop :=
  ∀ n, P6707812288529909398.a n = A247954 (n + 1)

end A247954

/-! ## A247954.P11623073465155091561

`∑{d}[A069184(2*n+1), #]`
-/

namespace A247954.P11623073465155091561
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A069184 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P11623073465155091561

namespace A247954

/-- `∑{d}[A069184(2*n+1), #]` -/
def P11623073465155091561.Spec : Prop :=
  ∀ n, (P11623073465155091561.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P10980417591204309697

`A193337(2*n+1)+A193336(2*n+1)`
-/

namespace A247954.P10980417591204309697
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193337 (2 * n + 1) + A193336 (2 * n + 1)

end

end A247954.P10980417591204309697

namespace A247954

/-- `A193337(2*n+1)+A193336(2*n+1)` -/
def P10980417591204309697.Spec : Prop :=
  ∀ n, P10980417591204309697.a n = A247954 (n + 1)

end A247954

/-! ## A247954.P4619410571578265038

`∑{d}[A000593(2*n+1), #]`
-/

namespace A247954.P4619410571578265038
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000593 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P4619410571578265038

namespace A247954

/-- `∑{d}[A000593(2*n+1), #]` -/
def P4619410571578265038.Spec : Prop :=
  ∀ n, (P4619410571578265038.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P17239697919430570024

`∑{d}[A002129(2*n+1), #]`
-/

namespace A247954.P17239697919430570024
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002129 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P17239697919430570024

namespace A247954

/-- `∑{d}[A002129(2*n+1), #]` -/
def P17239697919430570024.Spec : Prop :=
  ∀ n, (P17239697919430570024.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P15423297202786820564

`∑{d}[A002131(2*n+1), #]`
-/

namespace A247954.P15423297202786820564
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002131 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P15423297202786820564

namespace A247954

/-- `∑{d}[A002131(2*n+1), #]` -/
def P15423297202786820564.Spec : Prop :=
  ∀ n, (P15423297202786820564.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P7803989035044530650

`∑{d}[A046897(2*n+1), #]`
-/

namespace A247954.P7803989035044530650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046897 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P7803989035044530650

namespace A247954

/-- `∑{d}[A046897(2*n+1), #]` -/
def P7803989035044530650.Spec : Prop :=
  ∀ n, (P7803989035044530650.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P7839443695511479251

`∑{d}[A109506(2*n+1), #]`
-/

namespace A247954.P7839443695511479251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109506 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P7839443695511479251

namespace A247954

/-- `∑{d}[A109506(2*n+1), #]` -/
def P7839443695511479251.Spec : Prop :=
  ∀ n, (P7839443695511479251.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P584288846902928690

`∑{d}[A111973(2*n+1), #]`
-/

namespace A247954.P584288846902928690
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111973 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P584288846902928690

namespace A247954

/-- `∑{d}[A111973(2*n+1), #]` -/
def P584288846902928690.Spec : Prop :=
  ∀ n, (P584288846902928690.a n : ℤ) = A247954 (n + 1)

end A247954

/-! ## A247954.P11591011015447435478

`∑{d}[A113184(2*n+1), #]`
-/

namespace A247954.P11591011015447435478
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A113184 (2 * n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ d ∈ Nat.divisors (f1 n).natAbs, d

end

end A247954.P11591011015447435478

namespace A247954

/-- `∑{d}[A113184(2*n+1), #]` -/
def P11591011015447435478.Spec : Prop :=
  ∀ n, (P11591011015447435478.a n : ℤ) = A247954 (n + 1)

end A247954

/-!
# A247955: Primes p such that there is prime q with sigma(q+2) = p.

The programs for A247955, there is no canonical definition to state claims against.
-/

/-! ## A247955.P6345249076027963818

`p?[A349162(A053704(n+1))]`
-/

namespace A247955.P6345249076027963818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349162 (A053704 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247955.P6345249076027963818

/-! ## A247955.P3959934800030841429

`A355934(A171130(n+1)+2)`
-/

namespace A247955.P3959934800030841429
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355934 (A171130 (n + 1) + 2).toNat

end

end A247955.P3959934800030841429

/-! ## A247955.P11310567347540040623

`p?[A349162(A028870(n+1)²)]`
-/

namespace A247955.P11310567347540040623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349162 (A028870 (n + 1) ^ 2).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247955.P11310567347540040623

/-! ## A247955.P7325333545166022917

`A349162(p?[A325436(n+1)-2]+2)`
-/

namespace A247955.P7325333545166022917
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A325436 (n + 1) - 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A349162 (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 2).toNat

end

end A247955.P7325333545166022917

/-!
# A247956: a(n) is the smallest number k such that sigma(k) = 2^n or 0 if no such k exists.

The programs for A247956, there is no canonical definition to state claims against.
-/

/-! ## A247956.P3340204264198583801

`A180162(n)%2*A180162(n)`
-/

namespace A247956.P3340204264198583801
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A180162 n) 2 * A180162 n

end

end A247956.P3340204264198583801

/-! ## A247956.P16313507438920985348

`char[A048947(1+n)]*A180162(n)`
-/

namespace A247956.P16313507438920985348
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048947 (1 + n)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A180162 n

end

end A247956.P16313507438920985348

/-! ## A247956.P11053198430431275040

`min(A180162(n), A295043(n))`
-/

namespace A247956.P11053198430431275040
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  min (A180162 n) (A295043 n)

end

end A247956.P11053198430431275040

/-! ## A247956.P8829868373820732333

`A051444(2^n)`
-/

namespace A247956.P8829868373820732333
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051444 (2 ^ n)

end

end A247956.P8829868373820732333

/-! ## A247956.P2055602126911672341

`A063972(2^n)`
-/

namespace A247956.P2055602126911672341
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A063972 (2 ^ n)

end

end A247956.P2055602126911672341

/-!
# A247957: Numbers k such that 33^k + 2 is prime.

The programs for A247957, there is no canonical definition to state claims against.
-/

/-! ## A247957.P15912407560605325676

`A236330(∑[2^n])%((n+1)*Δ[n^3])`
-/

namespace A247957.P15912407560605325676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A236330 (∑ j ∈ Finset.range (n + 1), f1 j)) ((n + 1 : ℤ) * ((f2 (n + 1) : ℤ) - (f2 n : ℤ)))

end

end A247957.P15912407560605325676

/-!
# A247958: Numbers k such that 35^k + 2 is prime.

The programs for A247958, there is no canonical definition to state claims against.
-/

/-! ## A247958.P2682913973049403379

`A352483(A355779(n)+A000217(n))`
-/

namespace A247958.P2682913973049403379
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352483 (A355779 n + A000217 n).toNat

end

end A247958.P2682913973049403379

/-!
# A247960: Numbers n such that 41^n + 2 is prime.

The programs for A247960, there is no canonical definition to state claims against.
-/

/-! ## A247960.P16339670169193050566

`A056561(A199400(n²))`
-/

namespace A247960.P16339670169193050566
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056561 (A199400 (n ^ 2)).toNat

end

end A247960.P16339670169193050566

/-!
# A247961: Numbers k such that 45^k + 2 is prime.

The programs for A247961, there is no canonical definition to state claims against.
-/

/-! ## A247961.P13994000096385396289

`and(A000055(n+4), A048250(A000088(n)))`
-/

namespace A247961.P13994000096385396289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land (A000055 (n + 4)) (A048250 (A000088 n).toNat)

end

end A247961.P13994000096385396289

/-!
# A247964: Beatty sequence for e^(1/3): a(n) = floor(n*(e^(1/3))).

The programs for A247964, the canonical program `A247964.P12160566801561056533` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247964 has offset 0).

The definition of A247964 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `floor(n*e^(1/3))` (program `A247964.P12160566801561056533`, by `A247964.P12160566801561056533.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A247964.P12160566801561056533

`floor(n*e^(1/3))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247964

/-- `floor(n*e^(1/3))` -/
def P12160566801561056533.Spec : Prop :=
  ∀ n, P12160566801561056533.a n = A247964 n

theorem P12160566801561056533.correct : P12160566801561056533.Spec := by
  intro n
  simp only [A247964]

end A247964

/-! ## A247964.P3273942045006299848

`or(floor(n*exp(3/9)), char[1])`
-/

namespace A247964.P3273942045006299848
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor ⌊(n : ℝ) * Real.exp ((3 : ℚ) / 9 : ℝ)⌋ ((if ∃ j, f1 j = n then 1 else 0 : ℕ) : ℤ)

end

end A247964.P3273942045006299848

namespace A247964

/-- `or(floor(n*exp(3/9)), char[1])` -/
def P3273942045006299848.Spec : Prop :=
  ∀ n, P3273942045006299848.a n = A247964 n

end A247964

/-! ## A247964.P7837580370405328075

`comp[A248522(1+n)]`
-/

namespace A247964.P7837580370405328075
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A248522 (1 + n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A247964.P7837580370405328075

namespace A247964

/-- `comp[A248522(1+n)]` -/
def P7837580370405328075.Spec : Prop :=
  ∀ n, (P7837580370405328075.a n : ℤ) = A247964 n

end A247964

/-!
# A247967: a(n) is the smallest k such that prime(k+i) (mod 6) takes successively the values 5, 5, ... for i = 0, 1, ..., n-1.

The programs for A247967, there is no canonical definition to state claims against.
-/

/-! ## A247967.P16958672687290423318

`A000720(A057622(n+1))`
-/

namespace A247967.P16958672687290423318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A057622 (n + 1)).toNat

end

end A247967.P16958672687290423318

/-! ## A247967.P12553637113112891562

`A391796(A033621(n+1))`
-/

namespace A247967.P12553637113112891562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A391796 (A033621 (n + 1)).toNat

end

end A247967.P12553637113112891562

/-!
# A247968: a(n) = least k such that (k!*e^k)/(sqrt(2*Pi)*k^(k+1/2)) - 1 < 1/2^n.

The programs for A247968, there is no canonical definition to state claims against.
-/

/-! ## A247968.P15588100932627011802

`ceil(2^n/6)`
-/

namespace A247968.P15588100932627011802
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(2 ^ n : ℚ) / 6⌉

end

end A247968.P15588100932627011802

/-! ## A247968.P10296776710450903479

`round(or(3, 2^n)/6)`
-/

namespace A247968.P10296776710450903479
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Nat.lor 3 (2 ^ n) : ℚ) / 6)

end

end A247968.P10296776710450903479

/-! ## A247968.P5352740812790428777

`floor(or(6, 2^n)/6)`
-/

namespace A247968.P5352740812790428777
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.lor 6 (2 ^ n) : ℚ) / 6⌋

end

end A247968.P5352740812790428777

/-! ## A247968.P856020997342794258

`-xor(floor(2^n/6), -1)`
-/

namespace A247968.P856020997342794258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor ⌊(2 ^ n : ℚ) / 6⌋ (-1)

end

end A247968.P856020997342794258

/-! ## A247968.P12836840736105846450

`floor(xor(1, 2^n+6)/6)`
-/

namespace A247968.P12836840736105846450
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Nat.xor 1 (2 ^ n + 6) : ℚ) / 6⌋

end

end A247968.P12836840736105846450

/-!
# A247969: a(n) is the smallest k such that prime(k+i) (mod 6) takes successively the values 1,5,1,5,... for i = 0, 1,...,n-1 ending with 1 or 5.

The programs for A247969, there is no canonical definition to state claims against.
-/

/-! ## A247969.P3823039824089997422

`A392107(A084639(n+1))`
-/

namespace A247969.P3823039824089997422
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A392107 (A084639 (n + 1)).toNat

end

end A247969.P3823039824089997422

/-! ## A247969.P5205631737333381982

`A220044(ceil(A362269(n+1)/9)+1)`
-/

namespace A247969.P5205631737333381982
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A220044 (⌈(A362269 (n + 1) : ℚ) / 9⌉ + 1).toNat

end

end A247969.P5205631737333381982

/-! ## A247969.P16634475515919485610

`A090608(A264393(n*A090618(n)))`
-/

namespace A247969.P16634475515919485610
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090608 (A264393 ((n : ℤ) * A090618 n).toNat).toNat

end

end A247969.P16634475515919485610

/-! ## A247969.P11913038094959419728

`A157727(and(A134519(n+1), A230532(n+1)))`
-/

namespace A247969.P11913038094959419728
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157727 (Int.land (A134519 (n + 1)) (A230532 (n + 1))).toNat

end

end A247969.P11913038094959419728

/-!
# A247970: a(n) is the smallest k such that prime(k+i) (mod 6) takes successively the values 5,1,5,1... for i = 0, 1,...,n-1 ending with 1 or 5.

The programs for A247970, there is no canonical definition to state claims against.
-/

/-! ## A247970.P4719524611602051851

`A000720(A289119(1+n))`
-/

namespace A247970.P4719524611602051851
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000720 (A289119 (1 + n)).toNat

end

end A247970.P4719524611602051851

/-! ## A247970.P12245021459687953590

`A049084(A289119(n+1))`
-/

namespace A247970.P12245021459687953590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049084 (A289119 (n + 1)).toNat

end

end A247970.P12245021459687953590

/-!
# A247971: Least k such that 4*k/v(2*k)^2 - Pi < 1/n, where the sequence v is defined in Comments.

The programs for A247971, the canonical program `A247971.P6463597783897091207` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247971 has offset 1).

The definition of A247971 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247971.P7098636219040329242

`floor(round(π*(n+1))/4)+1`
-/

namespace A247971.P7098636219040329242
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.roundAway (Real.pi * (n + 1 : ℝ)) : ℚ) / 4⌋ + 1

end

end A247971.P7098636219040329242

namespace A247971

/-- `floor(round(π*(n+1))/4)+1` -/
def P7098636219040329242.Spec : Prop :=
  ∀ n, P7098636219040329242.a n = A247971 (n + 1)

end A247971

/-! ## A247971.P3770536970405880167

`A008621(round(π*(n+1)))`
-/

namespace A247971.P3770536970405880167
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (SequenceMachineLib.roundAway (Real.pi * (n + 1 : ℝ))).toNat

end

end A247971.P3770536970405880167

namespace A247971

/-- `A008621(round(π*(n+1)))` -/
def P3770536970405880167.Spec : Prop :=
  ∀ n, P3770536970405880167.a n = A247971 (n + 1)

end A247971

/-! ## A247971.P4480283148933723523

`A110654(A008619(round(π*(n+1))))`
-/

namespace A247971.P4480283148933723523
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110654 (A008619 (SequenceMachineLib.roundAway (Real.pi * (n + 1 : ℝ))).toNat).toNat

end

end A247971.P4480283148933723523

namespace A247971

/-- `A110654(A008619(round(π*(n+1))))` -/
def P4480283148933723523.Spec : Prop :=
  ∀ n, P4480283148933723523.a n = A247971 (n + 1)

end A247971

/-! ## A247971.P6463597783897091207

`ceil(∑[A004082(n+1)]/A008574(n))`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A247971

/-- `ceil(∑[A004082(n+1)]/A008574(n))` -/
def P6463597783897091207.Spec : Prop :=
  ∀ n, P6463597783897091207.a n = A247971 (n + 1)

theorem P6463597783897091207.correct : P6463597783897091207.Spec := by
  intro n
  simp only [A247971, Nat.add_sub_cancel]

end A247971

/-! ## A247971.P15901394907125969572

`A008619(A008619(round(π*(n+1)))-1)`
-/

namespace A247971.P15901394907125969572
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A008619 (SequenceMachineLib.roundAway (Real.pi * (n + 1 : ℝ))).toNat - 1).toNat

end

end A247971.P15901394907125969572

namespace A247971

/-- `A008619(A008619(round(π*(n+1)))-1)` -/
def P15901394907125969572.Spec : Prop :=
  ∀ n, P15901394907125969572.a n = A247971 (n + 1)

end A247971

/-! ## A247971.P16042511436845388530

`A003059(∑[A005378(2*n+1)])`
-/

namespace A247971.P16042511436845388530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005378 (2 * n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A247971.P16042511436845388530

namespace A247971

/-- `A003059(∑[A005378(2*n+1)])` -/
def P16042511436845388530.Spec : Prop :=
  ∀ n, P16042511436845388530.a n = A247971 (n + 1)

end A247971

/-! ## A247971.P17982343098577426265

`ceil(∑[atan(ratio[tanh(n+1)])])`
-/

namespace A247971.P17982343098577426265
noncomputable section

def f2 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.tanh (n + 1 : ℝ)

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.arctan (f2 (n + 1) / f2 n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈∑ j ∈ Finset.range (n + 1), f1 j⌉

end

end A247971.P17982343098577426265

namespace A247971

/-- `ceil(∑[atan(ratio[tanh(n+1)])])` -/
def P17982343098577426265.Spec : Prop :=
  ∀ n, P17982343098577426265.a n = A247971 (n + 1)

end A247971

/-! ## A247971.P4816916874768941284

`A008624(A376457(n+2))`
-/

namespace A247971.P4816916874768941284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A376457 (n + 2)).toNat

end

end A247971.P4816916874768941284

namespace A247971

/-- `A008624(A376457(n+2))` -/
def P4816916874768941284.Spec : Prop :=
  ∀ n, P4816916874768941284.a n = A247971 (n + 1)

end A247971

/-!
# A247972: Numbers k such that A247971(k+1) = A247971(k).

The programs for A247972, the canonical program `A247972.P1506214924061998001` is in `Seq.B003.C004`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247972 has offset 1).

The definition of A247972 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 200 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247972.P1506214924061998001

`A247971(a(n-1)+5)+n` with `a(0)=5`

The canonical program, it is in `Seq.B003.C004`.
-/

namespace A247972

/-- `A247971(a(n-1)+5)+n` -/
def P1506214924061998001.Spec : Prop :=
  ∀ n, P1506214924061998001.a n = A247972 (n + 1)

theorem P1506214924061998001.correct : P1506214924061998001.Spec := by
  intro n
  simp only [A247972, Nat.add_sub_cancel]

end A247972

/-! ## A247972.P6748297707431021410

`∑[and(5, A257828(n+1))]`
-/

namespace A247972.P6748297707431021410
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.land 5 (A257828 (n + 1))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247972.P6748297707431021410

namespace A247972

/-- `∑[and(5, A257828(n+1))]` -/
def P6748297707431021410.Spec : Prop :=
  ∀ n, P6748297707431021410.a n = A247972 (n + 1)

end A247972

/-! ## A247972.P4688410966678115303

`∑[A164360(A051870(n))]`
-/

namespace A247972.P4688410966678115303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164360 (A051870 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247972.P4688410966678115303

namespace A247972

/-- `∑[A164360(A051870(n))]` -/
def P4688410966678115303.Spec : Prop :=
  ∀ n, P4688410966678115303.a n = A247972 (n + 1)

end A247972

/-! ## A247972.P1360238274894114021

`∑[A161376(A080856(n))]`
-/

namespace A247972.P1360238274894114021
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A161376 (A080856 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247972.P1360238274894114021

namespace A247972

/-- `∑[A161376(A080856(n))]` -/
def P1360238274894114021.Spec : Prop :=
  ∀ n, P1360238274894114021.a n = A247972 (n + 1)

end A247972

/-! ## A247972.P1194663840407321830

`∑[A164360(A139277(n))]`
-/

namespace A247972.P1194663840407321830
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A164360 (A139277 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247972.P1194663840407321830

namespace A247972

/-- `∑[A164360(A139277(n))]` -/
def P1194663840407321830.Spec : Prop :=
  ∀ n, P1194663840407321830.a n = A247972 (n + 1)

end A247972

/-!
# A247973: Least k such that Pi - (4*k+2)/v(2*k+2)^2 < 1/n, where the sequence v is defined in Comments.

The programs for A247973, there is no canonical definition to state claims against.
-/

/-! ## A247973.P16831629096768962198

`floor((atan(10)+n)*atan(1))`
-/

namespace A247973.P16831629096768962198
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(Real.arctan (10 : ℝ) + (n : ℝ)) * Real.arctan (1 : ℝ)⌋

end

end A247973.P16831629096768962198

/-! ## A247973.P11940704272371516947

`ceil((acot(5)+n)*acot(1))`
-/

namespace A247973.P11940704272371516947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.acot (5 : ℝ) + (n : ℝ)) * SequenceMachineLib.acot (1 : ℝ)⌉

end

end A247973.P11940704272371516947

/-! ## A247973.P12383055894803016421

`round((atan(atan(2))+n)*atan(1))`
-/

namespace A247973.P12383055894803016421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((Real.arctan (Real.arctan (2 : ℝ)) + (n : ℝ)) * Real.arctan (1 : ℝ))

end

end A247973.P12383055894803016421

/-! ## A247973.P5853931799907716615

`floor((acot(acot(10))+n)*acot(1))`
-/

namespace A247973.P5853931799907716615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(SequenceMachineLib.acot (SequenceMachineLib.acot (10 : ℝ)) + (n : ℝ)) * SequenceMachineLib.acot (1 : ℝ)⌋

end

end A247973.P5853931799907716615

/-! ## A247973.P15878779279052624294

`ceil((n-1)/root(7, 8))+1`
-/

namespace A247973.P15878779279052624294
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈((n : ℤ) - 1 : ℝ) / (7 : ℝ) ^ (1 / (8 : ℝ))⌉ + 1

end

end A247973.P15878779279052624294

/-! ## A247973.P5357339892168856995

`round((n+1-acot(6))*acot(1))`
-/

namespace A247973.P5357339892168856995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (((n + 1 : ℝ) - SequenceMachineLib.acot (6 : ℝ)) * SequenceMachineLib.acot (1 : ℝ))

end

end A247973.P5357339892168856995

/-! ## A247973.P6470902683982194957

`∑[val(Δ[A005206(23*n)], 2)]`
-/

namespace A247973.P6470902683982194957
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A005206 (23 * n)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.valuation (f2 (n + 1) - f2 n).toNat 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247973.P6470902683982194957

/-!
# A247974: Numbers k such that A247973(k+1) = A247973(k).

The programs for A247974, there is no canonical definition to state claims against.
-/

/-! ## A247974.P15398275720569778647

`floor((5*n+1)*sqrt(3))-4*n`
-/

namespace A247974.P15398275720569778647
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(5 * n + 1 : ℝ) * Real.sqrt (3 : ℝ)⌋ - (4 * n : ℤ)

end

end A247974.P15398275720569778647

/-! ## A247974.P2176240804943140353

`ceil(A003512(5*n+1)/4)`
-/

namespace A247974.P2176240804943140353
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A003512 (5 * n + 1) : ℚ) / 4⌉

end

end A247974.P2176240804943140353

/-! ## A247974.P7912754770703366195

`round((A180123(5*n+1)+2)/4)`
-/

namespace A247974.P7912754770703366195
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway ((A180123 (5 * n + 1) + 2 : ℚ) / 4)

end

end A247974.P7912754770703366195

/-! ## A247974.P8414538564232269607

`A276571(A069128(n+1))`
-/

namespace A247974.P8414538564232269607
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276571 (A069128 (n + 1)).toNat

end

end A247974.P8414538564232269607

/-! ## A247974.P1741510803784023995

`A003059(A144312(n)+(3*n+1)²)`
-/

namespace A247974.P1741510803784023995
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A003059 (A144312 n + ((3 * n + 1) ^ 2 : ℤ)).toNat

end

end A247974.P1741510803784023995

/-!
# A247976: Triangle read by rows: T(n,k) generated by m-gon expansions in the case of odd m with "vertex to vertex" version or even m with "vertex to side" version. (See comment for details.)

The programs for A247976, there is no canonical definition to state claims against.
-/

/-! ## A247976.P10156985204314399953

`A334745(Δ[n²])`
-/

namespace A247976.P10156985204314399953
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A334745 ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat

end

end A247976.P10156985204314399953

/-! ## A247976.P15432126512565975335

`A089242(A118933(n))`
-/

namespace A247976.P15432126512565975335
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089242 (A118933 n).toNat

end

end A247976.P15432126512565975335

/-! ## A247976.P17630928187191405018

`A078734(A118933(n))`
-/

namespace A247976.P17630928187191405018
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A078734 (A118933 n).toNat

end

end A247976.P17630928187191405018

/-! ## A247976.P13843963167491414121

`A001511(A118933(n))`
-/

namespace A247976.P13843963167491414121
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001511 (A118933 n).toNat

end

end A247976.P13843963167491414121

/-! ## A247976.P3753798900399494164

`A115579(A101258(n+1))`
-/

namespace A247976.P3753798900399494164
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115579 (A101258 (n + 1)).toNat

end

end A247976.P3753798900399494164

/-!
# A247977: If n = 1 or prime, then a(n) = 0; otherwise, if n is a preprime of k-th kind, then a(n) = k.

The programs for A247977, there is no canonical definition to state claims against.
-/

/-! ## A247977.P279638756631094238

`A000014(A053475(n+1)%A128165(2*n+1))`
-/

namespace A247977.P279638756631094238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000014 (Int.tmod (A053475 (n + 1)) (A128165 (2 * n + 1))).toNat

end

end A247977.P279638756631094238

/-! ## A247977.P2356401357510595746

`A002635(A332294(3*n+5))%A332294(n+1)`
-/

namespace A247977.P2356401357510595746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A002635 (A332294 (3 * n + 5)).toNat) (A332294 (n + 1))

end

end A247977.P2356401357510595746

/-! ## A247977.P2438825937304429510

`A355150(((n-(n+1)/∏{p}[n+1, #]*∏{p}[n+1, #-1])%(n+1))²²)`
-/

namespace A247977.P2438825937304429510
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355150 ((Int.tmod (SequenceMachineLib.roundAway ((n : ℚ) - (n + 1 : ℚ) / ((∏ p ∈ Nat.primeFactors (f1 n), p : ℕ) : ℚ) * ((∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1) : ℤ) : ℚ))) (n + 1 : ℤ) ^ 2) ^ 2).toNat

end

end A247977.P2438825937304429510

/-! ## A247977.P5138323655400227517

`A352513(A353645(n+1)²)`
-/

namespace A247977.P5138323655400227517
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A352513 (A353645 (n + 1) ^ 2).toNat

end

end A247977.P5138323655400227517

/-!
# A247978: Number of permutations of [n] that have no prime fixed points.

The programs for A247978, there is no canonical definition to state claims against.
-/

/-! ## A247978.P6900343401842236027

`A068106(A055998(n)-A095117(n))`
-/

namespace A247978.P6900343401842236027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068106 (A055998 n - A095117 n).toNat

end

end A247978.P6900343401842236027

/-! ## A247978.P10483249559353946716

`A047920(A230980(n)+∑[n])`
-/

namespace A247978.P10483249559353946716
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047920 (A230980 n + ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat

end

end A247978.P10483249559353946716

/-! ## A247978.P8227571173800001855

`A116854(C(n+2, 2)-A230980(n))`
-/

namespace A247978.P8227571173800001855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116854 ((Nat.choose (n + 2) 2 : ℤ) - A230980 n).toNat

end

end A247978.P8227571173800001855

/-!
# A247979: Numbers of the form x^2 + 7y^2 with x, y integers, or x^2/4 + 7y^2/4 with x, y odd integers.

The programs for A247979, there is no canonical definition to state claims against.
-/

/-! ## A247979.P1845519046222350205

`∪[A035248(1+n), A059721(n)]`
-/

namespace A247979.P1845519046222350205
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059721 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P1845519046222350205

/-! ## A247979.P15865443213257432916

`∪[A035248(1+n), A064322(n)]`
-/

namespace A247979.P15865443213257432916
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A064322 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P15865443213257432916

/-! ## A247979.P12049788383341613519

`∪[A035248(n+1), A068325(n)]`
-/

namespace A247979.P12049788383341613519
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A068325 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P12049788383341613519

/-! ## A247979.P5929641549616672908

`∪[A035248(n+1), A089893(n)]`
-/

namespace A247979.P5929641549616672908
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089893 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P5929641549616672908

/-! ## A247979.P10124012112741981062

`∪[A035248(n+1), A094623(n)]`
-/

namespace A247979.P10124012112741981062
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A094623 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P10124012112741981062

/-! ## A247979.P14460235218634870143

`∪[A035248(n+1), A110301(n)]`
-/

namespace A247979.P14460235218634870143
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A110301 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P14460235218634870143

/-! ## A247979.P16980401613963456813

`∪[A035248(n+1), A170930(n)]`
-/

namespace A247979.P16980401613963456813
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A170930 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P16980401613963456813

/-! ## A247979.P1189191168801750273

`∪[A035248(n+1), A179097(n)]`
-/

namespace A247979.P1189191168801750273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179097 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P1189191168801750273

/-! ## A247979.P10002716641893960233

`∪[A035248(n+1), A274203(n)]`
-/

namespace A247979.P10002716641893960233
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274203 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P10002716641893960233

/-! ## A247979.P18154324705043130942

`∪[A035248(n+1), A275916(n)]`
-/

namespace A247979.P18154324705043130942
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035248 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275916 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247979.P18154324705043130942

/-!
# A247980: Least prime whose square contributes to A234429.

The programs for A247980, there is no canonical definition to state claims against.
-/

/-! ## A247980.P6079741063094662454

`p?[∑[A048766(A121875(n+1))]]`
-/

namespace A247980.P6079741063094662454
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A048766 (A121875 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247980.P6079741063094662454

/-! ## A247980.P9986622176690043078

`p?[∑[A103631(A304065(n+1))]]`
-/

namespace A247980.P9986622176690043078
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103631 (A304065 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247980.P9986622176690043078

/-! ## A247980.P8303630715893423889

`record[p?[A193738(A035447(n+1))]]`
-/

namespace A247980.P8303630715893423889
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A193738 (A035447 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247980.P8303630715893423889

/-! ## A247980.P10449007145558426610

`p?[A184486(n+1)*A242784(n)]`
-/

namespace A247980.P10449007145558426610
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A184486 (n + 1) * A242784 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247980.P10449007145558426610

/-! ## A247980.P7213076385262089924

`A382151(∑[A272620(n+1)])`
-/

namespace A247980.P7213076385262089924
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A272620 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A382151 (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A247980.P7213076385262089924

/-!
# A247981: Primes dividing nonzero terms in A003095: the iterates of x^2 + 1 starting at 0.

The programs for A247981, there is no canonical definition to state claims against.
-/

/-! ## A247981.P401483985869563786

`p?[A328700(n+1)]`
-/

namespace A247981.P401483985869563786
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247981.P401483985869563786

/-! ## A247981.P18126046146486274823

`p?[record[A328700(A263131(n))]]`
-/

namespace A247981.P18126046146486274823
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (A263131 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A247981.P18126046146486274823

/-! ## A247981.P10647318416374439943

`∩[A002313(n+1), A328700(n+1)]`
-/

namespace A247981.P10647318416374439943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002313 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P10647318416374439943

/-! ## A247981.P6753509152652319003

`∩[A055025(n+1), A328700(n+1)]`
-/

namespace A247981.P6753509152652319003
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055025 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P6753509152652319003

/-! ## A247981.P4188556761364595349

`∩[A328700(n+1), A372953(n+1)]`
-/

namespace A247981.P4188556761364595349
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A372953 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P4188556761364595349

/-! ## A247981.P3412727989785393802

`∩[A109515(n+1), A328700(n+1)]`
-/

namespace A247981.P3412727989785393802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A109515 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P3412727989785393802

/-! ## A247981.P11790231010579365744

`∩[A266987(n+1), A328700(n+1)]`
-/

namespace A247981.P11790231010579365744
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266987 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P11790231010579365744

/-! ## A247981.P15056758011987675303

`∩[A042998(n+1), A328700(n+1)]`
-/

namespace A247981.P15056758011987675303
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A042998 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P15056758011987675303

/-! ## A247981.P17310223624882225544

`∩[A045352(n+1), A328700(n+1)]`
-/

namespace A247981.P17310223624882225544
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045352 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P17310223624882225544

/-! ## A247981.P2008429986370050972

`∩[A009087(n+1), A328700(n+1)]`
-/

namespace A247981.P2008429986370050972
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P2008429986370050972

/-! ## A247981.P3275301267707371313

`∩[A270617(n+1), A328700(n+1)]`
-/

namespace A247981.P3275301267707371313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A270617 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P3275301267707371313

/-! ## A247981.P5846115097395865069

`∩[A218582(n+1), A328700(n+1)]`
-/

namespace A247981.P5846115097395865069
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A218582 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P5846115097395865069

/-! ## A247981.P9917164887918952583

`∩[A049585(n+1), A328700(n+1)]`
-/

namespace A247981.P9917164887918952583
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049585 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P9917164887918952583

/-! ## A247981.P13840007647688371557

`∩[A257974(n+1), A328700(n+1)]`
-/

namespace A247981.P13840007647688371557
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A257974 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A328700 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247981.P13840007647688371557

/-!
# A247982: Number of inequivalent expressions involving n operands, ignoring sign.

The programs for A247982, there is no canonical definition to state claims against.
-/

/-! ## A247982.P4734567011793494683

`A182173(n+1)/2`
-/

namespace A247982.P4734567011793494683
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A182173 (n + 1) : ℚ) / 2

end

end A247982.P4734567011793494683

/-! ## A247982.P14842078346611487207

`record[ratio[A182173(A193592(n))]]`
-/

namespace A247982.P14842078346611487207
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182173 (A193592 n).toNat

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (f2 (n + 1) : ℚ) / (f2 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247982.P14842078346611487207

/-!
# A247983: Least number k such that log(2) - sum{1/(h*2^h), h=1..k} < 1/2^n.

The programs for A247983, the canonical program `A247983.P8134126417916782166` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247983 has offset 1).

The definition of A247983 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247983.P2675532963219050382

`fp[floor(log2(n+1)+n)]`
-/

namespace A247983.P2675532963219050382
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.logb 2 (n + 1 : ℝ) + (n : ℝ)⌋

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0

end

end A247983.P2675532963219050382

namespace A247983

/-- `fp[floor(log2(n+1)+n)]` -/
def P2675532963219050382.Spec : Prop :=
  ∀ n, (P2675532963219050382.a n : ℤ) = A247983 (n + 1)

end A247983

/-! ## A247983.P6452425015799015539

`∑[char[floor(log2(1+n))+n]]`
-/

namespace A247983.P6452425015799015539
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (1 + n) + n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247983.P6452425015799015539

namespace A247983

/-- `∑[char[floor(log2(1+n))+n]]` -/
def P6452425015799015539.Spec : Prop :=
  ∀ n, (P6452425015799015539.a n : ℤ) = A247983 (n + 1)

end A247983

/-! ## A247983.P8134126417916782166

`1+n-floor(log2(a(n-1)+1))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247983

/-- `1+n-floor(log2(a(n-1)+1))` -/
def P8134126417916782166.Spec : Prop :=
  ∀ n, P8134126417916782166.a n = A247983 (n + 1)

theorem P8134126417916782166.correct : P8134126417916782166.Spec := by
  intro n
  simp only [A247983, Nat.add_sub_cancel]

end A247983

/-! ## A247983.P5482746772697191082

`n+1-fp[2^(n+1)+n-1]`
-/

namespace A247983.P5482746772697191082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) + ((n : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - (SequenceMachineLib.nth (fun j => (n : ℤ) < f1 j) 0 : ℤ)

end

end A247983.P5482746772697191082

namespace A247983

/-- `n+1-fp[2^(n+1)+n-1]` -/
def P5482746772697191082.Spec : Prop :=
  ∀ n, P5482746772697191082.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P1040851300970178623

`row(∑[ceil(∪[2*n+1, 2^n]/2)])`
-/

namespace A247983.P1040851300970178623
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(SequenceMachineLib.nth (fun x => (∃ j, f2 j = x) ∨ ∃ j, f3 j = x) n : ℚ) / 2⌉

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (∑ j ∈ Finset.range (n + 1), f1 j).toNat

end

end A247983.P1040851300970178623

namespace A247983

/-- `row(∑[ceil(∪[2*n+1, 2^n]/2)])` -/
def P1040851300970178623.Spec : Prop :=
  ∀ n, (P1040851300970178623.a n : ℤ) = A247983 (n + 1)

end A247983

/-! ## A247983.P11482447996727072631

`comp[2*comp[xor(n+1, n)]]-a(n-1)` with `a(0)=1`
-/

namespace A247983.P11482447996727072631
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor (n + 1) n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - a (n - 1)

end

end A247983.P11482447996727072631

namespace A247983

/-- `comp[2*comp[xor(n+1, n)]]-a(n-1)` -/
def P11482447996727072631.Spec : Prop :=
  ∀ n, P11482447996727072631.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P11083133399004956510

`row(A006697(n))`
-/

namespace A247983.P11083133399004956510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triRow (A006697 n).toNat

end

end A247983.P11083133399004956510

namespace A247983

/-- `row(A006697(n))` -/
def P11083133399004956510.Spec : Prop :=
  ∀ n, (P11083133399004956510.a n : ℤ) = A247983 (n + 1)

end A247983

/-! ## A247983.P14049462975550517915

`A103354(3+n)-1`
-/

namespace A247983.P14049462975550517915
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103354 (3 + n) - 1

end

end A247983.P14049462975550517915

namespace A247983

/-- `A103354(3+n)-1` -/
def P14049462975550517915.Spec : Prop :=
  ∀ n, P14049462975550517915.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P12698347513860220811

`Δ[A006697(n+1)]-1`
-/

namespace A247983.P12698347513860220811
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006697 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - 1

end

end A247983.P12698347513860220811

namespace A247983

/-- `Δ[A006697(n+1)]-1` -/
def P12698347513860220811.Spec : Prop :=
  ∀ n, P12698347513860220811.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P12177475556561383700

`n-A059939(a(n-1))` with `a(0)=1`
-/

namespace A247983.P12177475556561383700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  (n : ℤ) - A059939 (a (n - 1)).toNat

end

end A247983.P12177475556561383700

namespace A247983

/-- `n-A059939(a(n-1))` -/
def P12177475556561383700.Spec : Prop :=
  ∀ n, P12177475556561383700.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P3930468611927001905

`n+1-∑[char[∑[A155559(n)+1]]]`
-/

namespace A247983.P3930468611927001905
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A155559 n + 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A247983.P3930468611927001905

namespace A247983

/-- `n+1-∑[char[∑[A155559(n)+1]]]` -/
def P3930468611927001905.Spec : Prop :=
  ∀ n, P3930468611927001905.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P6841897711434169626

`A043529(a(n-1))+a(n-2)` with `a(0)=1, a(1)=1`
-/

namespace A247983.P6841897711434169626
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 1] fun n a =>
  A043529 (a (n - 1)).toNat + a (n - 2)

end

end A247983.P6841897711434169626

namespace A247983

/-- `A043529(a(n-1))+a(n-2)` -/
def P6841897711434169626.Spec : Prop :=
  ∀ n, P6841897711434169626.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P13616024237258488320

`∑[char[∑[A014963(2*(n+1)+2)]]]+1`
-/

namespace A247983.P13616024237258488320
noncomputable section

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014963 (2 * (n + 1) + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247983.P13616024237258488320

namespace A247983

/-- `∑[char[∑[A014963(2*(n+1)+2)]]]+1` -/
def P13616024237258488320.Spec : Prop :=
  ∀ n, (P13616024237258488320.a n : ℤ) = A247983 (n + 1)

end A247983

/-! ## A247983.P15758784702378902059

`abs(∑[char[A000225(n+1)+n]]-1-n)`
-/

namespace A247983.P15758784702378902059
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000225 (n + 1) + (n : ℤ)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = (n : ℤ) then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ) - 1 - (n : ℤ)|

end

end A247983.P15758784702378902059

namespace A247983

/-- `abs(∑[char[A000225(n+1)+n]]-1-n)` -/
def P15758784702378902059.Spec : Prop :=
  ∀ n, P15758784702378902059.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P1667115647985311909

`A116921(A088948(n+2))`
-/

namespace A247983.P1667115647985311909
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116921 (A088948 (n + 2)).toNat

end

end A247983.P1667115647985311909

namespace A247983

/-- `A116921(A088948(n+2))` -/
def P1667115647985311909.Spec : Prop :=
  ∀ n, P1667115647985311909.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P16335004034045682267

`A004526(record[A080541(n+2)])`
-/

namespace A247983.P16335004034045682267
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080541 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A247983.P16335004034045682267

namespace A247983

/-- `A004526(record[A080541(n+2)])` -/
def P16335004034045682267.Spec : Prop :=
  ∀ n, P16335004034045682267.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P3687136072710029890

`∑[A267442(∑[A267442(n)])]+1`
-/

namespace A247983.P3687136072710029890
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267442 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267442 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j + 1

end

end A247983.P3687136072710029890

namespace A247983

/-- `∑[A267442(∑[A267442(n)])]+1` -/
def P3687136072710029890.Spec : Prop :=
  ∀ n, P3687136072710029890.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P18244640186370731896

`n+1-A029837(A006949(n+2))`
-/

namespace A247983.P18244640186370731896
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n + 1 : ℤ) - A029837 (A006949 (n + 2)).toNat

end

end A247983.P18244640186370731896

namespace A247983

/-- `n+1-A029837(A006949(n+2))` -/
def P18244640186370731896.Spec : Prop :=
  ∀ n, P18244640186370731896.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P2113707955205805790

`A103354(n+1+Δ[A103354(n+2)])`
-/

namespace A247983.P2113707955205805790
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103354 (n + 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103354 ((n + 1 : ℤ) + (f1 (n + 1) - f1 n)).toNat

end

end A247983.P2113707955205805790

namespace A247983

/-- `A103354(n+1+Δ[A103354(n+2)])` -/
def P2113707955205805790.Spec : Prop :=
  ∀ n, P2113707955205805790.a n = A247983 (n + 1)

end A247983

/-! ## A247983.P8175111416815906604

`A293137(A002984(n))`
-/

namespace A247983.P8175111416815906604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A293137 (A002984 n).toNat

end

end A247983.P8175111416815906604

namespace A247983

/-- `A293137(A002984(n))` -/
def P8175111416815906604.Spec : Prop :=
  ∀ n, P8175111416815906604.a n = A247983 (n + 1)

end A247983

/-!
# A247984: Constant terms of congruences derived from a permutation polynomial motivated by generalized quadrangles.

The programs for A247984, the canonical program `A247984.P15958932547498070819` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247984 has offset 1).

The definition of A247984 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 332 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247984.P683090108469111521

`2*(A000079(n)+n*A090192(n))`
-/

namespace A247984.P683090108469111521
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (A000079 n + (n : ℤ) * A090192 n)

end

end A247984.P683090108469111521

namespace A247984

/-- `2*(A000079(n)+n*A090192(n))` -/
def P683090108469111521.Spec : Prop :=
  ∀ n, P683090108469111521.a n = A247984 (n + 1)

end A247984

/-! ## A247984.P4079722119077113760

`A000079(n+1)+n*A104624(n+1)`
-/

namespace A247984.P4079722119077113760
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) + (n : ℤ) * A104624 (n + 1)

end

end A247984.P4079722119077113760

namespace A247984

/-- `A000079(n+1)+n*A104624(n+1)` -/
def P4079722119077113760.Spec : Prop :=
  ∀ n, P4079722119077113760.a n = A247984 (n + 1)

end A247984

/-! ## A247984.P9528556030198281562

`A000079(n+1)+n*A182122(n+1)`
-/

namespace A247984.P9528556030198281562
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000079 (n + 1) + (n : ℤ) * A182122 (n + 1)

end

end A247984.P9528556030198281562

namespace A247984

/-- `A000079(n+1)+n*A182122(n+1)` -/
def P9528556030198281562.Spec : Prop :=
  ∀ n, P9528556030198281562.a n = A247984 (n + 1)

end A247984

/-! ## A247984.P5768865945847714111

`A016116(2*(n+1))+n*A182122(n+1)`
-/

namespace A247984.P5768865945847714111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016116 (2 * (n + 1)) + (n : ℤ) * A182122 (n + 1)

end

end A247984.P5768865945847714111

namespace A247984

/-- `A016116(2*(n+1))+n*A182122(n+1)` -/
def P5768865945847714111.Spec : Prop :=
  ∀ n, P5768865945847714111.a n = A247984 (n + 1)

end A247984

/-! ## A247984.P62541306377479690

`2*n*A182492(2*n+1)+A000079(n+1)`
-/

namespace A247984.P62541306377479690
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 * n : ℤ) * A182492 (2 * n + 1) + A000079 (n + 1)

end

end A247984.P62541306377479690

namespace A247984

/-- `2*n*A182492(2*n+1)+A000079(n+1)` -/
def P62541306377479690.Spec : Prop :=
  ∀ n, P62541306377479690.a n = A247984 (n + 1)

end A247984

/-! ## A247984.P15958932547498070819

`A307768(n+1)+A007877(n+1)*A063886(n+1)`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A247984

/-- `A307768(n+1)+A007877(n+1)*A063886(n+1)` -/
def P15958932547498070819.Spec : Prop :=
  ∀ n, P15958932547498070819.a n = A247984 (n + 1)

theorem P15958932547498070819.correct : P15958932547498070819.Spec := by
  intro n
  simp only [A247984, Nat.add_sub_cancel]

end A247984

/-! ## A247984.P3440743294514063321

`∪[A246800(n+1), A004171(n)]`
-/

namespace A247984.P3440743294514063321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A246800 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004171 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A247984.P3440743294514063321

namespace A247984

/-- `∪[A246800(n+1), A004171(n)]` -/
def P3440743294514063321.Spec : Prop :=
  ∀ n, (P3440743294514063321.a n : ℤ) = A247984 (n + 1)

end A247984

/-! ## A247984.P16870996607189681646

`∑{#}[floor(n/2), (-1)^#*C(n+1, #)*C(2*(n+1)-2*#, n+1)]`
-/

namespace A247984.P16870996607189681646
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(n : ℚ) / 2⌋

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f1 n + 1).toNat, (-1) ^ k * (Nat.choose (n + 1) k : ℤ) * (Nat.choose ((2 * (n + 1) : ℤ) - (2 * k : ℤ)).toNat (n + 1) : ℤ)

end

end A247984.P16870996607189681646

namespace A247984

/-- `∑{#}[floor(n/2), (-1)^#*C(n+1, #)*C(2*(n+1)-2*#, n+1)]` -/
def P16870996607189681646.Spec : Prop :=
  ∀ n, P16870996607189681646.a n = A247984 (n + 1)

end A247984

/-!
# A247985: Least number k such that product{(k^2 + h)/(k^2 - h), h = 1..k} - e < 1/n.

The programs for A247985, the canonical program `A247985.P4213963176088263953` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247985 has offset 1).

The definition of A247985 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247985.P4213963176088263953

`A002264(A121384(3*(1+n))+4)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A247985

/-- `A002264(A121384(3*(1+n))+4)` -/
def P4213963176088263953.Spec : Prop :=
  ∀ n, P4213963176088263953.a n = A247985 (n + 1)

theorem P4213963176088263953.correct : P4213963176088263953.Spec := by
  intro n
  simp only [A247985, Nat.add_sub_cancel]

end A247985

/-! ## A247985.P17473010389204917950

`floor(abs(A022843(3*(n+1))-A022843(n))/2)`
-/

namespace A247985.P17473010389204917950
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(|A022843 (3 * (n + 1)) - A022843 n| : ℚ) / 2⌋

end

end A247985.P17473010389204917950

namespace A247985

/-- `floor(abs(A022843(3*(n+1))-A022843(n))/2)` -/
def P17473010389204917950.Spec : Prop :=
  ∀ n, P17473010389204917950.a n = A247985 (n + 1)

end A247985

/-! ## A247985.P653217852241094503

`A004526(A022843(3*(n+1))-A022843(n))`
-/

namespace A247985.P653217852241094503
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004526 (A022843 (3 * (n + 1)) - A022843 n).toNat

end

end A247985.P653217852241094503

namespace A247985

/-- `A004526(A022843(3*(n+1))-A022843(n))` -/
def P653217852241094503.Spec : Prop :=
  ∀ n, P653217852241094503.a n = A247985 (n + 1)

end A247985

/-! ## A247985.P863915867075089111

`A123108(A022843(3*(n+1))-A022843(n))`
-/

namespace A247985.P863915867075089111
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A123108 (A022843 (3 * (n + 1)) - A022843 n).toNat

end

end A247985.P863915867075089111

namespace A247985

/-- `A123108(A022843(3*(n+1))-A022843(n))` -/
def P863915867075089111.Spec : Prop :=
  ∀ n, P863915867075089111.a n = A247985 (n + 1)

end A247985

/-! ## A247985.P16236855236772450675

`A276611(A299646(n+1))`
-/

namespace A247985.P16236855236772450675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A276611 (A299646 (n + 1)).toNat

end

end A247985.P16236855236772450675

namespace A247985

/-- `A276611(A299646(n+1))` -/
def P16236855236772450675.Spec : Prop :=
  ∀ n, P16236855236772450675.a n = A247985 (n + 1)

end A247985

/-!
# A247986: Numbers k such that A247985(k+1) - A247985(k) = 2.

The programs for A247986, the canonical program `A247986.P2801688241050222513` is in `Seq.B001.C010`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247986 has offset 1).

The definition of A247986 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 400 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247986.P5095053186238481202

`floor(sqrt(7/5)*A016789(n))`
-/

namespace A247986.P5095053186238481202
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊Real.sqrt ((7 : ℚ) / 5 : ℝ) * (A016789 n : ℝ)⌋

end

end A247986.P5095053186238481202

namespace A247986

/-- `floor(sqrt(7/5)*A016789(n))` -/
def P5095053186238481202.Spec : Prop :=
  ∀ n, P5095053186238481202.a n = A247986 (n + 1)

end A247986

/-! ## A247986.P2801688241050222513

`floor(A098005(2+3*n)/3)`

The canonical program, it is in `Seq.B001.C010`.
-/

namespace A247986

/-- `floor(A098005(2+3*n)/3)` -/
def P2801688241050222513.Spec : Prop :=
  ∀ n, P2801688241050222513.a n = A247986 (n + 1)

theorem P2801688241050222513.correct : P2801688241050222513.Spec := by
  intro n
  simp only [A247986, Nat.add_sub_cancel]

end A247986

/-! ## A247986.P3300036704664509666

`∩[A191103(n+1)-1, A191104(n+1)]`
-/

namespace A247986.P3300036704664509666
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191103 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191104 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A247986.P3300036704664509666

namespace A247986

/-- `∩[A191103(n+1)-1, A191104(n+1)]` -/
def P3300036704664509666.Spec : Prop :=
  ∀ n, (P3300036704664509666.a n : ℤ) = A247986 (n + 1)

end A247986

/-! ## A247986.P7276274312909541611

`A191104(lt[n+1, Δ[A191104(n+1)]+n]+1)`
-/

namespace A247986.P7276274312909541611
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191104 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (n + 1) - f3 n + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A191104 (SequenceMachineLib.nth (fun j => (f1 j : ℤ) < f2 j) n + 1)

end

end A247986.P7276274312909541611

namespace A247986

/-- `A191104(lt[n+1, Δ[A191104(n+1)]+n]+1)` -/
def P7276274312909541611.Spec : Prop :=
  ∀ n, P7276274312909541611.a n = A247986 (n + 1)

end A247986

/-! ## A247986.P3310724576135992401

`eq[1, A190893(n+1)+A190893(A028310(n))]`
-/

namespace A247986.P3310724576135992401
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190893 (n + 1) + A190893 (A028310 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247986.P3310724576135992401

namespace A247986

/-- `eq[1, A190893(n+1)+A190893(A028310(n))]` -/
def P3310724576135992401.Spec : Prop :=
  ∀ n, (P3310724576135992401.a n : ℤ) = A247986 (n + 1)

end A247986

/-! ## A247986.P7188045807792192743

`lt[A190893(n+1), A190893(A190893(n+1)+n)]`
-/

namespace A247986.P7188045807792192743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190893 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190893 (A190893 (n + 1) + (n : ℤ)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n

end

end A247986.P7188045807792192743

namespace A247986

/-- `lt[A190893(n+1), A190893(A190893(n+1)+n)]` -/
def P7188045807792192743.Spec : Prop :=
  ∀ n, (P7188045807792192743.a n : ℤ) = A247986 (n + 1)

end A247986

/-! ## A247986.P10115221379265425657

`record[(A247987(n+1)+1)%A247987(n+2)]`
-/

namespace A247986.P10115221379265425657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247987 (n + 1) + 1) (A247987 (n + 2))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247986.P10115221379265425657

namespace A247986

/-- `record[(A247987(n+1)+1)%A247987(n+2)]` -/
def P10115221379265425657.Spec : Prop :=
  ∀ n, P10115221379265425657.a n = A247986 (n + 1)

end A247986

/-! ## A247986.P15839318792646218676

`eq[1, A190893(n+1)+A190893(A233583(n+1))]`
-/

namespace A247986.P15839318792646218676
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A190893 (n + 1) + A190893 (A233583 (n + 1)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A247986.P15839318792646218676

namespace A247986

/-- `eq[1, A190893(n+1)+A190893(A233583(n+1))]` -/
def P15839318792646218676.Spec : Prop :=
  ∀ n, (P15839318792646218676.a n : ℤ) = A247986 (n + 1)

end A247986

/-!
# A247987: Numbers k such that A247985(k+1) - A247985(k) = 3.

The programs for A247987, the canonical program `A247987.P17348313454201304445` is in `Seq.B002.C005`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247987 has offset 1).

The definition of A247987 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247987.P17348313454201304445

`comp[A247986(1+n)-1]+1`

The canonical program, it is in `Seq.B002.C005`.
-/

namespace A247987

/-- `comp[A247986(1+n)-1]+1` -/
def P17348313454201304445.Spec : Prop :=
  ∀ n, (P17348313454201304445.a n : ℤ) = A247987 (n + 1)

theorem P17348313454201304445.correct : P17348313454201304445.Spec := by
  intro n
  simp only [A247987, Nat.add_sub_cancel]

end A247987

/-! ## A247987.P15829984529471428430

`comp[∪[A247986(n+1), A367244(n+1)]]`
-/

namespace A247987.P15829984529471428430
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247986 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A367244 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A247987.P15829984529471428430

namespace A247987

/-- `comp[∪[A247986(n+1), A367244(n+1)]]` -/
def P15829984529471428430.Spec : Prop :=
  ∀ n, (P15829984529471428430.a n : ℤ) = A247987 (n + 1)

end A247987

/-! ## A247987.P9921986797918824434

`A070939(A003520(n+4))+n`
-/

namespace A247987.P9921986797918824434
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070939 (A003520 (n + 4)).toNat + (n : ℤ)

end

end A247987.P9921986797918824434

namespace A247987

/-- `A070939(A003520(n+4))+n` -/
def P9921986797918824434.Spec : Prop :=
  ∀ n, P9921986797918824434.a n = A247987 (n + 1)

end A247987

/-! ## A247987.P11438195335329558571

`floor((A088513(2*n+1)/A111710(2*(n+2))+n)*sqrt(2))+1`
-/

namespace A247987.P11438195335329558571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊((A088513 (2 * n + 1) : ℚ) / (A111710 (2 * (n + 2)) : ℚ) + (n : ℚ) : ℝ) * Real.sqrt (2 : ℝ)⌋ + 1

end

end A247987.P11438195335329558571

namespace A247987

/-- `floor((A088513(2*n+1)/A111710(2*(n+2))+n)*sqrt(2))+1` -/
def P11438195335329558571.Spec : Prop :=
  ∀ n, P11438195335329558571.a n = A247987 (n + 1)

end A247987

/-! ## A247987.P15339643335736481099

`ceil(log2(A027600(n+1)-1))`
-/

namespace A247987.P15339643335736481099
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.logb 2 (A027600 (n + 1) - 1 : ℝ)⌉

end

end A247987.P15339643335736481099

namespace A247987

/-- `ceil(log2(A027600(n+1)-1))` -/
def P15339643335736481099.Spec : Prop :=
  ∀ n, P15339643335736481099.a n = A247987 (n + 1)

end A247987

/-!
# A247988: Least number k such that e - k/(k!)^(1/k) < 1/n.

The programs for A247988, there is no canonical definition to state claims against.
-/

/-! ## A247988.P18186667751108274106

`∑[A029837(A065199(3*n+4))+2]`
-/

namespace A247988.P18186667751108274106
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A029837 (A065199 (3 * n + 4)).toNat + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247988.P18186667751108274106

/-! ## A247988.P9148628789910366462

`∑[floor(log2(A214790(3*n+4)))]`
-/

namespace A247988.P9148628789910366462
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.log 2 (A214790 (3 * n + 4)).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247988.P9148628789910366462

/-! ## A247988.P8659738142078138673

`∑[∑[A192977(A048488(n))]]`
-/

namespace A247988.P8659738142078138673
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A192977 (A048488 n).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247988.P8659738142078138673

/-! ## A247988.P8822594299236319680

`∑[A081288(∑[A121032(n+1)])]`
-/

namespace A247988.P8822594299236319680
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A121032 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A081288 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247988.P8822594299236319680

/-! ## A247988.P13434232674417530935

`∑[∑[A266147(A034729(n+1))]]`
-/

namespace A247988.P13434232674417530935
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A266147 (A034729 (n + 1)).toNat

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A247988.P13434232674417530935

/-!
# A247989: Number of length n+5 0..2 arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247989, there is no canonical definition to state claims against.
-/

/-! ## A247989.P15394854743919078970

`A247995(∑[n+2])`
-/

namespace A247989.P15394854743919078970
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A247989.P15394854743919078970

/-! ## A247989.P3518762388691821198

`record[A247995(A000096(A002260(n+1)))]`
-/

namespace A247989.P3518762388691821198
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (A000096 (A002260 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247989.P3518762388691821198

/-! ## A247989.P6391963393142585092

`record[A247995(A000096(A003602(n+1)))]`
-/

namespace A247989.P6391963393142585092
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (A000096 (A003602 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247989.P6391963393142585092

/-! ## A247989.P4393369934162654179

`record[A247995(A000096(A071974(n+1)))]`
-/

namespace A247989.P4393369934162654179
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (A000096 (A071974 (n + 1)).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247989.P4393369934162654179

/-!
# A247990: Number of length n+5 0..3 arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247990, there is no canonical definition to state claims against.
-/

/-! ## A247990.P10980379592558505673

`A247995(∑[n+3]+1)`
-/

namespace A247990.P10980379592558505673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A247990.P10980379592558505673

/-!
# A247991: Number of length n+5 0..4 arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247991, there is no canonical definition to state claims against.
-/

/-! ## A247991.P12425099971575054516

`A247995(∑[n+4]+3)`
-/

namespace A247991.P12425099971575054516
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 4

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (∑ j ∈ Finset.range (n + 1), f1 j + 3)

end

end A247991.P12425099971575054516

/-!
# A247992: Number of length n+5 0..5 arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247992, there is no canonical definition to state claims against.
-/

/-! ## A247992.P5389848695412767554

`A247995(Δ[A264443(n)])`
-/

namespace A247992.P5389848695412767554
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A264443 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (f1 (n + 1) - f1 n).toNat

end

end A247992.P5389848695412767554

/-!
# A247993: Number of length n+5 0..6 arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247993, there is no canonical definition to state claims against.
-/

/-! ## A247993.P966971657194314178

`A247995(A052905(n+3))`
-/

namespace A247993.P966971657194314178
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (A052905 (n + 3)).toNat

end

end A247993.P966971657194314178

/-!
# A247994: Number of length n+5 0..7 arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247994, there is no canonical definition to state claims against.
-/

/-! ## A247994.P16460782267060629392

`A247995(A055999(n+4))`
-/

namespace A247994.P16460782267060629392
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (A055999 (n + 4)).toNat

end

end A247994.P16460782267060629392

/-!
# A247996: Number of length 1+5 0..n arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247996, the canonical program `A247996.P1895179096331798878` is in `Seq.B000.C039`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A247996 has offset 1).

The definition of A247996 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A247996.P1895179096331798878

`ogf((32+204x+364x^2+424x^3+84x^4+332x^5)/(1-6x+14x^2-14x^3+14x^5-14x^6+6x^7-x^8))`

The canonical program, it is in `Seq.B000.C039`.
-/

namespace A247996

/-- `ogf((32+204x+364x^2+424x^3+84x^4+332x^5)/(1-6x+14x^2-14x^3+14x^5-14x^6+6x^7-x^8))` -/
def P1895179096331798878.Spec : Prop :=
  ∀ n, P1895179096331798878.a n = A247996 (n + 1)

theorem P1895179096331798878.correct : P1895179096331798878.Spec := by
  intro n
  simp only [A247996, Nat.add_sub_cancel]

end A247996

/-! ## A247996.P5938843718201231604

`(n+2)^6-A248069(n+1)`
-/

namespace A247996.P5938843718201231604
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2) ^ 6 : ℤ) - A248069 (n + 1)

end

end A247996.P5938843718201231604

namespace A247996

/-- `(n+2)^6-A248069(n+1)` -/
def P5938843718201231604.Spec : Prop :=
  ∀ n, P5938843718201231604.a n = A247996 (n + 1)

/-- Found by the tactic `common_recurrence`. -/
theorem P5938843718201231604.correct : P5938843718201231604.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A247996, Nat.add_sub_cancel, A247996.P5938843718201231604.a, A247996.P1895179096331798878.a, A248069, A248069.P9188883145309991950.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try norm_num
    | m + 8 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [32, 204, 364, 424, 84, 332] [1, -6, 14, -14, 0, 14, -14, 6, -1] [1] [1, -6, 14, -14, 0, 14, -14, 6, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd, show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega, show m + 3 - 1 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega, show m + 5 - 1 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, show m + 8 - 1 = m + 7 by omega, show m + 9 - 1 = m + 8 by omega]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 8) [32, 173, 427, 362, 322, 5, -1] [1, -5, 9, -5, -5, 9, -5, 1] [1, -1] [1, -6, 14, -14, 0, 14, -14, 6, -1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A247996

/-! ## A247996.P8141573616682386073

`A247995(∑[n]+1)`
-/

namespace A247996.P8141573616682386073
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A247996.P8141573616682386073

namespace A247996

/-- `A247995(∑[n]+1)` -/
def P8141573616682386073.Spec : Prop :=
  ∀ n, P8141573616682386073.a n = A247996 (n + 1)

end A247996

/-! ## A247996.P6514815196609575818

`record[A010054(n)*A247995(n+1)]`
-/

namespace A247996.P6514815196609575818
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010054 n * A247995 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247996.P6514815196609575818

namespace A247996

/-- `record[A010054(n)*A247995(n+1)]` -/
def P6514815196609575818.Spec : Prop :=
  ∀ n, P6514815196609575818.a n = A247996 (n + 1)

end A247996

/-! ## A247996.P8436995303213991647

`record[A247995(n+1)/A001498(n)]`
-/

namespace A247996.P8436995303213991647
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A247995 (n + 1) : ℚ) / (A001498 n : ℚ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A247996.P8436995303213991647

namespace A247996

/-- `record[A247995(n+1)/A001498(n)]` -/
def P8436995303213991647.Spec : Prop :=
  ∀ n, P8436995303213991647.a n = (A247996 (n + 1) : ℚ)

end A247996

/-!
# A247997: Number of length 2+5 0..n arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247997, there is no canonical definition to state claims against.
-/

/-! ## A247997.P15894194259406295840

`A247995(∑[n+1]+2)`
-/

namespace A247997.P15894194259406295840
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (∑ j ∈ Finset.range (n + 1), f1 j + 2)

end

end A247997.P15894194259406295840

/-!
# A247998: Number of length 3+5 0..n arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247998, there is no canonical definition to state claims against.
-/

/-! ## A247998.P14137482709160843551

`A247995(∑[n+2]+4)`
-/

namespace A247998.P14137482709160843551
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (∑ j ∈ Finset.range (n + 1), f1 j + 4)

end

end A247998.P14137482709160843551

/-!
# A247999: Number of length 4+5 0..n arrays with no disjoint triples in any consecutive six terms having the same sum.

The programs for A247999, there is no canonical definition to state claims against.
-/

/-! ## A247999.P10290149368468759480

`A247995(A145018(n+4))`
-/

namespace A247999.P10290149368468759480
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A247995 (A145018 (n + 4)).toNat

end

end A247999.P10290149368468759480

