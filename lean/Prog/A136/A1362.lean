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
import Seq.B000.C030
import Seq.B000.C032
import Seq.B000.C035
import Seq.B000.C036
import Seq.B000.C037
import Seq.B000.C038
import Seq.B000.C039
import Seq.B000.C043
import Seq.B000.C044
import Seq.B000.C046
import Seq.B000.C048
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
import Seq.B004.C000
import Seq.B004.C001
import Seq.B004.C002
import Seq.B005.C000
import Seq.B005.C001
import Seq.B005.C002
import Seq.B005.C003
import Seq.B006.C000
import Seq.B006.C001
import Seq.B007.C000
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
import Seq.Opaque.C019
import Seq.Opaque.C020
import Seq.Opaque.C021
import Seq.Opaque.C022
import Seq.Opaque.C023
import Seq.Opaque.C024
import SequenceMachineLib.Triangle
import Tactics.keepers_merged
import Tactics.keepers_merged_references
import Tactics.offset_window_closers
import Tactics.window7_closers_references

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A136201: a(0)=a(1)=a(2)=0, a(3)=1, and a(n) = 2*a(n-1) + 4*a(n-2) - 6*a(n-3) - 3*a(n-4) for n > 3.

The programs for A136201, the canonical program `A136201.P4625389251603505558` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136201 has offset 0).

The definition of A136201 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)+4*a(n-2)-6*a(n-3)-3*a(n-4)` (program `A136201.P4625389251603505558`, by `A136201.P4625389251603505558.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136201.P9347811756809603779

`ogf(x^3/(1-2x-4x^2+6x^3+3x^4))`
-/

namespace A136201.P9347811756809603779
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [0, 0, 0, 1] [1, -2, -4, 6, 3] n

end

end A136201.P9347811756809603779

namespace A136201

/-- `ogf(x^3/(1-2x-4x^2+6x^3+3x^4))` -/
def P9347811756809603779.Spec : Prop :=
  ∀ n, P9347811756809603779.a n = A136201 n

/-- Found by the tactic `generating_function`. -/
theorem P9347811756809603779.correct : P9347811756809603779.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136201, Nat.add_sub_cancel, A136201.P9347811756809603779.a, A136201.P4625389251603505558.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A136201

/-! ## A136201.P4625389251603505558

`2*a(n-1)+4*a(n-2)-6*a(n-3)-3*a(n-4)` with `a(0)=0, a(1)=0, a(2)=0, a(3)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136201

/-- `2*a(n-1)+4*a(n-2)-6*a(n-3)-3*a(n-4)` -/
def P4625389251603505558.Spec : Prop :=
  ∀ n, P4625389251603505558.a n = A136201 n

theorem P4625389251603505558.correct : P4625389251603505558.Spec := by
  intro n
  simp only [A136201]

end A136201

/-! ## A136201.P13908223401397970532

`(A001333(n)-A108411(n))/4`
-/

namespace A136201.P13908223401397970532
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A001333 n - A108411 n : ℚ) / 4

end

end A136201.P13908223401397970532

namespace A136201

/-- `(A001333(n)-A108411(n))/4` -/
def P13908223401397970532.Spec : Prop :=
  ∀ n, P13908223401397970532.a n = (A136201 n : ℚ)

end A136201

/-! ## A136201.P18097130112938703138

`Δ[A137255(n)]-A137255(n)`
-/

namespace A136201.P18097130112938703138
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137255 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n - A137255 n

end

end A136201.P18097130112938703138

namespace A136201

/-- `Δ[A137255(n)]-A137255(n)` -/
def P18097130112938703138.Spec : Prop :=
  ∀ n, P18097130112938703138.a n = A136201 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18097130112938703138.correct : P18097130112938703138.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136201] [A136201.P18097130112938703138.f1, A136201.P18097130112938703138.a, A136201.P4625389251603505558.a] [A137255, A137255.P5591165237171164681.a]

end A136201

/-! ## A136201.P3389978277601568499

`A137255(n+1)%A137255(n)`
-/

namespace A136201.P3389978277601568499
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A137255 (n + 1)) (A137255 n)

end

end A136201.P3389978277601568499

namespace A136201

/-- `A137255(n+1)%A137255(n)` -/
def P3389978277601568499.Spec : Prop :=
  ∀ n, P3389978277601568499.a n = A136201 n

end A136201

/-! ## A136201.P12118249304222402373

`Δ[A137255(n)]%(A137255(n)%A007226(n))`
-/

namespace A136201.P12118249304222402373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137255 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (n + 1) - f1 n) (Int.tmod (A137255 n) (A007226 n))

end

end A136201.P12118249304222402373

namespace A136201

/-- `Δ[A137255(n)]%(A137255(n)%A007226(n))` -/
def P12118249304222402373.Spec : Prop :=
  ∀ n, P12118249304222402373.a n = A136201 n

end A136201

/-!
# A136204: Primes p such that 3p-2 and 3p+2 are primes (see A125272) and its decimal representation ends in 7.

The programs for A136204, there is no canonical definition to state claims against.
-/

/-! ## A136204.P16402831281957660477

`∩[A030432(n+1), A125272(n+1)]`
-/

namespace A136204.P16402831281957660477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P16402831281957660477

/-! ## A136204.P7520579038168361829

`p?[ceil(A074822(n+1)/3)]`
-/

namespace A136204.P7520579038168361829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A074822 (n + 1) : ℚ) / 3⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136204.P7520579038168361829

/-! ## A136204.P3395980107736618657

`∩[A045380(n+1), A125272(n+1)]`
-/

namespace A136204.P3395980107736618657
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P3395980107736618657

/-! ## A136204.P14308112364678065347

`∩[A030432(n+1), A157834(n+1)]`
-/

namespace A136204.P14308112364678065347
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A030432 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P14308112364678065347

/-! ## A136204.P7072446631709004107

`∩[A045380(n+1), A157834(n+1)]`
-/

namespace A136204.P7072446631709004107
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045380 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P7072446631709004107

/-! ## A136204.P17248669881052803872

`∩[A090652(n+1), A125272(n+1)]`
-/

namespace A136204.P17248669881052803872
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090652 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P17248669881052803872

/-! ## A136204.P1095586214492647044

`∩[A045372(n+1), A125272(n+1)]`
-/

namespace A136204.P1095586214492647044
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P1095586214492647044

/-! ## A136204.P15501093147489165490

`∩[A045378(n+1), A125272(n+1)]`
-/

namespace A136204.P15501093147489165490
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P15501093147489165490

/-! ## A136204.P7697938121181790698

`∩[A045372(n+1), A157834(n+1)]`
-/

namespace A136204.P7697938121181790698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045372 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P7697938121181790698

/-! ## A136204.P9948554175034786785

`∩[A045378(n+1), A157834(n+1)]`
-/

namespace A136204.P9948554175034786785
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045378 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P9948554175034786785

/-! ## A136204.P12136093121141812587

`∩[A045371(n+1), A125272(n+1)]`
-/

namespace A136204.P12136093121141812587
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P12136093121141812587

/-! ## A136204.P8291482486927965961

`∩[A045371(n+1), A157834(n+1)]`
-/

namespace A136204.P8291482486927965961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045371 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P8291482486927965961

/-! ## A136204.P1534133331488060863

`∩[A004616(n+1), A125272(n+1)]`
-/

namespace A136204.P1534133331488060863
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004616 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P1534133331488060863

/-! ## A136204.P5529486041177790336

`∩[A125272(n+1), A017353(n)]`
-/

namespace A136204.P5529486041177790336
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A017353 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P5529486041177790336

/-! ## A136204.P251489682106300661

`∩[A125272(n+1), A160912(n+1)]`
-/

namespace A136204.P251489682106300661
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A160912 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P251489682106300661

/-! ## A136204.P17078998329670172959

`∩[A125272(n+1), A277594(n+1)]`
-/

namespace A136204.P17078998329670172959
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A277594 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P17078998329670172959

/-! ## A136204.P12012283107976019419

`filter[A125272(n+1), A185708(#)]`
-/

namespace A136204.P12012283107976019419
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185708 (f1 j).toNat = 1) n)

end

end A136204.P12012283107976019419

/-! ## A136204.P7317759436944348634

`filter[A157834(n+1), A185708(#)]`
-/

namespace A136204.P7317759436944348634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157834 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A185708 (f1 j).toNat = 1) n)

end

end A136204.P7317759436944348634

/-! ## A136204.P899303794124356710

`∩[A125272(n+1), A016873(n)]`
-/

namespace A136204.P899303794124356710
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016873 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P899303794124356710

/-! ## A136204.P6761235882491875549

`∩[A125272(n+1), A297469(n)]`
-/

namespace A136204.P6761235882491875549
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A297469 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136204.P6761235882491875549

/-!
# A136207: Primes p such that p-6 or p+6 is prime.

The programs for A136207, the canonical program `A136207.P3473183565243102023` is in `Seq.B005.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136207 has offset 1).

The definition of A136207 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A136207.P3473183565243102023

`∪[A023201(n+1), A046117(n+1)]`

The canonical program, it is in `Seq.B005.C001`.
-/

namespace A136207

/-- `∪[A023201(n+1), A046117(n+1)]` -/
def P3473183565243102023.Spec : Prop :=
  ∀ n, (P3473183565243102023.a n : ℤ) = A136207 (n + 1)

theorem P3473183565243102023.correct : P3473183565243102023.Spec := by
  intro n
  simp only [A136207, Nat.add_sub_cancel]

end A136207

/-! ## A136207.P11966809479886777468

`∪[A023201(n+1), A067831(n+1)]`
-/

namespace A136207.P11966809479886777468
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067831 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P11966809479886777468

namespace A136207

/-- `∪[A023201(n+1), A067831(n+1)]` -/
def P11966809479886777468.Spec : Prop :=
  ∀ n, (P11966809479886777468.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P3988896065610591732

`∪[A023201(1+n), A172988(n+1)]`
-/

namespace A136207.P3988896065610591732
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (1 + n)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P3988896065610591732

namespace A136207

/-- `∪[A023201(1+n), A172988(n+1)]` -/
def P3988896065610591732.Spec : Prop :=
  ∀ n, (P3988896065610591732.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P13138591884604461052

`p?[∪[A015914(n+1), A046117(n+1)]]`
-/

namespace A136207.P13138591884604461052
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A136207.P13138591884604461052

namespace A136207

/-- `p?[∪[A015914(n+1), A046117(n+1)]]` -/
def P13138591884604461052.Spec : Prop :=
  ∀ n, (P13138591884604461052.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P13280230578663498167

`∪[A046117(n+1), p?[A262084(n+1)]]`
-/

namespace A136207.P13280230578663498167
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P13280230578663498167

namespace A136207

/-- `∪[A046117(n+1), p?[A262084(n+1)]]` -/
def P13280230578663498167.Spec : Prop :=
  ∀ n, (P13280230578663498167.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P8567137899667141846

`∪[p?[A015914(n+1)], A087695(n+1)+3]`
-/

namespace A136207.P8567137899667141846
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087695 (n + 1) + 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P8567137899667141846

namespace A136207

/-- `∪[p?[A015914(n+1)], A087695(n+1)+3]` -/
def P8567137899667141846.Spec : Prop :=
  ∀ n, (P8567137899667141846.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P6258484960974835103

`∪[p?[A015914(n+1)], A023201(n+1)+6]`
-/

namespace A136207.P6258484960974835103
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015914 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1) + 6

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P6258484960974835103

namespace A136207

/-- `∪[p?[A015914(n+1)], A023201(n+1)+6]` -/
def P6258484960974835103.Spec : Prop :=
  ∀ n, (P6258484960974835103.a n : ℤ) = A136207 (n + 1)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6258484960974835103.correct : P6258484960974835103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136207] [A136207.P6258484960974835103.f2, A136207.P6258484960974835103.f1, A136207.P6258484960974835103.f3, A136207.P6258484960974835103.a, A136207.P3473183565243102023.f1, A136207.P3473183565243102023.f2, A136207.P3473183565243102023.a] [A015914, A015914.P16999400420647426476.f1, A015914.P16999400420647426476.f2, A015914.P16999400420647426476.a, A023201, A023201.P15581086770608415372.f1, A023201.P15581086770608415372.a, A046117, A046117.P460302525211984613.a, A281006, A281006.P4753203276795461863.a, A000203, A000203.P15001602795509372896.f1, A000203.P15001602795509372896.a, A052928, A052928.P15665125645728880594.a]

end A136207

/-! ## A136207.P4643061515362831771

`∪[A023201(n+1), p?[A262084(n+1)+6]]`
-/

namespace A136207.P4643061515362831771
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1) + 6

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P4643061515362831771

namespace A136207

/-- `∪[A023201(n+1), p?[A262084(n+1)+6]]` -/
def P4643061515362831771.Spec : Prop :=
  ∀ n, (P4643061515362831771.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P12192619858932655828

`∪[p?[A262084(n+1)+6], 2*A088763(n+1)-3]`
-/

namespace A136207.P12192619858932655828
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262084 (n + 1) + 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A088763 (n + 1) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P12192619858932655828

namespace A136207

/-- `∪[p?[A262084(n+1)+6], 2*A088763(n+1)-3]` -/
def P12192619858932655828.Spec : Prop :=
  ∀ n, (P12192619858932655828.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P17297159577395911570

`∪[A067831(n+1), A156274(Δ[n²])]`
-/

namespace A136207.P17297159577395911570
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067831 (n + 1)

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156274 ((f3 (n + 1) : ℤ) - (f3 n : ℤ)).toNat

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P17297159577395911570

namespace A136207

/-- `∪[A067831(n+1), A156274(Δ[n²])]` -/
def P17297159577395911570.Spec : Prop :=
  ∀ n, (P17297159577395911570.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P2591459238643973826

`∪[A156274(Δ[n²]), A172988(n+1)]`
-/

namespace A136207.P2591459238643973826
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156274 ((f2 (n + 1) : ℤ) - (f2 n : ℤ)).toNat

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172988 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P2591459238643973826

namespace A136207

/-- `∪[A156274(Δ[n²]), A172988(n+1)]` -/
def P2591459238643973826.Spec : Prop :=
  ∀ n, (P2591459238643973826.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P15406937052164327151

`∪[p?[A006093(n+1)+7], A023201(n+1)]`
-/

namespace A136207.P15406937052164327151
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1) + 7

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P15406937052164327151

namespace A136207

/-- `∪[p?[A006093(n+1)+7], A023201(n+1)]` -/
def P15406937052164327151.Spec : Prop :=
  ∀ n, (P15406937052164327151.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P14722578258278761267

`∪[p?[A000040(n+1)+6], A087695(n+1)-3]`
-/

namespace A136207.P14722578258278761267
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087695 (n + 1) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P14722578258278761267

namespace A136207

/-- `∪[p?[A000040(n+1)+6], A087695(n+1)-3]` -/
def P14722578258278761267.Spec : Prop :=
  ∀ n, (P14722578258278761267.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P6246225298102741819

`∪[A046117(n+1), p?[A086304(n+1)]]`
-/

namespace A136207.P6246225298102741819
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A086304 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P6246225298102741819

namespace A136207

/-- `∪[A046117(n+1), p?[A086304(n+1)]]` -/
def P6246225298102741819.Spec : Prop :=
  ∀ n, (P6246225298102741819.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P3734473069314466537

`∪[A046117(n+1), p?[A118538(n+1)]]`
-/

namespace A136207.P3734473069314466537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A118538 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P3734473069314466537

namespace A136207

/-- `∪[A046117(n+1), p?[A118538(n+1)]]` -/
def P3734473069314466537.Spec : Prop :=
  ∀ n, (P3734473069314466537.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P192033244086447288

`∪[p?[A000040(n+1)-6], A046117(n+1)]`
-/

namespace A136207.P192033244086447288
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 6

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136207.P192033244086447288

namespace A136207

/-- `∪[p?[A000040(n+1)-6], A046117(n+1)]` -/
def P192033244086447288.Spec : Prop :=
  ∀ n, (P192033244086447288.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P8348566291791379943

`∪[A023201(n+1)+6, p?[A172367(n+1)-2]]`
-/

namespace A136207.P8348566291791379943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023201 (n + 1) + 6

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172367 (n + 1) - 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P8348566291791379943

namespace A136207

/-- `∪[A023201(n+1)+6, p?[A172367(n+1)-2]]` -/
def P8348566291791379943.Spec : Prop :=
  ∀ n, (P8348566291791379943.a n : ℤ) = A136207 (n + 1)

end A136207

/-! ## A136207.P13263805047406791272

`∪[A046117(n+1), p?[A282391(n+1)]]`
-/

namespace A136207.P13263805047406791272
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046117 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A282391 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136207.P13263805047406791272

namespace A136207

/-- `∪[A046117(n+1), p?[A282391(n+1)]]` -/
def P13263805047406791272.Spec : Prop :=
  ∀ n, (P13263805047406791272.a n : ℤ) = A136207 (n + 1)

end A136207

/-!
# A136208: Primes p such that p-8 or p+8 is prime.

The programs for A136208, the canonical program `A136208.P8175068401792268664` is in `Seq.B003.C002`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136208 has offset 1).

The definition of A136208 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 1000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A136208.P4501243916463541395

`∪[A023202(n+1), A092402(n+1)]`
-/

namespace A136208.P4501243916463541395
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P4501243916463541395

namespace A136208

/-- `∪[A023202(n+1), A092402(n+1)]` -/
def P4501243916463541395.Spec : Prop :=
  ∀ n, (P4501243916463541395.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P8175068401792268664

`p?[∪[A015915(n+1), A092402(n+1)]]`

The canonical program, it is in `Seq.B003.C002`.
-/

namespace A136208

/-- `p?[∪[A015915(n+1), A092402(n+1)]]` -/
def P8175068401792268664.Spec : Prop :=
  ∀ n, (P8175068401792268664.a n : ℤ) = A136208 (n + 1)

theorem P8175068401792268664.correct : P8175068401792268664.Spec := by
  intro n
  simp only [A136208, Nat.add_sub_cancel]

end A136208

/-! ## A136208.P13643874900819276437

`∪[A023202(n+1), p?[A175224(n+1)]]`
-/

namespace A136208.P13643874900819276437
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175224 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P13643874900819276437

namespace A136208

/-- `∪[A023202(n+1), p?[A175224(n+1)]]` -/
def P13643874900819276437.Spec : Prop :=
  ∀ n, (P13643874900819276437.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P15930702437113665097

`∪[A092402(n+1), p?[A262085(n+1)]]`
-/

namespace A136208.P15930702437113665097
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092402 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A262085 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P15930702437113665097

namespace A136208

/-- `∪[A092402(n+1), p?[A262085(n+1)]]` -/
def P15930702437113665097.Spec : Prop :=
  ∀ n, (P15930702437113665097.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P2352128178080463542

`∪[A023202(n+1), p?[A139049(n+1)+2]]`
-/

namespace A136208.P2352128178080463542
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139049 (n + 1) + 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => (f3 j).toNat.Prime) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P2352128178080463542

namespace A136208

/-- `∪[A023202(n+1), p?[A139049(n+1)+2]]` -/
def P2352128178080463542.Spec : Prop :=
  ∀ n, (P2352128178080463542.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P18236114641956649951

`∪[p?[A000040(n+1)+8], A023202(n+1)]`
-/

namespace A136208.P18236114641956649951
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) + 8

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136208.P18236114641956649951

namespace A136208

/-- `∪[p?[A000040(n+1)+8], A023202(n+1)]` -/
def P18236114641956649951.Spec : Prop :=
  ∀ n, (P18236114641956649951.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P9145458496701218644

`∪[p?[A000040(n+1)-8], A092402(n+1)]`
-/

namespace A136208.P9145458496701218644
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1) - 8

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (SequenceMachineLib.nth (fun j => (f2 j).toNat.Prime) n)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092402 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

end

end A136208.P9145458496701218644

namespace A136208

/-- `∪[p?[A000040(n+1)-8], A092402(n+1)]` -/
def P9145458496701218644.Spec : Prop :=
  ∀ n, (P9145458496701218644.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P15539044545973585545

`∪[A023202(n+1), record[A156320(n+1)]]`
-/

namespace A136208.P15539044545973585545
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023202 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P15539044545973585545

namespace A136208

/-- `∪[A023202(n+1), record[A156320(n+1)]]` -/
def P15539044545973585545.Spec : Prop :=
  ∀ n, (P15539044545973585545.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P2690781141136263192

`∪[A087680(n+1)-4, record[A156320(n+1)]]`
-/

namespace A136208.P2690781141136263192
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A087680 (n + 1) - 4

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P2690781141136263192

namespace A136208

/-- `∪[A087680(n+1)-4, record[A156320(n+1)]]` -/
def P2690781141136263192.Spec : Prop :=
  ∀ n, (P2690781141136263192.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P14413404588834008224

`∪[A156320(2*n+1), A156320(2*(n+1))]`
-/

namespace A136208.P14413404588834008224
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156320 (2 * n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156320 (2 * (n + 1))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136208.P14413404588834008224

namespace A136208

/-- `∪[A156320(2*n+1), A156320(2*(n+1))]` -/
def P14413404588834008224.Spec : Prop :=
  ∀ n, (P14413404588834008224.a n : ℤ) = A136208 (n + 1)

end A136208

/-! ## A136208.P9433405891520902089

`eq[1, char[A156320(n+1)]]`
-/

namespace A136208.P9433405891520902089
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A156320 (n + 1)

open Classical in
def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f3 j = (n : ℤ) then 1 else 0

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = f2 j) n

end

end A136208.P9433405891520902089

namespace A136208

/-- `eq[1, char[A156320(n+1)]]` -/
def P9433405891520902089.Spec : Prop :=
  ∀ n, (P9433405891520902089.a n : ℤ) = A136208 (n + 1)

end A136208

/-!
# A136209: Differentiation of A137286: Triangle of coefficients of differentiation recursive orthogonal Hermite polynomials given in Hochstadt's book : P(x, n) = x*P(x, n - 1) - n*P(x, n - 2).

The programs for A136209, there is no canonical definition to state claims against.
-/

/-! ## A136209.P4524724525731986557

`(col(n)+1)*A137286(n+1+round(sqrt(2*(n+1))))`
-/

namespace A136209.P4524724525731986557
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.triCol n + 1 : ℤ) * A137286 ((n + 1 : ℤ) + SequenceMachineLib.roundAway (Real.sqrt (2 * (n + 1) : ℝ))).toNat

end

end A136209.P4524724525731986557

/-! ## A136209.P7214639291317560050

`A002260(n+1)*A137286(A014132(n+1))`
-/

namespace A136209.P7214639291317560050
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002260 (n + 1) * A137286 (A014132 (n + 1)).toNat

end

end A136209.P7214639291317560050

/-! ## A136209.P4563232591882658217

`(A002262(n)+1)*A137286(A014132(n+1))`
-/

namespace A136209.P4563232591882658217
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (A002262 n + 1) * A137286 (A014132 (n + 1)).toNat

end

end A136209.P4563232591882658217

/-! ## A136209.P9659676371534938452

`A027656(2*col(n))*A137286(A014132(n+1))`
-/

namespace A136209.P9659676371534938452
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027656 (2 * SequenceMachineLib.triCol n) * A137286 (A014132 (n + 1)).toNat

end

end A136209.P9659676371534938452

/-! ## A136209.P12392040315263587264

`A000005(A059268(n))*A137286(A014132(n+1))`
-/

namespace A136209.P12392040315263587264
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000005 (A059268 n).toNat * A137286 (A014132 (n + 1)).toNat

end

end A136209.P12392040315263587264

/-! ## A136209.P11126278948481455529

`A000120(A099627(n))*A137286(A014132(n+1))`
-/

namespace A136209.P11126278948481455529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000120 (A099627 n).toNat * A137286 (A014132 (n + 1)).toNat

end

end A136209.P11126278948481455529

/-! ## A136209.P1245292314349475899

`A125585(A000124(n))*A137286(A014132(n+1))`
-/

namespace A136209.P1245292314349475899
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125585 (A000124 n).toNat * A137286 (A014132 (n + 1)).toNat

end

end A136209.P1245292314349475899

/-! ## A136209.P14832984478520848821

`A004736(A038722(n+1))*A137286(A014132(n+1))`
-/

namespace A136209.P14832984478520848821
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004736 (A038722 (n + 1)).toNat * A137286 (A014132 (n + 1)).toNat

end

end A136209.P14832984478520848821

/-!
# A136210: Numerators in continued fraction [0; 1, 3, 1, 3, 1, 3, ...].

The programs for A136210, the canonical program `A136210.P3628735121719116591` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136210 has offset 1).

The definition of A136210 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136210.P3628735121719116591

`ogf((1+3x-x^2)/(1-5x^2+x^4))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136210

/-- `ogf((1+3x-x^2)/(1-5x^2+x^4))` -/
def P3628735121719116591.Spec : Prop :=
  ∀ n, P3628735121719116591.a n = A136210 (n + 1)

theorem P3628735121719116591.correct : P3628735121719116591.Spec := by
  intro n
  simp only [A136210, Nat.add_sub_cancel]

end A136210

/-! ## A136210.P11682946104361597979

`a(n-2)+lcm(3, a(n-1))` with `a(0)=1, a(1)=3`
-/

namespace A136210.P11682946104361597979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + Nat.lcm 3 (a (n - 1))

end

end A136210.P11682946104361597979

namespace A136210

/-- `a(n-2)+lcm(3, a(n-1))` -/
def P11682946104361597979.Spec : Prop :=
  ∀ n, (P11682946104361597979.a n : ℤ) = A136210 (n + 1)

end A136210

/-! ## A136210.P10689886304768880448

`a(n-2)+a(n-1)*a(n%2)` with `a(0)=1, a(1)=3`
-/

namespace A136210.P10689886304768880448
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + a (n - 1) * a (n % 2)

end

end A136210.P10689886304768880448

namespace A136210

/-- `a(n-2)+a(n-1)*a(n%2)` -/
def P10689886304768880448.Spec : Prop :=
  ∀ n, (P10689886304768880448.a n : ℤ) = A136210 (n + 1)

end A136210

/-! ## A136210.P2325162908938603927

`a(n-2)+(2-(-1)^n)*a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A136210.P2325162908938603927
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + (2 - (-1) ^ n) * a (n - 1)

end

end A136210.P2325162908938603927

namespace A136210

/-- `a(n-2)+(2-(-1)^n)*a(n-1)` -/
def P2325162908938603927.Spec : Prop :=
  ∀ n, P2325162908938603927.a n = A136210 (n + 1)

end A136210

/-! ## A136210.P7405102394235342472

`5*a(n-2)-(4*a(n-2))%a(n-1)` with `a(0)=1, a(1)=3`
-/

namespace A136210.P7405102394235342472
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  5 * a (n - 2) - Int.tmod (4 * a (n - 2)) (a (n - 1))

end

end A136210.P7405102394235342472

namespace A136210

/-- `5*a(n-2)-(4*a(n-2))%a(n-1)` -/
def P7405102394235342472.Spec : Prop :=
  ∀ n, P7405102394235342472.a n = A136210 (n + 1)

end A136210

/-! ## A136210.P13699416733066125165

`A010684(n)*A136211(A028310(n))`
-/

namespace A136210.P13699416733066125165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010684 n * A136211 (A028310 n).toNat

end

end A136210.P13699416733066125165

namespace A136210

/-- `A010684(n)*A136211(A028310(n))` -/
def P13699416733066125165.Spec : Prop :=
  ∀ n, P13699416733066125165.a n = A136210 (n + 1)

end A136210

/-! ## A136210.P11775524961703572654

`a(n-2)+gcd(3*a(n-1), a(n-1)*a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A136210.P11775524961703572654
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + Nat.gcd (3 * a (n - 1)) (a (n - 1) * a (n - 2))

end

end A136210.P11775524961703572654

namespace A136210

/-- `a(n-2)+gcd(3*a(n-1), a(n-1)*a(n-2))` -/
def P11775524961703572654.Spec : Prop :=
  ∀ n, (P11775524961703572654.a n : ℤ) = A136210 (n + 1)

end A136210

/-!
# A136211: Denominators in continued fraction [0; 1, 3, 1, 3, 1, 3, ...].

The programs for A136211, the canonical program `A136211.P9325075474336261787` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136211 has offset 1).

The definition of A136211 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136211.P9325075474336261787

`ogf((1+4x-x^3)/(1-5x^2+x^4))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136211

/-- `ogf((1+4x-x^3)/(1-5x^2+x^4))` -/
def P9325075474336261787.Spec : Prop :=
  ∀ n, P9325075474336261787.a n = A136211 (n + 1)

theorem P9325075474336261787.correct : P9325075474336261787.Spec := by
  intro n
  simp only [A136211, Nat.add_sub_cancel]

end A136211

/-! ## A136211.P1057566759153905027

`5*a(n-2)-(4*a(n-2))%a(n-1)` with `a(0)=1, a(1)=4`
-/

namespace A136211.P1057566759153905027
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 4] fun n a =>
  5 * a (n - 2) - Int.tmod (4 * a (n - 2)) (a (n - 1))

end

end A136211.P1057566759153905027

namespace A136211

/-- `5*a(n-2)-(4*a(n-2))%a(n-1)` -/
def P1057566759153905027.Spec : Prop :=
  ∀ n, P1057566759153905027.a n = A136211 (n + 1)

end A136211

/-! ## A136211.P7846963217484085951

`A136210(n+2)/A010684(n+1)`
-/

namespace A136211.P7846963217484085951
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136210 (n + 2) : ℚ) / (A010684 (n + 1) : ℚ)

end

end A136211.P7846963217484085951

namespace A136211

/-- `A136210(n+2)/A010684(n+1)` -/
def P7846963217484085951.Spec : Prop :=
  ∀ n, P7846963217484085951.a n = (A136211 (n + 1) : ℚ)

/-- Found by the tactic `window7_closers_references`. -/
theorem P7846963217484085951.correct : P7846963217484085951.Spec := by
  sequence_tactic Tactics.window7_closers_references [A136211] [A136211.P7846963217484085951.a, A136211.P9325075474336261787.a] [A010684, A010684.P11440423886746696901.a, A136210, A136210.P3628735121719116591.a]

end A136211

/-! ## A136211.P12755830841343955155

`∪[A004253(n+1), ∑[A004253(n+1)]]`
-/

namespace A136211.P12755830841343955155
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004253 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136211.P12755830841343955155

namespace A136211

/-- `∪[A004253(n+1), ∑[A004253(n+1)]]` -/
def P12755830841343955155.Spec : Prop :=
  ∀ n, (P12755830841343955155.a n : ℤ) = A136211 (n + 1)

end A136211

/-! ## A136211.P10025364889239120576

`A237255(n+3)%A237254(n+3)`
-/

namespace A136211.P10025364889239120576
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A237255 (n + 3)) (A237254 (n + 3))

end

end A136211.P10025364889239120576

namespace A136211

/-- `A237255(n+3)%A237254(n+3)` -/
def P10025364889239120576.Spec : Prop :=
  ∀ n, P10025364889239120576.a n = A136211 (n + 1)

end A136211

/-! ## A136211.P17539795340648077361

`A189003(n+1)/A000045(n+2)`
-/

namespace A136211.P17539795340648077361
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A189003 (n + 1) : ℚ) / (A000045 (n + 2) : ℚ)

end

end A136211.P17539795340648077361

namespace A136211

/-- `A189003(n+1)/A000045(n+2)` -/
def P17539795340648077361.Spec : Prop :=
  ∀ n, P17539795340648077361.a n = (A136211 (n + 1) : ℚ)

end A136211

/-! ## A136211.P15634436477583309096

`A125145(n)/3^floor(n/2)`
-/

namespace A136211.P15634436477583309096
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A125145 n : ℚ) / (3 : ℚ) ^ (⌊(n : ℚ) / 2⌋ : ℤ)

end

end A136211.P15634436477583309096

namespace A136211

/-- `A125145(n)/3^floor(n/2)` -/
def P15634436477583309096.Spec : Prop :=
  ∀ n, P15634436477583309096.a n = (A136211 (n + 1) : ℚ)

end A136211

/-! ## A136211.P18324445451010335840

`1/A108411(n)*A125145(n)`
-/

namespace A136211.P18324445451010335840
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  1 / (A108411 n : ℚ) * (A125145 n : ℚ)

end

end A136211.P18324445451010335840

namespace A136211

/-- `1/A108411(n)*A125145(n)` -/
def P18324445451010335840.Spec : Prop :=
  ∀ n, P18324445451010335840.a n = (A136211 (n + 1) : ℚ)

end A136211

/-! ## A136211.P3988951329418443409

`A099025(n)/a(n-1)` with `a(0)=1`
-/

namespace A136211.P3988951329418443409
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1] fun n a =>
  (A099025 n : ℚ) / a (n - 1)

end

end A136211.P3988951329418443409

namespace A136211

/-- `A099025(n)/a(n-1)` -/
def P3988951329418443409.Spec : Prop :=
  ∀ n, P3988951329418443409.a n = (A136211 (n + 1) : ℚ)

end A136211

/-! ## A136211.P4445919424280302565

`gcd(Δ[A099025(n)], A099025(n))`
-/

namespace A136211.P4445919424280302565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A099025 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd (f1 (n + 1) - f1 n) (A099025 n)

end

end A136211.P4445919424280302565

namespace A136211

/-- `gcd(Δ[A099025(n)], A099025(n))` -/
def P4445919424280302565.Spec : Prop :=
  ∀ n, (P4445919424280302565.a n : ℤ) = A136211 (n + 1)

end A136211

/-! ## A136211.P1755982886304591720

`A005386(n+2)/A136210(n+2)`
-/

namespace A136211.P1755982886304591720
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A005386 (n + 2) : ℚ) / (A136210 (n + 2) : ℚ)

end

end A136211.P1755982886304591720

namespace A136211

/-- `A005386(n+2)/A136210(n+2)` -/
def P1755982886304591720.Spec : Prop :=
  ∀ n, P1755982886304591720.a n = (A136211 (n + 1) : ℚ)

end A136211

/-! ## A136211.P13517094132438447180

`(A099025(n+1)-A099025(n))/A136210(n+2)`
-/

namespace A136211.P13517094132438447180
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A099025 (n + 1) - A099025 n : ℚ) / (A136210 (n + 2) : ℚ)

end

end A136211.P13517094132438447180

namespace A136211

/-- `(A099025(n+1)-A099025(n))/A136210(n+2)` -/
def P13517094132438447180.Spec : Prop :=
  ∀ n, P13517094132438447180.a n = (A136211 (n + 1) : ℚ)

end A136211

/-! ## A136211.P12277240830656466400

`A136210(n+2)/gcd(A136210(2*(n+1)), A136210(n+2))`
-/

namespace A136211.P12277240830656466400
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136210 (n + 2) : ℚ) / (Int.gcd (A136210 (2 * (n + 1))) (A136210 (n + 2)) : ℚ)

end

end A136211.P12277240830656466400

namespace A136211

/-- `A136210(n+2)/gcd(A136210(2*(n+1)), A136210(n+2))` -/
def P12277240830656466400.Spec : Prop :=
  ∀ n, P12277240830656466400.a n = (A136211 (n + 1) : ℚ)

end A136211

/-!
# A136212: Triple factorial array, read by antidiagonals, where row n+1 is generated from row n by first removing terms in row n at positions {[m*(m+5)/6], m >= 0} and then taking partial sums, starting with all 1's in row 0.

The programs for A136212, there is no canonical definition to state claims against.
-/

/-! ## A136212.P17673262635317716118

`filter[A371077(n+1), A022932(#)]`
-/

namespace A136212.P17673262635317716118
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371077 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A022932 (f1 j).toNat = 1) n)

end

end A136212.P17673262635317716118

/-! ## A136212.P10082787241279688716

`A371077(lt[A274078(n+1), A390567(2*n+3)])`
-/

namespace A136212.P10082787241279688716
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A274078 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A390567 (2 * n + 3)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A371077 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A136212.P10082787241279688716

/-! ## A136212.P9794235123234075135

`A136215(n)-A056626(A000105(n))`
-/

namespace A136212.P9794235123234075135
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136215 n - A056626 (A000105 n).toNat

end

end A136212.P9794235123234075135

/-!
# A136214: Triangle U, read by rows, where U(n,k) = Product_{j=k..n-1} (3*j+1) for n > k with U(n,n) = 1.

The programs for A136214, there is no canonical definition to state claims against.
-/

/-! ## A136214.P8884931812944814085

`A091541(A002024(n+1))/A091541(A002260(n+1))`
-/

namespace A136214.P8884931812944814085
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091541 (A002024 (n + 1)).toNat : ℚ) / (A091541 (A002260 (n + 1)).toNat : ℚ)

end

end A136214.P8884931812944814085

/-! ## A136214.P12888539135534972238

`A331331(n)/A007318(n)`
-/

namespace A136214.P12888539135534972238
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A331331 n : ℚ) / (A007318 n : ℚ)

end

end A136214.P12888539135534972238

/-! ## A136214.P13919878190600899663

`abs(A331331(n)/A108086(n))`
-/

namespace A136214.P13919878190600899663
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A331331 n : ℚ) / (A108086 n : ℚ)|

end

end A136214.P13919878190600899663

/-! ## A136214.P17495236008280669367

`abs(A331331(n)/A117440(n))`
-/

namespace A136214.P17495236008280669367
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A331331 n : ℚ) / (A117440 n : ℚ)|

end

end A136214.P17495236008280669367

/-! ## A136214.P17079172491973389307

`abs(A331331(n)/A130595(n))`
-/

namespace A136214.P17079172491973389307
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  |(A331331 n : ℚ) / (A130595 n : ℚ)|

end

end A136214.P17079172491973389307

/-!
# A136215: Triangle T, read by rows, where T(n,k) = A007559(n-k)*C(n,k) where A007559 equals the triple factorials in column 0.

The programs for A136215, the canonical program `A136215.P6578793559879394522` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136215 has offset 0).

The definition of A136215 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136215.P7218671269746276345

`(3*row(n)-3*col(n)-2)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A136215.P7218671269746276345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((3 * SequenceMachineLib.triRow n : ℤ) - (3 * SequenceMachineLib.triCol n : ℤ) - 2) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A136215.P7218671269746276345

namespace A136215

/-- `(3*row(n)-3*col(n)-2)*T(n-1,k)+T(n-1,k-1)` -/
def P7218671269746276345.Spec : Prop :=
  ∀ n, P7218671269746276345.a n = A136215 n

end A136215

/-! ## A136215.P6578793559879394522

`A007559(row(n)-col(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A136215

/-- `A007559(row(n)-col(n))*C(row(n), col(n))` -/
def P6578793559879394522.Spec : Prop :=
  ∀ n, P6578793559879394522.a n = A136215 n

theorem P6578793559879394522.correct : P6578793559879394522.Spec := by
  intro n
  simp only [A136215]

end A136215

/-! ## A136215.P14935097817738225346

`T(n-1,k-1)-(3*(col(n)-row(n))+2)*T(n-1,k)` with `a(0)=1`
-/

namespace A136215.P14935097817738225346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (3 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) + 2) * SequenceMachineLib.triUp a n

end

end A136215.P14935097817738225346

namespace A136215

/-- `T(n-1,k-1)-(3*(col(n)-row(n))+2)*T(n-1,k)` -/
def P14935097817738225346.Spec : Prop :=
  ∀ n, P14935097817738225346.a n = A136215 n

end A136215

/-! ## A136215.P17259283607359296447

`T(n-1,k-1)-(2-3*(row(n)-col(n)))*T(n-1,k)` with `a(0)=1`
-/

namespace A136215.P17259283607359296447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (2 - 3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) * SequenceMachineLib.triUp a n

end

end A136215.P17259283607359296447

namespace A136215

/-- `T(n-1,k-1)-(2-3*(row(n)-col(n)))*T(n-1,k)` -/
def P17259283607359296447.Spec : Prop :=
  ∀ n, P17259283607359296447.a n = A136215 n

end A136215

/-! ## A136215.P14815366459904445381

`A007318(n)*A007559(A025581(n))`
-/

namespace A136215.P14815366459904445381
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A007559 (A025581 n).toNat

end

end A136215.P14815366459904445381

namespace A136215

/-- `A007318(n)*A007559(A025581(n))` -/
def P14815366459904445381.Spec : Prop :=
  ∀ n, P14815366459904445381.a n = A136215 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14815366459904445381.correct : P14815366459904445381.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136215] [A136215.P14815366459904445381.a, A136215.P6578793559879394522.a] [A007318, A007318.P11755526479805562006.a, A007559, A007559.P13816226348987581396.f1, A007559.P13816226348987581396.a, A025581, A025581.P16112744757063613497.a, A048994, A048994.P2240706540147266846.a]

end A136215

/-!
# A136216: Triangle T, read by rows, where T(n,k) = A008544(n-k)*C(n,k) where A008544 equals the triple factorials in column 0.

The programs for A136216, the canonical program `A136216.P7302948826237487969` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136216 has offset 0).

The definition of A136216 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136216.P3254726907417702675

`(3*row(n)-3*col(n)-1)*T(n-1,k)+T(n-1,k-1)` with `a(0)=1`
-/

namespace A136216.P3254726907417702675
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  ((3 * SequenceMachineLib.triRow n : ℤ) - (3 * SequenceMachineLib.triCol n : ℤ) - 1) * SequenceMachineLib.triUp a n + SequenceMachineLib.triUpLeft a n

end

end A136216.P3254726907417702675

namespace A136216

/-- `(3*row(n)-3*col(n)-1)*T(n-1,k)+T(n-1,k-1)` -/
def P3254726907417702675.Spec : Prop :=
  ∀ n, P3254726907417702675.a n = A136216 n

end A136216

/-! ## A136216.P7302948826237487969

`A008544(row(n)-col(n))*C(row(n), col(n))`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A136216

/-- `A008544(row(n)-col(n))*C(row(n), col(n))` -/
def P7302948826237487969.Spec : Prop :=
  ∀ n, P7302948826237487969.a n = A136216 n

theorem P7302948826237487969.correct : P7302948826237487969.Spec := by
  intro n
  simp only [A136216]

end A136216

/-! ## A136216.P5995193449652361748

`T(n-1,k-1)-(3*(col(n)-row(n))+1)*T(n-1,k)` with `a(0)=1`
-/

namespace A136216.P5995193449652361748
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (3 * ((SequenceMachineLib.triCol n : ℤ) - (SequenceMachineLib.triRow n : ℤ)) + 1) * SequenceMachineLib.triUp a n

end

end A136216.P5995193449652361748

namespace A136216

/-- `T(n-1,k-1)-(3*(col(n)-row(n))+1)*T(n-1,k)` -/
def P5995193449652361748.Spec : Prop :=
  ∀ n, P5995193449652361748.a n = A136216 n

end A136216

/-! ## A136216.P8842312797738524314

`T(n-1,k-1)-(1-3*(row(n)-col(n)))*T(n-1,k)` with `a(0)=1`
-/

namespace A136216.P8842312797738524314
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  SequenceMachineLib.triUpLeft a n - (1 - 3 * ((SequenceMachineLib.triRow n : ℤ) - (SequenceMachineLib.triCol n : ℤ))) * SequenceMachineLib.triUp a n

end

end A136216.P8842312797738524314

namespace A136216

/-- `T(n-1,k-1)-(1-3*(row(n)-col(n)))*T(n-1,k)` -/
def P8842312797738524314.Spec : Prop :=
  ∀ n, P8842312797738524314.a n = A136216 n

end A136216

/-! ## A136216.P9104417109461140886

`A007318(n)*A008544(A025581(n))`
-/

namespace A136216.P9104417109461140886
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n * A008544 (A025581 n).toNat

end

end A136216.P9104417109461140886

namespace A136216

/-- `A007318(n)*A008544(A025581(n))` -/
def P9104417109461140886.Spec : Prop :=
  ∀ n, P9104417109461140886.a n = A136216 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9104417109461140886.correct : P9104417109461140886.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136216] [A136216.P9104417109461140886.a, A136216.P7302948826237487969.a] [A007318, A007318.P11755526479805562006.a, A008544, A008544.P9467910103162817924.a, A025581, A025581.P16112744757063613497.a]

end A136216

/-! ## A136216.P16728288194742492408

`A130595(n)*A133480(A025581(n))`
-/

namespace A136216.P16728288194742492408
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A130595 n * A133480 (A025581 n).toNat

end

end A136216.P16728288194742492408

namespace A136216

/-- `A130595(n)*A133480(A025581(n))` -/
def P16728288194742492408.Spec : Prop :=
  ∀ n, P16728288194742492408.a n = A136216 n

end A136216

/-! ## A136216.P1193117156415169186

`sqrt(A008459(n))*A008544(A025581(n))`
-/

namespace A136216.P1193117156415169186
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.sqrt (A008459 n : ℝ) * (A008544 (A025581 n).toNat : ℝ)

end

end A136216.P1193117156415169186

namespace A136216

/-- `sqrt(A008459(n))*A008544(A025581(n))` -/
def P1193117156415169186.Spec : Prop :=
  ∀ n, P1193117156415169186.a n = (A136216 n : ℝ)

end A136216

/-!
# A136217: Square array, read by antidiagonals, where row n+1 is generated from row n by first removing terms in row n at positions {floor(m*(m+7)/6), m>=0} and then taking partial sums, starting with all 1's in row 0.

The programs for A136217, there is no canonical definition to state claims against.
-/

/-! ## A136217.P10530988679892512882

`A011776(29*A135876(n))`
-/

namespace A136217.P10530988679892512882
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A011776 (29 * A135876 n).toNat

end

end A136217.P10530988679892512882

/-! ## A136217.P14010615155941305806

`A136220(n)-A398351(A128165(n+1))`
-/

namespace A136217.P14010615155941305806
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136220 n - A398351 (A128165 (n + 1)).toNat

end

end A136217.P14010615155941305806

/-!
# A136219: Number of terms in rows of irregular triangle A136218.

The programs for A136219, the canonical program `A136219.P621722612724056802` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136219 has offset 0).

The definition of A136219 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2166 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A136219.P621722612724056802

`round(sqrt(6*a(n-1)))+a(n-1)` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136219

/-- `round(sqrt(6*a(n-1)))+a(n-1)` -/
def P621722612724056802.Spec : Prop :=
  ∀ n, P621722612724056802.a n = A136219 n

theorem P621722612724056802.correct : P621722612724056802.Spec := by
  intro n
  simp only [A136219]

end A136219

/-! ## A136219.P12993912500117904038

`A186354(a(n-1))+1` with `a(0)=1`
-/

namespace A136219.P12993912500117904038
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A186354 (a (n - 1)).toNat + 1

end

end A136219.P12993912500117904038

namespace A136219

/-- `A186354(a(n-1))+1` -/
def P12993912500117904038.Spec : Prop :=
  ∀ n, P12993912500117904038.a n = A136219 n

end A136219

/-! ## A136219.P4120206486173994277

`A080353(a(n-1))-2` with `a(0)=1`
-/

namespace A136219.P4120206486173994277
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A080353 (a (n - 1)).toNat - 2

end

end A136219.P4120206486173994277

namespace A136219

/-- `A080353(a(n-1))-2` -/
def P4120206486173994277.Spec : Prop :=
  ∀ n, P4120206486173994277.a n = A136219 n

end A136219

/-! ## A136219.P2040315991566926542

`A216256(2*a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A136219.P2040315991566926542
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A216256 (2 * a (n - 1)).toNat + a (n - 1)

end

end A136219.P2040315991566926542

namespace A136219

/-- `A216256(2*a(n-1))+a(n-1)` -/
def P2040315991566926542.Spec : Prop :=
  ∀ n, P2040315991566926542.a n = A136219 n

end A136219

/-! ## A136219.P5031573126809759994

`A002024(3*a(n-1))+a(n-1)` with `a(0)=1`
-/

namespace A136219.P5031573126809759994
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A002024 (3 * a (n - 1)).toNat + a (n - 1)

end

end A136219.P5031573126809759994

namespace A136219

/-- `A002024(3*a(n-1))+a(n-1)` -/
def P5031573126809759994.Spec : Prop :=
  ∀ n, P5031573126809759994.a n = A136219 n

end A136219

/-!
# A136220: Triangle P, read by rows, where column k of P^3 equals column 0 of P^(3k+3) such that column 0 of P^3 equals column 0 of P shift one row up, with P(0,0)=1.

The programs for A136220, there is no canonical definition to state claims against.
-/

/-! ## A136220.P14988358224876975343

`A368188(A091351(n))+A136217(n)`
-/

namespace A136220.P14988358224876975343
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A368188 (A091351 n).toNat + A136217 n

end

end A136220.P14988358224876975343

/-! ## A136220.P3731530209890378292

`or(A001221(A052924(n)), A136217(n))`
-/

namespace A136220.P3731530209890378292
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A001221 (A052924 n).toNat) (A136217 n)

end

end A136220.P3731530209890378292

/-! ## A136220.P16412980033625370589

`or(A136217(n), A353859(A000045(n)))`
-/

namespace A136220.P16412980033625370589
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A136217 n) (A353859 (A000045 n).toNat)

end

end A136220.P16412980033625370589

/-! ## A136220.P2767457005448172615

`or(A122204(A244137(n)), A136217(n))`
-/

namespace A136220.P2767457005448172615
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor (A122204 (A244137 n).toNat) (A136217 n)

end

end A136220.P2767457005448172615

/-! ## A136220.P9366881382247287406

`A136217(n)+A081120(A222047(2*(n+2)))`
-/

namespace A136220.P9366881382247287406
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136217 n + A081120 (A222047 (2 * (n + 2))).toNat

end

end A136220.P9366881382247287406

/-!
# A136221: Column 0 of triangles A136220 and A136228; also equals column 0 of tables A136217 and A136218.

The programs for A136221, there is no canonical definition to state claims against.
-/

/-! ## A136221.P11850868818670605820

`A136231(C(n, 2))`
-/

namespace A136221.P11850868818670605820
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136231 (Nat.choose n 2)

end

end A136221.P11850868818670605820

/-! ## A136221.P7379531201103330206

`A136217(∑[n])`
-/

namespace A136221.P7379531201103330206
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136217 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136221.P7379531201103330206

/-! ## A136221.P5223062211299381269

`A136220(∑[n])`
-/

namespace A136221.P5223062211299381269
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136220 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136221.P5223062211299381269

/-! ## A136221.P15712794122594147708

`A136228(∑[n])`
-/

namespace A136221.P15712794122594147708
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136228 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136221.P15712794122594147708

/-!
# A136222: Column 1 of triangle A136220; also equals column 0 of U^2 = A136233 where U = A136228.

The programs for A136222, there is no canonical definition to state claims against.
-/

/-! ## A136222.P17774292503699427473

`A136233(∑[n])`
-/

namespace A136222.P17774292503699427473
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136233 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136222.P17774292503699427473

/-! ## A136222.P12508393011251214560

`record[A136220(comp[∑[n]])]`
-/

namespace A136222.P12508393011251214560
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136220 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136222.P12508393011251214560

/-! ## A136222.P14727271915882039819

`A136220(∑[n+1]+1)`
-/

namespace A136222.P14727271915882039819
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136220 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A136222.P14727271915882039819

/-! ## A136222.P521344830779051650

`record[floor(sqrt(8*n+1))%2*A136220(n+1)]`
-/

namespace A136222.P521344830779051650
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((Nat.sqrt (8 * n + 1) % 2 : ℕ) : ℤ) * A136220 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136222.P521344830779051650

/-! ## A136222.P11688751458899670454

`record[A136233(A049780(n))]`
-/

namespace A136222.P11688751458899670454
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136233 (A049780 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136222.P11688751458899670454

/-!
# A136223: Column 2 of triangle A136220; also equals column 0 of U^3 = A136236 where U = A136228.

The programs for A136223, there is no canonical definition to state claims against.
-/

/-! ## A136223.P2104908077614714043

`A136236(∑[n])`
-/

namespace A136223.P2104908077614714043
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136236 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136223.P2104908077614714043

/-! ## A136223.P3975450405160834951

`record[A136236(A049780(n))]`
-/

namespace A136223.P3975450405160834951
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136236 (A049780 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136223.P3975450405160834951

/-! ## A136223.P11403724015657665985

`record[A136236(A091018(n))]`
-/

namespace A136223.P11403724015657665985
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136236 (A091018 n).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136223.P11403724015657665985

/-! ## A136223.P2090689236798174416

`record[A136236(record[A056943(n)])]`
-/

namespace A136223.P2090689236798174416
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A056943 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136236 (f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136223.P2090689236798174416

/-!
# A136224: Column 3 of triangle A136220; also equals column 0 of U^4 where U = A136228.

The programs for A136224, there is no canonical definition to state claims against.
-/

/-! ## A136224.P8512505967660962905

`A136220(∑[n+3]+6)`
-/

namespace A136224.P8512505967660962905
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136220 (∑ j ∈ Finset.range (n + 1), f1 j + 6)

end

end A136224.P8512505967660962905

/-!
# A136226: Column 0 of P^2 where triangle P = A136220; also equals column 1 of square array A136217.

The programs for A136226, there is no canonical definition to state claims against.
-/

/-! ## A136226.P3151311551913519513

`A136225(∑[n])`
-/

namespace A136226.P3151311551913519513
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136225 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136226.P3151311551913519513

/-! ## A136226.P5784355566276771877

`A136230(∑[n])`
-/

namespace A136226.P5784355566276771877
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136230 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136226.P5784355566276771877

/-! ## A136226.P2316870869831281602

`record[A136225(n)]`
-/

namespace A136226.P2316870869831281602
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136225 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136226.P2316870869831281602

/-! ## A136226.P2226552831140498369

`record[A136230(n)]`
-/

namespace A136226.P2226552831140498369
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136230 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136226.P2226552831140498369

/-! ## A136226.P7744258277651910475

`A136217(∑[n+1]+1)`
-/

namespace A136226.P7744258277651910475
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136217 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A136226.P7744258277651910475

/-!
# A136227: Column 1 of triangle A136225; also equals column 0 of triangle A136230.

The programs for A136227, there is no canonical definition to state claims against.
-/

/-! ## A136227.P1580937729696143146

`A136234(∑[n])`
-/

namespace A136227.P1580937729696143146
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136234 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136227.P1580937729696143146

/-! ## A136227.P8114863437817932113

`record[A136234(n)]`
-/

namespace A136227.P8114863437817932113
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136234 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136227.P8114863437817932113

/-! ## A136227.P1613445596851737764

`record[A136225(comp[∑[n]])]`
-/

namespace A136227.P1613445596851737764
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136225 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136227.P1613445596851737764

/-! ## A136227.P8536247398377125830

`A136225(∑[1+n]+1)`
-/

namespace A136227.P8536247398377125830
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136225 (∑ j ∈ Finset.range (n + 1), f1 j + 1)

end

end A136227.P8536247398377125830

/-!
# A136228: Triangle U, read by rows, where column k of U^(j+1) = column j of P^(3k+1) for j>=0, k>=0 and P=A136220.

The programs for A136228, there is no canonical definition to state claims against.
-/

/-! ## A136228.P10229816388357727337

`A230875(A267751(n+1))+A136217(n)`
-/

namespace A136228.P10229816388357727337
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A230875 (A267751 (n + 1)).toNat + A136217 n

end

end A136228.P10229816388357727337

/-!
# A136229: Column 1 of triangle A136228; also equals column 3 of square array A136217.

The programs for A136229, there is no canonical definition to state claims against.
-/

/-! ## A136229.P18368550172322212917

`A136232(∑[n])`
-/

namespace A136229.P18368550172322212917
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136232 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136229.P18368550172322212917

/-! ## A136229.P16099856942403609682

`record[A136232(n)]`
-/

namespace A136229.P16099856942403609682
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136232 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136229.P16099856942403609682

/-! ## A136229.P7469598344162320175

`record[A136228(comp[∑[n]])]`
-/

namespace A136229.P7469598344162320175
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136228 (SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136229.P7469598344162320175

/-! ## A136229.P6518942720699079017

`A136228(eq[1, col(n)])`
-/

namespace A136229.P6518942720699079017
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136228 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A136229.P6518942720699079017

/-!
# A136231: Triangle W, read by rows, where column k of W = column 0 of W^(k+1) for k>=0 such that W equals the matrix cube of P = A136220 with column 0 of W = column 0 of P shift up one row.

The programs for A136231, there is no canonical definition to state claims against.
-/

/-! ## A136231.P17532970139443795127

`A089463(A004912(n+1))`
-/

namespace A136231.P17532970139443795127
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A089463 (A004912 (n + 1)).toNat

end

end A136231.P17532970139443795127

/-! ## A136231.P9833375906478266725

`A136218(A322970(n+1))`
-/

namespace A136231.P9833375906478266725
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136218 (A322970 (n + 1)).toNat

end

end A136231.P9833375906478266725

/-!
# A136232: Triangle, read by rows, equal to the matrix 4th power of triangle A136220.

The programs for A136232, there is no canonical definition to state claims against.
-/

/-! ## A136232.P11861407342635547999

`A254501(A075204(n+1))+A128417(n)`
-/

namespace A136232.P11861407342635547999
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A254501 (A075204 (n + 1)).toNat + A128417 n

end

end A136232.P11861407342635547999

/-! ## A136232.P12834698323535263619

`A373984(C(A253563(2*n), A087606(n+1)))`
-/

namespace A136232.P12834698323535263619
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373984 (Nat.choose (A253563 (2 * n)).toNat (A087606 (n + 1)).toNat)

end

end A136232.P12834698323535263619

/-! ## A136232.P17568625816073200721

`A096781(A222057(n+2))+A105615(n)-A105623(n)`
-/

namespace A136232.P17568625816073200721
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A096781 (A222057 (n + 2)).toNat + (A105615 n - A105623 n)

end

end A136232.P17568625816073200721

/-!
# A136234: Matrix square of triangle V = A136230, read by rows.

The programs for A136234, there is no canonical definition to state claims against.
-/

/-! ## A136234.P17752738528391067268

`A007580(A110813(n)%A166222(n))`
-/

namespace A136234.P17752738528391067268
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007580 (Int.tmod (A110813 n) (A166222 n)).toNat

end

end A136234.P17752738528391067268

/-! ## A136234.P11059369130257445605

`A000085(A185782(n+1)^A078920(n))`
-/

namespace A136234.P11059369130257445605
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 (SequenceMachineLib.roundAway ((A185782 (n + 1) : ℚ) ^ (A078920 n : ℤ))).toNat

end

end A136234.P11059369130257445605

/-!
# A136236: Matrix cube of triangle U = A136228, read by rows.

The programs for A136236, there is no canonical definition to state claims against.
-/

/-! ## A136236.P2632130528804153790

`A381192(A233082(n+1)-A188344(n))`
-/

namespace A136236.P2632130528804153790
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A381192 (A233082 (n + 1) - A188344 n).toNat

end

end A136236.P2632130528804153790

/-! ## A136236.P11196230438799443346

`A027750(A008300(2*n+1)+A000302(n))`
-/

namespace A136236.P11196230438799443346
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027750 (A008300 (2 * n + 1) + A000302 n).toNat

end

end A136236.P11196230438799443346

/-!
# A136240: Numbers n among A006093 such that n^2 + n + 1 is prime.

The programs for A136240, there is no canonical definition to state claims against.
-/

/-! ## A136240.P9546037994625089696

`A065508(n+1)-1`
-/

namespace A136240.P9546037994625089696
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065508 (n + 1) - 1

end

end A136240.P9546037994625089696

/-! ## A136240.P9245822424922936923

`floor(sqrt(A074268(1+n)))`
-/

namespace A136240.P9245822424922936923
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A074268 (1 + n))

end

end A136240.P9245822424922936923

/-! ## A136240.P1873847917213450191

`round(sqrt(A074268(n+1)-A074293(n)))`
-/

namespace A136240.P1873847917213450191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (A074268 (n + 1) - A074293 n : ℝ))

end

end A136240.P1873847917213450191

/-! ## A136240.P9127349887948463241

`A190275(n+1)/A074268(n+1)-1`
-/

namespace A136240.P9127349887948463241
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A190275 (n + 1) : ℚ) / (A074268 (n + 1) : ℚ) - 1

end

end A136240.P9127349887948463241

/-! ## A136240.P12518378463318042465

`p?[A259145(n+1)]-1`
-/

namespace A136240.P12518378463318042465
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A136240.P12518378463318042465

/-! ## A136240.P9090155412808949476

`p?[ceil(sqrt(A258435(n+1)))]-1`
-/

namespace A136240.P9090155412808949476
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A258435 (n + 1) : ℝ)⌉

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A136240.P9090155412808949476

/-! ## A136240.P12495527657104174943

`∩[A045331(n+1), A259145(n+1)]-1`
-/

namespace A136240.P12495527657104174943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045331 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P12495527657104174943

/-! ## A136240.P7933458878995580928

`∩[A040116(n+1), A259145(n+1)]-1`
-/

namespace A136240.P7933458878995580928
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040116 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P7933458878995580928

/-! ## A136240.P8021592220452682251

`∩[A045320(n+1), A259145(n+1)]-1`
-/

namespace A136240.P8021592220452682251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045320 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P8021592220452682251

/-! ## A136240.P6787537454737259201

`∩[A106118(n+1), A259145(n+1)]-1`
-/

namespace A136240.P6787537454737259201
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106118 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P6787537454737259201

/-! ## A136240.P15327380985908184364

`∩[A045319(n+1), A259145(n+1)]-1`
-/

namespace A136240.P15327380985908184364
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045319 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P15327380985908184364

/-! ## A136240.P4553216411240996082

`∩[A000040(n+1), A259145(n+1)]-1`
-/

namespace A136240.P4553216411240996082
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P4553216411240996082

/-! ## A136240.P6082689094774240030

`∩[A008578(n+1), A259145(n+1)]-1`
-/

namespace A136240.P6082689094774240030
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P6082689094774240030

/-! ## A136240.P6146643347758567011

`∩[A033946(n+1), A259145(n+1)]-1`
-/

namespace A136240.P6146643347758567011
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033946 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P6146643347758567011

/-! ## A136240.P11922444286674827197

`∩[A046022(n+1), A259145(n+1)]-1`
-/

namespace A136240.P11922444286674827197
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P11922444286674827197

/-! ## A136240.P14695388730820651028

`∩[A051948(n+1), A259145(n+1)]-1`
-/

namespace A136240.P14695388730820651028
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P14695388730820651028

/-! ## A136240.P15981760483188500096

`∩[A053813(n+1), A259145(n+1)]-1`
-/

namespace A136240.P15981760483188500096
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P15981760483188500096

/-! ## A136240.P11639309118589381797

`∩[A062972(n+1), A259145(n+1)]-1`
-/

namespace A136240.P11639309118589381797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A062972 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P11639309118589381797

/-! ## A136240.P17110191915731861556

`∩[A066050(n+1), A259145(n+1)]-1`
-/

namespace A136240.P17110191915731861556
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066050 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P17110191915731861556

/-! ## A136240.P12224057876627529605

`∩[A067126(n+1), A259145(n+1)]-1`
-/

namespace A136240.P12224057876627529605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A067126 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A259145 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136240.P12224057876627529605

/-!
# A136241: Numbers n among A006093 such that n^2 + n - 1 is prime.

The programs for A136241, there is no canonical definition to state claims against.
-/

/-! ## A136241.P14978999857116940023

`A091567(n+1)-1`
-/

namespace A136241.P14978999857116940023
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A091567 (n + 1) - 1

end

end A136241.P14978999857116940023

/-! ## A136241.P3419367550130318871

`floor(sqrt(A091568(n+1)))`
-/

namespace A136241.P3419367550130318871
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.sqrt (A091568 (n + 1))

end

end A136241.P3419367550130318871

/-! ## A136241.P15776073286181943810

`p?[A002328(n+1)]-1`
-/

namespace A136241.P15776073286181943810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A136241.P15776073286181943810

/-! ## A136241.P3367394491699994047

`p?[A125236(n+1)]-1`
-/

namespace A136241.P3367394491699994047
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) - 1

end

end A136241.P3367394491699994047

/-! ## A136241.P9658522679264799256

`A000010(A091567(1+n))`
-/

namespace A136241.P9658522679264799256
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A091567 (1 + n)).toNat

end

end A136241.P9658522679264799256

/-! ## A136241.P10790960737043620838

`A091568(n+1)%A091567(n+1)`
-/

namespace A136241.P10790960737043620838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A091568 (n + 1)) (A091567 (n + 1))

end

end A136241.P10790960737043620838

/-! ## A136241.P7467485990639698810

`∩[A000040(n+1), A125236(n+1)]-1`
-/

namespace A136241.P7467485990639698810
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P7467485990639698810

/-! ## A136241.P18084929259654181804

`∩[A006005(n+1), A125236(n+1)]-1`
-/

namespace A136241.P18084929259654181804
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006005 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P18084929259654181804

/-! ## A136241.P11454233008044158945

`∩[A008578(n+1), A125236(n+1)]-1`
-/

namespace A136241.P11454233008044158945
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008578 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P11454233008044158945

/-! ## A136241.P926529567329338943

`∩[A046022(n+1), A125236(n+1)]-1`
-/

namespace A136241.P926529567329338943
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A046022 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P926529567329338943

/-! ## A136241.P6008723571200992140

`∩[A065091(n+1), A125236(n+1)]-1`
-/

namespace A136241.P6008723571200992140
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A065091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P6008723571200992140

/-! ## A136241.P13387648972855207949

`∩[A066542(n+1), A125236(n+1)]-1`
-/

namespace A136241.P13387648972855207949
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066542 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P13387648972855207949

/-! ## A136241.P3955943648879062993

`∩[A125236(n+1), A158611(n+1)]-1`
-/

namespace A136241.P3955943648879062993
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A158611 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P3955943648879062993

/-! ## A136241.P7639726273710536673

`∩[A125236(n+1), A174090(n+1)]-1`
-/

namespace A136241.P7639726273710536673
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A174090 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P7639726273710536673

/-! ## A136241.P8524105229401307551

`∩[A125236(n+1), A175787(n+1)]-1`
-/

namespace A136241.P8524105229401307551
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A175787 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P8524105229401307551

/-! ## A136241.P2212478749067888012

`∩[A125236(n+1), A182986(n+1)]-1`
-/

namespace A136241.P2212478749067888012
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182986 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P2212478749067888012

/-! ## A136241.P7130030915760384720

`∩[A125236(n+1), A227231(n+1)]-1`
-/

namespace A136241.P7130030915760384720
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A227231 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P7130030915760384720

/-! ## A136241.P9411445802756221051

`∩[A125236(n+1), A284696(n+1)]-1`
-/

namespace A136241.P9411445802756221051
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A125236 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A284696 (n + 1)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136241.P9411445802756221051

/-! ## A136241.P11742482485021762195

`(A091568(n+1)+1)/p?[A002328(n+1)]`
-/

namespace A136241.P11742482485021762195
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A091568 (n + 1) + 1 : ℚ) / (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) : ℚ)

end

end A136241.P11742482485021762195

/-! ## A136241.P3678151476427460271

`∩[A006093(n+1), A045546(n+1)]`
-/

namespace A136241.P3678151476427460271
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006093 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045546 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136241.P3678151476427460271

/-!
# A136242: Numbers k among A008864 such that k^2 - k + 1 is prime.

The programs for A136242, there is no canonical definition to state claims against.
-/

/-! ## A136242.P11452434084609790065

`A053182(n+1)+1`
-/

namespace A136242.P11452434084609790065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053182 (n + 1) + 1

end

end A136242.P11452434084609790065

/-! ## A136242.P865051003721738238

`ceil(sqrt(A053183(1+n)))`
-/

namespace A136242.P865051003721738238
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A053183 (1 + n) : ℝ)⌉

end

end A136242.P865051003721738238

/-! ## A136242.P4317610691309908658

`record[A330833(1+n)+1]`
-/

namespace A136242.P4317610691309908658
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330833 (1 + n) + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136242.P4317610691309908658

/-! ## A136242.P2585375982110765703

`p?[A055638(n+1)]+1`
-/

namespace A136242.P2585375982110765703
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A136242.P2585375982110765703

/-! ## A136242.P8920910568014733005

`p?[A342690(n+1)]+1`
-/

namespace A136242.P8920910568014733005
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A136242.P8920910568014733005

/-! ## A136242.P11870990338845773074

`∩[A045309(n+1), A055638(n+1)]+1`
-/

namespace A136242.P11870990338845773074
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P11870990338845773074

/-! ## A136242.P3358631134827829304

`∩[A045309(n+1), A342690(n+1)]+1`
-/

namespace A136242.P3358631134827829304
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045309 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P3358631134827829304

/-! ## A136242.P130707098686609343

`∩[A015919(n+1), A342690(n+1)]+1`
-/

namespace A136242.P130707098686609343
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A015919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P130707098686609343

/-! ## A136242.P9752079630138299930

`∩[A073485(n+1), A342690(n+1)]+1`
-/

namespace A136242.P9752079630138299930
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A073485 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P9752079630138299930

/-! ## A136242.P13157066320791110537

`∩[A049596(n+1), A055638(n+1)]+1`
-/

namespace A136242.P13157066320791110537
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049596 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P13157066320791110537

/-! ## A136242.P13959517688644340623

`∩[A049596(n+1), A342690(n+1)]+1`
-/

namespace A136242.P13959517688644340623
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049596 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P13959517688644340623

/-! ## A136242.P3736070788228100534

`∩[A342690(n+1), A380468(n+1)]+1`
-/

namespace A136242.P3736070788228100534
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A380468 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P3736070788228100534

/-! ## A136242.P4921862270565989248

`∩[A040028(n+1), A055638(n+1)]+1`
-/

namespace A136242.P4921862270565989248
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040028 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P4921862270565989248

/-! ## A136242.P857902726985521137

`∩[A040036(n+1), A055638(n+1)]+1`
-/

namespace A136242.P857902726985521137
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040036 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P857902726985521137

/-! ## A136242.P11897123039319164887

`∩[A040044(n+1), A055638(n+1)]+1`
-/

namespace A136242.P11897123039319164887
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A040044 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055638 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P11897123039319164887

/-! ## A136242.P12960517296269602645

`∩[A000040(n+1), A342690(n+1)]+1`
-/

namespace A136242.P12960517296269602645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342690 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136242.P12960517296269602645

/-! ## A136242.P16998622739812974306

`A000203(A053182(n+1))`
-/

namespace A136242.P16998622739812974306
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A053182 (n + 1)).toNat

end

end A136242.P16998622739812974306

/-! ## A136242.P1718348625726762605

`∩[A008864(n+1), A055494(n+1)]`
-/

namespace A136242.P1718348625726762605
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136242.P1718348625726762605

/-! ## A136242.P6567609874196227802

`∩[A055494(n+1), A299763(n+1)]`
-/

namespace A136242.P6567609874196227802
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A055494 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136242.P6567609874196227802

/-!
# A136243: Numbers k in A008864 such that k^2 - k - 1 is prime.

The programs for A136243, there is no canonical definition to state claims against.
-/

/-! ## A136243.P6422341217684001485

`A053184(n+1)+1`
-/

namespace A136243.P6422341217684001485
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053184 (n + 1) + 1

end

end A136243.P6422341217684001485

/-! ## A136243.P2173025100162359487

`ceil(sqrt(A053185(1+n)))`
-/

namespace A136243.P2173025100162359487
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈Real.sqrt (A053185 (1 + n) : ℝ)⌉

end

end A136243.P2173025100162359487

/-! ## A136243.P13908749144663744895

`p?[A275059(n+1)]+1`
-/

namespace A136243.P13908749144663744895
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n) + 1

end

end A136243.P13908749144663744895

/-! ## A136243.P2711058524066913575

`∩[A009087(n+1), A275059(n+1)]+1`
-/

namespace A136243.P2711058524066913575
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A009087 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P2711058524066913575

/-! ## A136243.P6260176501501473477

`∩[A002328(n+1), A028815(n)]`
-/

namespace A136243.P6260176501501473477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028815 n

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136243.P6260176501501473477

/-! ## A136243.P15102482530073892049

`∩[A002328(n+1), A008864(n+1)]`
-/

namespace A136243.P15102482530073892049
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008864 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136243.P15102482530073892049

/-! ## A136243.P16034164401998687093

`∩[A002328(n+1), A299763(n+1)]`
-/

namespace A136243.P16034164401998687093
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A002328 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A299763 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136243.P16034164401998687093

/-! ## A136243.P12421277550914780427

`∩[A000040(n+1), A275059(n+1)]+1`
-/

namespace A136243.P12421277550914780427
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000040 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P12421277550914780427

/-! ## A136243.P11803004884888560122

`∩[A051948(n+1), A275059(n+1)]+1`
-/

namespace A136243.P11803004884888560122
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051948 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P11803004884888560122

/-! ## A136243.P12090292497443464893

`∩[A053813(n+1), A275059(n+1)]+1`
-/

namespace A136243.P12090292497443464893
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053813 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P12090292497443464893

/-! ## A136243.P1715903948341841611

`∩[A000430(n+1), A275059(n+1)]+1`
-/

namespace A136243.P1715903948341841611
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000430 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P1715903948341841611

/-! ## A136243.P2190319938606578856

`∩[A053577(n+1), A275059(n+1)]+1`
-/

namespace A136243.P2190319938606578856
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A053577 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P2190319938606578856

/-! ## A136243.P4796839771193517037

`∩[A050376(n+1), A275059(n+1)]+1`
-/

namespace A136243.P4796839771193517037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050376 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P4796839771193517037

/-! ## A136243.P7873504080117181477

`∩[A115919(n+1), A275059(n+1)]+1`
-/

namespace A136243.P7873504080117181477
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A115919 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P7873504080117181477

/-! ## A136243.P14225949217228443754

`∩[A128603(n+1), A275059(n+1)]+1`
-/

namespace A136243.P14225949217228443754
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A128603 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P14225949217228443754

/-! ## A136243.P14273665566890291539

`∩[A066191(n+1), A275059(n+1)]+1`
-/

namespace A136243.P14273665566890291539
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A066191 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P14273665566890291539

/-! ## A136243.P12365637081919063921

`∩[A079603(n+1), A275059(n+1)]+1`
-/

namespace A136243.P12365637081919063921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A079603 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275059 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n + 1

end

end A136243.P12365637081919063921

/-! ## A136243.P16661937067691506947

`A000203(A053184(n+1))`
-/

namespace A136243.P16661937067691506947
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000203 (A053184 (n + 1)).toNat

end

end A136243.P16661937067691506947

/-! ## A136243.P1529647644801886828

`A000010(floor(sqrt(A053185(n+1))))+2`
-/

namespace A136243.P1529647644801886828
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (Int.sqrt (A053185 (n + 1))).toNat + 2

end

end A136243.P1529647644801886828

/-! ## A136243.P5151928803138466074

`A000113(A053184(n+1))`
-/

namespace A136243.P5151928803138466074
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000113 (A053184 (n + 1)).toNat

end

end A136243.P5151928803138466074

/-!
# A136244: Least positive integer k such that 2k can be expressed as the sum of two primes in exactly n ways.

The programs for A136244, there is no canonical definition to state claims against.
-/

/-! ## A136244.P14290300940503305872

`A023036(n)/2`
-/

namespace A136244.P14290300940503305872
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A023036 n : ℚ) / 2

end

end A136244.P14290300940503305872

/-! ## A136244.P9758882838231208342

`ceil(A352296(n)/2)`
-/

namespace A136244.P9758882838231208342
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌈(A352296 n : ℚ) / 2⌉

end

end A136244.P9758882838231208342

/-! ## A136244.P11341102830455645131

`A352296(n)/A040000(n)`
-/

namespace A136244.P11341102830455645131
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A352296 n : ℚ) / (A040000 n : ℚ)

end

end A136244.P11341102830455645131

/-! ## A136244.P17134492161038734477

`A258713(n)+A154955(n+1)`
-/

namespace A136244.P17134492161038734477
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A258713 n + A154955 (n + 1)

end

end A136244.P17134492161038734477

/-! ## A136244.P14384978757937707287

`(A352296(n)+A000007(n))/2`
-/

namespace A136244.P14384978757937707287
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A352296 n + A000007 n : ℚ) / 2

end

end A136244.P14384978757937707287

/-! ## A136244.P5069612738640627090

`A054977(n)/2*A352296(n)`
-/

namespace A136244.P5069612738640627090
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A054977 n : ℚ) / 2 * (A352296 n : ℚ)

end

end A136244.P5069612738640627090

/-! ## A136244.P9923744668049104971

`xor(A019590(n+1), A258713(n))`
-/

namespace A136244.P9923744668049104971
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (A019590 (n + 1)) (A258713 n)

end

end A136244.P9923744668049104971

/-! ## A136244.P14156054651794143021

`xor(val(A002374(n+3), 3), A258713(n))`
-/

namespace A136244.P14156054651794143021
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor (SequenceMachineLib.valuation (A002374 (n + 3)).toNat 3 : ℤ) (A258713 n)

end

end A136244.P14156054651794143021

/-! ## A136244.P4409118607978217700

`A103391(A023036(n)+2)-2`
-/

namespace A136244.P4409118607978217700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103391 (A023036 n + 2).toNat - 2

end

end A136244.P4409118607978217700

/-! ## A136244.P1752292855111234538

`fo[A045917(n+1)]+1`
-/

namespace A136244.P1752292855111234538
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045917 (n + 1)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j = (n : ℤ)) 0 + 1

end

end A136244.P1752292855111234538

/-! ## A136244.P6752358693541472083

`A000217(A023036(n))%A023036(n%(n+1))`
-/

namespace A136244.P6752358693541472083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000217 (A023036 n).toNat) (A023036 (n % (n + 1)))

end

end A136244.P6752358693541472083

/-! ## A136244.P14216099541858908247

`A038572(A023036(n))`
-/

namespace A136244.P14216099541858908247
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A038572 (A023036 n).toNat

end

end A136244.P14216099541858908247

/-! ## A136244.P3361853849038920438

`A117358(4*A023036(n))`
-/

namespace A136244.P3361853849038920438
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A117358 (4 * A023036 n).toNat

end

end A136244.P3361853849038920438

/-! ## A136244.P8042200047988184752

`A001281(A023036(n))`
-/

namespace A136244.P8042200047988184752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001281 (A023036 n).toNat

end

end A136244.P8042200047988184752

/-! ## A136244.P2423634847742958824

`A004525(A352296(n))`
-/

namespace A136244.P2423634847742958824
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004525 (A352296 n).toNat

end

end A136244.P2423634847742958824

/-! ## A136244.P7548501712315056659

`A008619(A023036(n)-1)`
-/

namespace A136244.P7548501712315056659
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008619 (A023036 n - 1).toNat

end

end A136244.P7548501712315056659

/-! ## A136244.P12239796419175247943

`A032742(A023036(n)+2)-1`
-/

namespace A136244.P12239796419175247943
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A032742 (A023036 n + 2).toNat - 1

end

end A136244.P12239796419175247943

/-!
# A136245: a(n) = (1/n!)*Sum_{k=0..n} Stirling1(n,k)*A062208(k).

The programs for A136245, there is no canonical definition to state claims against.
-/

/-! ## A136245.P10334773620199919571

`A331277(A167614(n+2))`
-/

namespace A136245.P10334773620199919571
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A331277 (A167614 (n + 2)).toNat

end

end A136245.P10334773620199919571

/-!
# A136246: a(n) = (1/n!)*Sum_{k=0..n} (-1)^(n-k)*Stirling1(n,k)*A062208(k).

The programs for A136246, there is no canonical definition to state claims against.
-/

/-! ## A136246.P6773894808901013998

`A330942(A167614(n+2))`
-/

namespace A136246.P6773894808901013998
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A330942 (A167614 (n + 2)).toNat

end

end A136246.P6773894808901013998

/-!
# A136249: a(n) = -a(n-1) + 4*a(n-2) + 4*a(n-3), starting with 4, -2, 1.

The programs for A136249, the canonical program `A136249.P1576141953829235653` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136249 has offset 0).

The definition of A136249 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `-a(n-1)+4*a(n-2)+4*a(n-3)` (program `A136249.P1576141953829235653`, by `A136249.P1576141953829235653.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136249.P1773775418204685841

`ogf((4+2x-17x^2)/(1+x-4x^2-4x^3))`
-/

namespace A136249.P1773775418204685841
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, 2, -17] [1, 1, -4, -4] n

end

end A136249.P1773775418204685841

namespace A136249

/-- `ogf((4+2x-17x^2)/(1+x-4x^2-4x^3))` -/
def P1773775418204685841.Spec : Prop :=
  ∀ n, P1773775418204685841.a n = A136249 n

/-- Found by the tactic `generating_function`. -/
theorem P1773775418204685841.correct : P1773775418204685841.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136249, Nat.add_sub_cancel, A136249.P1773775418204685841.a, A136249.P1576141953829235653.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A136249

/-! ## A136249.P7629654025959436896

`2^(n-2)+5*(-1)^n*(1-2^(n-2))`
-/

namespace A136249.P7629654025959436896
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ) + (5 * (-1) ^ n : ℚ) * (1 - (2 : ℚ) ^ ((n : ℤ) - 2 : ℤ))

end

end A136249.P7629654025959436896

namespace A136249

/-- `2^(n-2)+5*(-1)^n*(1-2^(n-2))` -/
def P7629654025959436896.Spec : Prop :=
  ∀ n, P7629654025959436896.a n = (A136249 n : ℚ)

/-- Found by the tactic `recursion_induction_closers`. -/
theorem P7629654025959436896.correct : P7629654025959436896.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [A136249, Nat.add_sub_cancel, A136249.P7629654025959436896.a, A136249.P1576141953829235653.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 3 =>
      have h1 := ih (m + 2) (by omega)
      have h2 := ih (m + 1) (by omega)
      have h3 := ih m (by omega)
      simp only [A136249, Nat.add_sub_cancel, A136249.P7629654025959436896.a, A136249.P1576141953829235653.a, SequenceMachineLib.memo_apply] at h1 h2 h3 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega, show m + 2 < m + 3 by omega, show m + 1 < m + 3 by omega, show m < m + 3 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 ⊢
      rw [← h1, ← h2, ← h3]
      first | (simp (disch := norm_num) only [zpow_add₀, zpow_sub₀, zpow_mul, zpow_natCast, zpow_ofNat, zpow_one, zpow_neg]; (try field_simp); ring1)

end A136249

/-! ## A136249.P1576141953829235653

`-a(n-1)+4*a(n-2)+4*a(n-3)` with `a(0)=4, a(1)=-2, a(2)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136249

/-- `-a(n-1)+4*a(n-2)+4*a(n-3)` -/
def P1576141953829235653.Spec : Prop :=
  ∀ n, P1576141953829235653.a n = A136249 n

theorem P1576141953829235653.correct : P1576141953829235653.Spec := by
  intro n
  simp only [A136249]

end A136249

/-! ## A136249.P14719978576958219113

`(5-A084221(n))*A033999(n)`
-/

namespace A136249.P14719978576958219113
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (5 - A084221 n) * A033999 n

end

end A136249.P14719978576958219113

namespace A136249

/-- `(5-A084221(n))*A033999(n)` -/
def P14719978576958219113.Spec : Prop :=
  ∀ n, P14719978576958219113.a n = A136249 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14719978576958219113.correct : P14719978576958219113.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136249] [A136249.P14719978576958219113.a, A136249.P1576141953829235653.a] [A033999, A033999.P17703899380244199787.a, A084221, A084221.P15507329157837771757.a]

end A136249

/-! ## A136249.P4443501079598042695

`Δ[A167193(A004442(n))+A010685(n)]`
-/

namespace A136249.P4443501079598042695
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A167193 (A004442 n).toNat + A010685 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A136249.P4443501079598042695

namespace A136249

/-- `Δ[A167193(A004442(n))+A010685(n)]` -/
def P4443501079598042695.Spec : Prop :=
  ∀ n, P4443501079598042695.a n = A136249 n

end A136249

/-! ## A136249.P4567399617153364183

`(5-A084221(n))/A033999(n)^A050795(n+1)`
-/

namespace A136249.P4567399617153364183
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 - A084221 n : ℚ) / (A033999 n : ℚ) ^ (A050795 (n + 1) : ℤ)

end

end A136249.P4567399617153364183

namespace A136249

/-- `(5-A084221(n))/A033999(n)^A050795(n+1)` -/
def P4567399617153364183.Spec : Prop :=
  ∀ n, P4567399617153364183.a n = (A136249 n : ℚ)

end A136249

/-! ## A136249.P3871774958860268047

`(5-A084221(n))/A033999(n)^A092218(n+1)`
-/

namespace A136249.P3871774958860268047
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 - A084221 n : ℚ) / (A033999 n : ℚ) ^ (A092218 (n + 1) : ℤ)

end

end A136249.P3871774958860268047

namespace A136249

/-- `(5-A084221(n))/A033999(n)^A092218(n+1)` -/
def P3871774958860268047.Spec : Prop :=
  ∀ n, P3871774958860268047.a n = (A136249 n : ℚ)

end A136249

/-! ## A136249.P8155515863050850076

`(5-A084221(n))/A033999(n)^A133559(n+1)`
-/

namespace A136249.P8155515863050850076
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 - A084221 n : ℚ) / (A033999 n : ℚ) ^ (A133559 (n + 1) : ℤ)

end

end A136249.P8155515863050850076

namespace A136249

/-- `(5-A084221(n))/A033999(n)^A133559(n+1)` -/
def P8155515863050850076.Spec : Prop :=
  ∀ n, P8155515863050850076.a n = (A136249 n : ℚ)

end A136249

/-! ## A136249.P15780154715412998694

`(5-A084221(n))/A033999(n)^A171602(n+1)`
-/

namespace A136249.P15780154715412998694
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (5 - A084221 n : ℚ) / (A033999 n : ℚ) ^ (A171602 (n + 1) : ℤ)

end

end A136249.P15780154715412998694

namespace A136249

/-- `(5-A084221(n))/A033999(n)^A171602(n+1)` -/
def P15780154715412998694.Spec : Prop :=
  ∀ n, P15780154715412998694.a n = (A136249 n : ℚ)

end A136249

/-!
# A136250: Numbers n such that optimal normal basis exists for GF(2^n) over GF(2).

The programs for A136250, there is no canonical definition to state claims against.
-/

/-! ## A136250.P16511615161184940923

`∪[A054639(n+1), A071642(n+2)]`
-/

namespace A136250.P16511615161184940923
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071642 (n + 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P16511615161184940923

/-! ## A136250.P3156689936955212519

`record[lcm(A007735(1+n), A118106(n+1))]`
-/

namespace A136250.P3156689936955212519
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A007735 (1 + n)) (A118106 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136250.P3156689936955212519

/-! ## A136250.P10002143051107155451

`∪[A054639(n+1), record[A014664(n+2)]]`
-/

namespace A136250.P10002143051107155451
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014664 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P10002143051107155451

/-! ## A136250.P7603010782704139653

`∪[A071642(n+2), record[A082654(n+2)]]`
-/

namespace A136250.P7603010782704139653
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A071642 (n + 2)

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A082654 (n + 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f3 (SequenceMachineLib.nth (fun j => ∀ l < j, f3 l < f3 j) n)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P7603010782704139653

/-! ## A136250.P13145006110457051502

`∪[A001122(n+1)-1, A054639(n+1)]`
-/

namespace A136250.P13145006110457051502
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (n + 1) - 1

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P13145006110457051502

/-! ## A136250.P12249539586671433553

`∪[A054639(n+1), A050229(n+2)-1]`
-/

namespace A136250.P12249539586671433553
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A050229 (n + 2) - 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P12249539586671433553

/-! ## A136250.P10715094938342106844

`∪[A001122(n+1), A137606(n+2)]-1`
-/

namespace A136250.P10715094938342106844
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001122 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137606 (n + 2)

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n : ℤ) - 1

end

end A136250.P10715094938342106844

/-! ## A136250.P8155740818121170939

`∪[2*A163782(n+1), A054639(n+1)]`
-/

namespace A136250.P8155740818121170939
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A163782 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P8155740818121170939

/-! ## A136250.P17508283039485560285

`record[A026741(A054703(n+1))-A000035(n)]`
-/

namespace A136250.P17508283039485560285
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A054703 (n + 1)).toNat - A000035 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136250.P17508283039485560285

/-! ## A136250.P8419288816569087190

`record[A026741(A000034(n)*A007733(n+1))]`
-/

namespace A136250.P8419288816569087190
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A000034 n * A007733 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136250.P8419288816569087190

/-! ## A136250.P12423470961386600015

`∪[A000010(A001122(n+1)), A054639(n+1)]`
-/

namespace A136250.P12423470961386600015
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000010 (A001122 (n + 1)).toNat

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054639 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136250.P12423470961386600015

/-! ## A136250.P7477372841377373787

`record[A026741(A054703(n+1))-A007814(n+1)]`
-/

namespace A136250.P7477372841377373787
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A054703 (n + 1)).toNat - A007814 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136250.P7477372841377373787

/-! ## A136250.P1483332656684942698

`record[A026741(A054703(n+1))-A129308(n+1)]`
-/

namespace A136250.P1483332656684942698
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A054703 (n + 1)).toNat - A129308 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136250.P1483332656684942698

/-! ## A136250.P10982035866894523530

`record[A026741(A054703(n+1))-A244415(n+1)]`
-/

namespace A136250.P10982035866894523530
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A026741 (A054703 (n + 1)).toNat - A244415 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136250.P10982035866894523530

/-!
# A136251: a(n) = n-th prime reduced modulo the sum of its digits.

The programs for A136251, the canonical program `A136251.P2724709432083116831` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136251 has offset 1).

The definition of A136251 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136251.P2724709432083116831

`A070635(A000040(n+1))`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A136251

/-- `A070635(A000040(n+1))` -/
def P2724709432083116831.Spec : Prop :=
  ∀ n, P2724709432083116831.a n = A136251 (n + 1)

theorem P2724709432083116831.correct : P2724709432083116831.Spec := by
  intro n
  simp only [A136251, Nat.add_sub_cancel]

end A136251

/-! ## A136251.P10436030816178867746

`A000040(n+1)%A007605(n+1)`
-/

namespace A136251.P10436030816178867746
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) (A007605 (n + 1))

end

end A136251.P10436030816178867746

namespace A136251

/-- `A000040(n+1)%A007605(n+1)` -/
def P10436030816178867746.Spec : Prop :=
  ∀ n, P10436030816178867746.a n = A136251 (n + 1)

end A136251

/-! ## A136251.P2957624089063482484

`A065073(n+1)%A007605(n+1)`
-/

namespace A136251.P2957624089063482484
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A065073 (n + 1)) (A007605 (n + 1))

end

end A136251.P2957624089063482484

namespace A136251

/-- `A065073(n+1)%A007605(n+1)` -/
def P2957624089063482484.Spec : Prop :=
  ∀ n, P2957624089063482484.a n = A136251 (n + 1)

end A136251

/-! ## A136251.P5853476806759826532

`A068395(n+1)%A007605(n+1)`
-/

namespace A136251.P5853476806759826532
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A068395 (n + 1)) (A007605 (n + 1))

end

end A136251.P5853476806759826532

namespace A136251

/-- `A068395(n+1)%A007605(n+1)` -/
def P5853476806759826532.Spec : Prop :=
  ∀ n, P5853476806759826532.a n = A136251 (n + 1)

end A136251

/-! ## A136251.P17057816813159394990

`p?[-xor(1, -n)]%∑{digits}[A014692(n+1)+n, #]`
-/

namespace A136251.P17057816813159394990
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -Int.xor 1 (-(n : ℤ))

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014692 (n + 1) + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)) ((((SequenceMachineLib.digits10 (f2 n).natAbs).map fun (x : ℕ) => x).sum : ℕ) : ℤ)

end

end A136251.P17057816813159394990

namespace A136251

/-- `p?[-xor(1, -n)]%∑{digits}[A014692(n+1)+n, #]` -/
def P17057816813159394990.Spec : Prop :=
  ∀ n, P17057816813159394990.a n = A136251 (n + 1)

end A136251

/-! ## A136251.P9441743781619752248

`A070635(p?[xor(1, n)])`
-/

namespace A136251.P9441743781619752248
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A070635 (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n))

end

end A136251.P9441743781619752248

namespace A136251

/-- `A070635(p?[xor(1, n)])` -/
def P9441743781619752248.Spec : Prop :=
  ∀ n, P9441743781619752248.a n = A136251 (n + 1)

end A136251

/-! ## A136251.P16522047563143414278

`p?[n%3+n]%A007953(p?[xor(1, n)+1])`
-/

namespace A136251.P16522047563143414278
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n % 3 + n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 1 n + 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n) : ℤ) (A007953 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n)))

end

end A136251.P16522047563143414278

namespace A136251

/-- `p?[n%3+n]%A007953(p?[xor(1, n)+1])` -/
def P16522047563143414278.Spec : Prop :=
  ∀ n, P16522047563143414278.a n = A136251 (n + 1)

end A136251

/-! ## A136251.P9830904352394896838

`A160656(n+1)%A007605(n+1)`
-/

namespace A136251.P9830904352394896838
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A160656 (n + 1)) (A007605 (n + 1))

end

end A136251.P9830904352394896838

namespace A136251

/-- `A160656(n+1)%A007605(n+1)` -/
def P9830904352394896838.Spec : Prop :=
  ∀ n, P9830904352394896838.a n = A136251 (n + 1)

end A136251

/-!
# A136252: a(n) = a(n-1) + 2*a(n-2) - 2*a(n-3).

The programs for A136252, the canonical program `A136252.P7551971410749650697` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136252 has offset 0).

The definition of A136252 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+2*a(n-2)-2*a(n-3)` (program `A136252.P7551971410749650697`, by `A136252.P7551971410749650697.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136252.P13894697217360018516

`ogf((1+2x)/(1-x-2x^2+2x^3))`
-/

namespace A136252.P13894697217360018516
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2] [1, -1, -2, 2] n

end

end A136252.P13894697217360018516

namespace A136252

/-- `ogf((1+2x)/(1-x-2x^2+2x^3))` -/
def P13894697217360018516.Spec : Prop :=
  ∀ n, P13894697217360018516.a n = A136252 n

/-- Found by the tactic `generating_function`. -/
theorem P13894697217360018516.correct : P13894697217360018516.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136252, Nat.add_sub_cancel, A136252.P13894697217360018516.a, A136252.P7551971410749650697.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A136252

/-! ## A136252.P6985121219445844768

`2*a(n-2)+3` with `a(0)=1, a(1)=3`
-/

namespace A136252.P6985121219445844768
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  2 * a (n - 2) + 3

end

end A136252.P6985121219445844768

namespace A136252

/-- `2*a(n-2)+3` -/
def P6985121219445844768.Spec : Prop :=
  ∀ n, (P6985121219445844768.a n : ℤ) = A136252 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6985121219445844768.correct : P6985121219445844768.Spec := by
  sequence_tactic Tactics.keepers_merged [A136252] [A136252.P6985121219445844768.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P11705993350497279863

`A027383(n+1)-1`
-/

namespace A136252.P11705993350497279863
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A027383 (n + 1) - 1

end

end A136252.P11705993350497279863

namespace A136252

/-- `A027383(n+1)-1` -/
def P11705993350497279863.Spec : Prop :=
  ∀ n, P11705993350497279863.a n = A136252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11705993350497279863.correct : P11705993350497279863.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136252] [A136252.P11705993350497279863.a, A136252.P7551971410749650697.a] [A027383, A027383.P10469167402787846246.a]

end A136252

/-! ## A136252.P7551971410749650697

`a(n-1)+2*a(n-2)-2*a(n-3)` with `a(0)=1, a(1)=3, a(2)=5`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136252

/-- `a(n-1)+2*a(n-2)-2*a(n-3)` -/
def P7551971410749650697.Spec : Prop :=
  ∀ n, P7551971410749650697.a n = A136252 n

theorem P7551971410749650697.correct : P7551971410749650697.Spec := by
  intro n
  simp only [A136252]

end A136252

/-! ## A136252.P17386928600592998223

`∑[2^ceil(n/2)]`
-/

namespace A136252.P17386928600592998223
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (⌈(n : ℚ) / 2⌉ : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136252.P17386928600592998223

namespace A136252

/-- `∑[2^ceil(n/2)]` -/
def P17386928600592998223.Spec : Prop :=
  ∀ n, P17386928600592998223.a n = (A136252 n : ℚ)

end A136252

/-! ## A136252.P10503047519923230134

`∑[2*a(n-2)]` with `a(0)=1, a(1)=2`
-/

namespace A136252.P10503047519923230134
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  2 * f1 (n - 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136252.P10503047519923230134

namespace A136252

/-- `∑[2*a(n-2)]` -/
def P10503047519923230134.Spec : Prop :=
  ∀ n, (P10503047519923230134.a n : ℤ) = A136252 n

/-- Found by the tactic `keepers_merged`. -/
theorem P10503047519923230134.correct : P10503047519923230134.Spec := by
  sequence_tactic Tactics.keepers_merged [A136252] [A136252.P10503047519923230134.f1, A136252.P10503047519923230134.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P16857279090885762219

`∑[∏[3-a(n-1)]]` with `a(0)=1`
-/

namespace A136252.P16857279090885762219
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  3 - f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136252.P16857279090885762219

namespace A136252

/-- `∑[∏[3-a(n-1)]]` -/
def P16857279090885762219.Spec : Prop :=
  ∀ n, P16857279090885762219.a n = A136252 n

end A136252

/-! ## A136252.P2529869835096217094

`or(1, ∑[∏[gcd(2, n+1)]])`
-/

namespace A136252.P2529869835096217094
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.gcd 2 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.lor 1 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136252.P2529869835096217094

namespace A136252

/-- `or(1, ∑[∏[gcd(2, n+1)]])` -/
def P2529869835096217094.Spec : Prop :=
  ∀ n, (P2529869835096217094.a n : ℤ) = A136252 n

end A136252

/-! ## A136252.P5817796512844740246

`lcm(2, a(n-2))+3` with `a(0)=1, a(1)=3`
-/

namespace A136252.P5817796512844740246
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  Nat.lcm 2 (a (n - 2)) + 3

end

end A136252.P5817796512844740246

namespace A136252

/-- `lcm(2, a(n-2))+3` -/
def P5817796512844740246.Spec : Prop :=
  ∀ n, (P5817796512844740246.a n : ℤ) = A136252 n

end A136252

/-! ## A136252.P120349138396454808

`∑[2^∑[1-a(n-1)]]` with `a(0)=0`
-/

namespace A136252.P120349138396454808
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f2 =>
  1 - f2 (n - 1)

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (2 : ℚ) ^ (∑ j ∈ Finset.range (n + 1), f2 j : ℤ)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136252.P120349138396454808

namespace A136252

/-- `∑[2^∑[1-a(n-1)]]` -/
def P120349138396454808.Spec : Prop :=
  ∀ n, P120349138396454808.a n = (A136252 n : ℚ)

end A136252

/-! ## A136252.P13114098511502148378

`5-2*(1-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A136252.P13114098511502148378
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  5 - 2 * (1 - a (n - 2))

end

end A136252.P13114098511502148378

namespace A136252

/-- `5-2*(1-a(n-2))` -/
def P13114098511502148378.Spec : Prop :=
  ∀ n, P13114098511502148378.a n = A136252 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13114098511502148378.correct : P13114098511502148378.Spec := by
  sequence_tactic Tactics.keepers_merged [A136252] [A136252.P13114098511502148378.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P4238606440670835994

`∑[a(n-2)/(1-1/2)]` with `a(0)=1, a(1)=2`
-/

namespace A136252.P4238606440670835994
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 2] fun n f1 =>
  f1 (n - 2) / (1 - (1 : ℚ) / 2)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136252.P4238606440670835994

namespace A136252

/-- `∑[a(n-2)/(1-1/2)]` -/
def P4238606440670835994.Spec : Prop :=
  ∀ n, P4238606440670835994.a n = (A136252 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P4238606440670835994.correct : P4238606440670835994.Spec := by
  sequence_tactic Tactics.offset_window_closers [A136252] [A136252.P4238606440670835994.f1, A136252.P4238606440670835994.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P13227496276377224447

`a(n-2)+a(n-2)+3` with `a(0)=1, a(1)=3`
-/

namespace A136252.P13227496276377224447
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) + (a (n - 2) + 3)

end

end A136252.P13227496276377224447

namespace A136252

/-- `a(n-2)+a(n-2)+3` -/
def P13227496276377224447.Spec : Prop :=
  ∀ n, (P13227496276377224447.a n : ℤ) = A136252 n

/-- Found by the tactic `keepers_merged`. -/
theorem P13227496276377224447.correct : P13227496276377224447.Spec := by
  sequence_tactic Tactics.keepers_merged [A136252] [A136252.P13227496276377224447.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P17477789770941334269

`3-a(n-2)/(1/2-1)` with `a(0)=1, a(1)=3`
-/

namespace A136252.P17477789770941334269
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 3] fun n a =>
  3 - a (n - 2) / ((1 : ℚ) / 2 - 1)

end

end A136252.P17477789770941334269

namespace A136252

/-- `3-a(n-2)/(1/2-1)` -/
def P17477789770941334269.Spec : Prop :=
  ∀ n, P17477789770941334269.a n = (A136252 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P17477789770941334269.correct : P17477789770941334269.Spec := by
  sequence_tactic Tactics.offset_window_closers [A136252] [A136252.P17477789770941334269.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P4389145164302915250

`4-floor(1-a(n-2)-a(n-2))` with `a(0)=1, a(1)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A136252.P4389145164302915250
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 - (1 - a (n - 2) - a (n - 2))

end

end A136252.P4389145164302915250

namespace A136252

/-- `4-floor(1-a(n-2)-a(n-2))` -/
def P4389145164302915250.Spec : Prop :=
  ∀ n, P4389145164302915250.a n = A136252 n

/-- Found by the tactic `keepers_merged`. -/
theorem P4389145164302915250.correct : P4389145164302915250.Spec := by
  sequence_tactic Tactics.keepers_merged [A136252] [A136252.P4389145164302915250.a, A136252.P7551971410749650697.a] []

end A136252

/-! ## A136252.P16798087294860237908

`(3-(n+1)%2)*2^floor((n+2)/2)-3`
-/

namespace A136252.P16798087294860237908
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (3 - (((n + 1) % 2 : ℕ) : ℤ) : ℚ) * (2 : ℚ) ^ (⌊(n + 2 : ℚ) / 2⌋ : ℤ) - 3

end

end A136252.P16798087294860237908

namespace A136252

/-- `(3-(n+1)%2)*2^floor((n+2)/2)-3` -/
def P16798087294860237908.Spec : Prop :=
  ∀ n, P16798087294860237908.a n = (A136252 n : ℚ)

end A136252

/-! ## A136252.P11479541619465535578

`4-((1-a(n-2))%a(n-1)-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A136252.P11479541619465535578
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  4 - (Int.tmod (1 - a (n - 2)) (a (n - 1)) - a (n - 2))

end

end A136252.P11479541619465535578

namespace A136252

/-- `4-((1-a(n-2))%a(n-1)-a(n-2))` -/
def P11479541619465535578.Spec : Prop :=
  ∀ n, P11479541619465535578.a n = A136252 n

end A136252

/-! ## A136252.P13544158264417488470

`a(n-2)-(gcd(4, a(n-2))-4-a(n-2))` with `a(0)=1, a(1)=3`
-/

namespace A136252.P13544158264417488470
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3] fun n a =>
  a (n - 2) - ((Int.gcd 4 (a (n - 2)) : ℤ) - 4 - a (n - 2))

end

end A136252.P13544158264417488470

namespace A136252

/-- `a(n-2)-(gcd(4, a(n-2))-4-a(n-2))` -/
def P13544158264417488470.Spec : Prop :=
  ∀ n, P13544158264417488470.a n = A136252 n

end A136252

/-! ## A136252.P13892211224541395315

`A354788(n+1)`
-/

namespace A136252.P13892211224541395315
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354788 (n + 1)

end

end A136252.P13892211224541395315

namespace A136252

/-- `A354788(n+1)` -/
def P13892211224541395315.Spec : Prop :=
  ∀ n, P13892211224541395315.a n = A136252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13892211224541395315.correct : P13892211224541395315.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136252] [A136252.P13892211224541395315.a, A136252.P7551971410749650697.a] [A354788, A354788.P1745640906997143074.a]

end A136252

/-! ## A136252.P14105526510409186519

`A347789(n+1)+1`
-/

namespace A136252.P14105526510409186519
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347789 (n + 1) + 1

end

end A136252.P14105526510409186519

namespace A136252

/-- `A347789(n+1)+1` -/
def P14105526510409186519.Spec : Prop :=
  ∀ n, P14105526510409186519.a n = A136252 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14105526510409186519.correct : P14105526510409186519.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136252] [A136252.P14105526510409186519.a, A136252.P7551971410749650697.a] [A347789, A347789.P16837584105902591356.a]

end A136252

/-!
# A136253: Highly composite numbers which are divisible by all smaller highly composite numbers.

The programs for A136253, there is no canonical definition to state claims against.
-/

/-! ## A136253.P1069118864543859801

`lcm(2^ceil(log2(n+1)), comp[8*n-3]!)`
-/

namespace A136253.P1069118864543859801
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (8 * n : ℤ) - 3

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (SequenceMachineLib.roundAway ((2 : ℚ) ^ (⌈Real.logb 2 (n + 1 : ℝ)⌉ : ℤ))) (Nat.factorial (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n) : ℤ)

end

end A136253.P1069118864543859801

/-! ## A136253.P10581704894712610313

`∏[gcd(∑[2*n], A319670(n))]`
-/

namespace A136253.P10581704894712610313
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd ((∑ j ∈ Finset.range (n + 1), f2 j : ℕ) : ℤ) (A319670 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A136253.P10581704894712610313

/-! ## A136253.P12415061645573953289

`A057340(2*a(n-2))` with `a(0)=1, a(1)=2, a(2)=4`
-/

namespace A136253.P12415061645573953289
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2, 4] fun n a =>
  A057340 (2 * a (n - 2)).toNat

end

end A136253.P12415061645573953289

/-!
# A136254: Generator for the finite sequence A053016.

The programs for A136254, the canonical program `A136254.P5029994408684331703` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136254 has offset 0).

The definition of A136254 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136254.P671465283940590894

`ogf((4-10x+8x^2)/(1-4x+6x^2-4x^3+x^4))`
-/

namespace A136254.P671465283940590894
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [4, -10, 8] [1, -4, 6, -4, 1] n

end

end A136254.P671465283940590894

namespace A136254

/-- `ogf((4-10x+8x^2)/(1-4x+6x^2-4x^3+x^4))` -/
def P671465283940590894.Spec : Prop :=
  ∀ n, P671465283940590894.a n = A136254 n

/-- Found by the tactic `generating_function`. -/
theorem P671465283940590894.correct : P671465283940590894.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136254, Nat.add_sub_cancel, A136254.P671465283940590894.a, A136254.P5029994408684331703.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A136254

/-! ## A136254.P13806562945432043403

`n^3/3-n²+8*n/3+4`
-/

namespace A136254.P13806562945432043403
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (n ^ 3 : ℚ) / 3 - (n ^ 2 : ℚ) + (8 * n : ℚ) / 3 + 4

end

end A136254.P13806562945432043403

namespace A136254

/-- `n^3/3-n²+8*n/3+4` -/
def P13806562945432043403.Spec : Prop :=
  ∀ n, P13806562945432043403.a n = (A136254 n : ℚ)

/-- Found by the tactic `recursion_induction`. -/
theorem P13806562945432043403.correct : P13806562945432043403.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [A136254, Nat.add_sub_cancel, A136254.P13806562945432043403.a, A136254.P5029994408684331703.a, SequenceMachineLib.memo_apply, SequenceMachineLib.rec_of_lt]
      try norm_num
    | m + 4 =>
      have h1 := ih (m + 3) (by omega)
      have h2 := ih (m + 2) (by omega)
      have h3 := ih (m + 1) (by omega)
      have h4 := ih m (by omega)
      simp only [A136254, Nat.add_sub_cancel, A136254.P13806562945432043403.a, A136254.P5029994408684331703.a, SequenceMachineLib.memo_apply] at h1 h2 h3 h4 ⊢
      rw [SequenceMachineLib.rec_of_le _ _ (by simp)]
      simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega, show m + 3 < m + 4 by omega, show m + 2 < m + 4 by omega, show m + 1 < m + 4 by omega, show m < m + 4 by omega, ↓reduceIte]
      push_cast at h1 h2 h3 h4 ⊢
      rw [← h1, ← h2, ← h3, ← h4]
      first | ring1 | ring_nf | (field_simp; (first | ring1 | ring_nf)) | omega | (push_cast; ring_nf) | nlinarith

end A136254

/-! ## A136254.P5029994408684331703

`4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` with `a(0)=4, a(1)=6, a(2)=8, a(3)=12`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136254

/-- `4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4)` -/
def P5029994408684331703.Spec : Prop :=
  ∀ n, P5029994408684331703.a n = A136254 n

theorem P5029994408684331703.correct : P5029994408684331703.Spec := by
  intro n
  simp only [A136254]

end A136254

/-! ## A136254.P5617353509834966815

`∑[∑{#}[2, (n-#)^#]]`
-/

namespace A136254.P5617353509834966815
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ k ∈ Finset.range (f2 n + 1), ((n : ℤ) - (k : ℤ)) ^ k

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P5617353509834966815

namespace A136254

/-- `∑[∑{#}[2, (n-#)^#]]` -/
def P5617353509834966815.Spec : Prop :=
  ∀ n, P5617353509834966815.a n = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P5617353509834966815.correct : P5617353509834966815.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P5617353509834966815.f2, A136254.P5617353509834966815.f1, A136254.P5617353509834966815.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P11086008722136992380

`2*(2+C(n, 3)+n)`
-/

namespace A136254.P11086008722136992380
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * (2 + (Nat.choose n 3 + n))

end

end A136254.P11086008722136992380

namespace A136254

/-- `2*(2+C(n, 3)+n)` -/
def P11086008722136992380.Spec : Prop :=
  ∀ n, (P11086008722136992380.a n : ℤ) = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11086008722136992380.correct : P11086008722136992380.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P11086008722136992380.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P8112738388799045337

`∑[lcm(n-1, n-2)+2]`
-/

namespace A136254.P8112738388799045337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm ((n : ℤ) - 1) ((n : ℤ) - 2) + 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P8112738388799045337

namespace A136254

/-- `∑[lcm(n-1, n-2)+2]` -/
def P8112738388799045337.Spec : Prop :=
  ∀ n, (P8112738388799045337.a n : ℤ) = A136254 n

end A136254

/-! ## A136254.P7846947551929495341

`∑[2*(2-(n-C(n, 2)))]`
-/

namespace A136254.P7846947551929495341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * (2 - ((n : ℤ) - (Nat.choose n 2 : ℤ)))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P7846947551929495341

namespace A136254

/-- `∑[2*(2-(n-C(n, 2)))]` -/
def P7846947551929495341.Spec : Prop :=
  ∀ n, P7846947551929495341.a n = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P7846947551929495341.correct : P7846947551929495341.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P7846947551929495341.f1, A136254.P7846947551929495341.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P6453436819761814016

`∑[∑[2+a(n-1)]]` with `a(0)=4, a(1)=-2`
-/

namespace A136254.P6453436819761814016
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4, -2] fun n f2 =>
  2 + f2 (n - 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P6453436819761814016

namespace A136254

/-- `∑[∑[2+a(n-1)]]` -/
def P6453436819761814016.Spec : Prop :=
  ∀ n, P6453436819761814016.a n = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P6453436819761814016.correct : P6453436819761814016.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P6453436819761814016.f2, A136254.P6453436819761814016.f1, A136254.P6453436819761814016.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P1028903214668702315

`∑[8-∑[a(n-1)-2]]` with `a(0)=4`
-/

namespace A136254.P1028903214668702315
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.rec [4] fun n f2 =>
  f2 (n - 1) - 2

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  8 - ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P1028903214668702315

namespace A136254

/-- `∑[8-∑[a(n-1)-2]]` -/
def P1028903214668702315.Spec : Prop :=
  ∀ n, P1028903214668702315.a n = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1028903214668702315.correct : P1028903214668702315.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P1028903214668702315.f2, A136254.P1028903214668702315.f1, A136254.P1028903214668702315.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P12119089388523832033

`a(n-1)+(n-2)²+n` with `a(0)=4`
-/

namespace A136254.P12119089388523832033
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  a (n - 1) + ((n : ℤ) - 2) ^ 2 + (n : ℤ)

end

end A136254.P12119089388523832033

namespace A136254

/-- `a(n-1)+(n-2)²+n` -/
def P12119089388523832033.Spec : Prop :=
  ∀ n, P12119089388523832033.a n = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P12119089388523832033.correct : P12119089388523832033.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P12119089388523832033.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P12324295665671080634

`-∑[n-1-or(2, (1-n)²)]`
-/

namespace A136254.P12324295665671080634
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - Int.lor 2 ((1 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136254.P12324295665671080634

namespace A136254

/-- `-∑[n-1-or(2, (1-n)²)]` -/
def P12324295665671080634.Spec : Prop :=
  ∀ n, P12324295665671080634.a n = A136254 n

end A136254

/-! ## A136254.P1725646136365663510

`-∑[n-1-xor(2, (1-n)²)]`
-/

namespace A136254.P1725646136365663510
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1 - Int.xor 2 ((1 - (n : ℤ)) ^ 2)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136254.P1725646136365663510

namespace A136254

/-- `-∑[n-1-xor(2, (1-n)²)]` -/
def P1725646136365663510.Spec : Prop :=
  ∀ n, P1725646136365663510.a n = A136254 n

end A136254

/-! ## A136254.P95791802751135584

`∑[or(2, (n-1)²)]-∑[n-1]`
-/

namespace A136254.P95791802751135584
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.lor 2 (((n : ℤ) - 1) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A136254.P95791802751135584

namespace A136254

/-- `∑[or(2, (n-1)²)]-∑[n-1]` -/
def P95791802751135584.Spec : Prop :=
  ∀ n, P95791802751135584.a n = A136254 n

end A136254

/-! ## A136254.P9862670574434649390

`∑[xor(2, (n-1)²)]-∑[n-1]`
-/

namespace A136254.P9862670574434649390
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.xor 2 (((n : ℤ) - 1) ^ 2)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j - ∑ j ∈ Finset.range (n + 1), f2 j

end

end A136254.P9862670574434649390

namespace A136254

/-- `∑[xor(2, (n-1)²)]-∑[n-1]` -/
def P9862670574434649390.Spec : Prop :=
  ∀ n, P9862670574434649390.a n = A136254 n

end A136254

/-! ## A136254.P14784903210022764345

`4-(n*(3-n)-a(n-1))` with `a(0)=4`
-/

namespace A136254.P14784903210022764345
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [4] fun n a =>
  4 - ((n : ℤ) * (3 - (n : ℤ)) - a (n - 1))

end

end A136254.P14784903210022764345

namespace A136254

/-- `4-(n*(3-n)-a(n-1))` -/
def P14784903210022764345.Spec : Prop :=
  ∀ n, P14784903210022764345.a n = A136254 n

/-- Found by the tactic `keepers_merged`. -/
theorem P14784903210022764345.correct : P14784903210022764345.Spec := by
  sequence_tactic Tactics.keepers_merged [A136254] [A136254.P14784903210022764345.a, A136254.P5029994408684331703.a] []

end A136254

/-! ## A136254.P5259796268223495743

`∑[A022958(n)²+n]`
-/

namespace A136254.P5259796268223495743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022958 n ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P5259796268223495743

namespace A136254

/-- `∑[A022958(n)²+n]` -/
def P5259796268223495743.Spec : Prop :=
  ∀ n, P5259796268223495743.a n = A136254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P5259796268223495743.correct : P5259796268223495743.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136254] [A136254.P5259796268223495743.f1, A136254.P5259796268223495743.a, A136254.P5029994408684331703.a] [A022958, A022958.P1044776346471009207.a]

end A136254

/-! ## A136254.P14234071241906631177

`∑[A023444(n)²+n]`
-/

namespace A136254.P14234071241906631177
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A023444 n ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P14234071241906631177

namespace A136254

/-- `∑[A023444(n)²+n]` -/
def P14234071241906631177.Spec : Prop :=
  ∀ n, P14234071241906631177.a n = A136254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14234071241906631177.correct : P14234071241906631177.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136254] [A136254.P14234071241906631177.f1, A136254.P14234071241906631177.a, A136254.P5029994408684331703.a] [A023444, A023444.P8712163668128210297.a]

end A136254

/-! ## A136254.P6999600190811573645

`∑[A236257(n+1)-n²]`
-/

namespace A136254.P6999600190811573645
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A236257 (n + 1) - (n ^ 2 : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P6999600190811573645

namespace A136254

/-- `∑[A236257(n+1)-n²]` -/
def P6999600190811573645.Spec : Prop :=
  ∀ n, P6999600190811573645.a n = A136254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6999600190811573645.correct : P6999600190811573645.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136254] [A136254.P6999600190811573645.f1, A136254.P6999600190811573645.a, A136254.P5029994408684331703.a] [A236257, A236257.P10668576513151047033.a]

end A136254

/-! ## A136254.P3955648301968630680

`∑[A022959(n+1)²+n]`
-/

namespace A136254.P3955648301968630680
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022959 (n + 1) ^ 2 + (n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136254.P3955648301968630680

namespace A136254

/-- `∑[A022959(n+1)²+n]` -/
def P3955648301968630680.Spec : Prop :=
  ∀ n, P3955648301968630680.a n = A136254 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3955648301968630680.correct : P3955648301968630680.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136254] [A136254.P3955648301968630680.f1, A136254.P3955648301968630680.a, A136254.P5029994408684331703.a] [A022959, A022959.P11065877920924967018.a]

end A136254

/-!
# A136255: Triangle T(n,k) read by rows: T(n,k) = (k+1) * A137276(n,k+1).

The programs for A136255, the canonical program `A136255.P8332651799368891384` is in `Seq.B001.C006`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136255 has offset 1).

The definition of A136255 is `conditional`: the Lean definition is an OEIS formula that is not marked as a conjecture, but it uses A137276, whose definition is only conditional or conjectured, so it is only correct if that one is. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: conditional.
-/

/-! ## A136255.P8332651799368891384

`(col(n)+1)*A137276(C(row(n)+2, 2)+col(n)+1)`

The canonical program, it is in `Seq.B001.C006`.
-/

namespace A136255

/-- `(col(n)+1)*A137276(C(row(n)+2, 2)+col(n)+1)` -/
def P8332651799368891384.Spec : Prop :=
  ∀ n, P8332651799368891384.a n = A136255 (n + 1)

theorem P8332651799368891384.correct : P8332651799368891384.Spec := by
  intro n
  simp only [A136255, Nat.add_sub_cancel]

end A136255

/-! ## A136255.P10344417655481227065

`A137276(n)+T(n-1,k-1)-T(n-2,k)` with `a(0)=1`
-/

namespace A136255.P10344417655481227065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A137276 n + (SequenceMachineLib.triUpLeft a n - SequenceMachineLib.triUp2 a n)

end

end A136255.P10344417655481227065

namespace A136255

/-- `A137276(n)+T(n-1,k-1)-T(n-2,k)` -/
def P10344417655481227065.Spec : Prop :=
  ∀ n, P10344417655481227065.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P486989464793427673

`(n+1-∑[2*n]%comp[∑[n]])*A049310(n)`
-/

namespace A136255.P486989464793427673
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 1 : ℤ) - (((∑ j ∈ Finset.range (n + 1), f1 j) % SequenceMachineLib.nth (fun x => ∀ j, f2 j ≠ x) n : ℕ) : ℤ)) * A049310 n

end

end A136255.P486989464793427673

namespace A136255

/-- `(n+1-∑[2*n]%comp[∑[n]])*A049310(n)` -/
def P486989464793427673.Spec : Prop :=
  ∀ n, P486989464793427673.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P17077608537681163223

`A049310(n)*A127948(n)`
-/

namespace A136255.P17077608537681163223
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049310 n * A127948 n

end

end A136255.P17077608537681163223

namespace A136255

/-- `A049310(n)*A127948(n)` -/
def P17077608537681163223.Spec : Prop :=
  ∀ n, P17077608537681163223.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P18343423667768010427

`(1-A114327(n))*A049310(n)`
-/

namespace A136255.P18343423667768010427
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A114327 n) * A049310 n

end

end A136255.P18343423667768010427

namespace A136255

/-- `(1-A114327(n))*A049310(n)` -/
def P18343423667768010427.Spec : Prop :=
  ∀ n, P18343423667768010427.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P7145587407931886797

`Δ[A144216(n+1)]*A049310(n)`
-/

namespace A136255.P7145587407931886797
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144216 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A049310 n

end

end A136255.P7145587407931886797

namespace A136255

/-- `Δ[A144216(n+1)]*A049310(n)` -/
def P7145587407931886797.Spec : Prop :=
  ∀ n, P7145587407931886797.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P6663734306710820176

`(1-A061579(n)+n)*A049310(n)`
-/

namespace A136255.P6663734306710820176
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - A061579 n + (n : ℤ)) * A049310 n

end

end A136255.P6663734306710820176

namespace A136255

/-- `(1-A061579(n)+n)*A049310(n)` -/
def P6663734306710820176.Spec : Prop :=
  ∀ n, P6663734306710820176.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P9229735582602129302

`(n+2-A038722(n+1))*A049310(n)`
-/

namespace A136255.P9229735582602129302
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) - A038722 (n + 1)) * A049310 n

end

end A136255.P9229735582602129302

namespace A136255

/-- `(n+2-A038722(n+1))*A049310(n)` -/
def P9229735582602129302.Spec : Prop :=
  ∀ n, P9229735582602129302.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P12172673828111254196

`(n+2-(A093995(n+1)-n))*A049310(n)`
-/

namespace A136255.P12172673828111254196
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n + 2 : ℤ) - (A093995 (n + 1) - (n : ℤ))) * A049310 n

end

end A136255.P12172673828111254196

namespace A136255

/-- `(n+2-(A093995(n+1)-n))*A049310(n)` -/
def P12172673828111254196.Spec : Prop :=
  ∀ n, P12172673828111254196.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P9133114422728387588

`Δ[A144216(n+1)]*A053119(A061579(n))`
-/

namespace A136255.P9133114422728387588
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A144216 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A053119 (A061579 n).toNat

end

end A136255.P9133114422728387588

namespace A136255

/-- `Δ[A144216(n+1)]*A053119(A061579(n))` -/
def P9133114422728387588.Spec : Prop :=
  ∀ n, P9133114422728387588.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P17792831727662130654

`A137276(comp[∑[n]])*A211161(n+1)`
-/

namespace A136255.P17792831727662130654
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137276 (SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n) * A211161 (n + 1)

end

end A136255.P17792831727662130654

namespace A136255

/-- `A137276(comp[∑[n]])*A211161(n+1)` -/
def P17792831727662130654.Spec : Prop :=
  ∀ n, P17792831727662130654.a n = A136255 (n + 1)

end A136255

/-! ## A136255.P16642691647475451752

`-(A049310(n)*A114327(A014132(n+1)))`
-/

namespace A136255.P16642691647475451752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A049310 n * A114327 (A014132 (n + 1)).toNat)

end

end A136255.P16642691647475451752

namespace A136255

/-- `-(A049310(n)*A114327(A014132(n+1)))` -/
def P16642691647475451752.Spec : Prop :=
  ∀ n, P16642691647475451752.a n = A136255 (n + 1)

end A136255

/-!
# A136256: Triangle of the coefficients [x^k] of the linear form (x*B_{n-1}(x)-(d/dx) B_n(x)) of the polynomials defined in A137276, 0<=k<=n.

The programs for A136256, there is no canonical definition to state claims against.
-/

/-! ## A136256.P1706088532936267044

`A104041(n)-A010054(A191827(n))`
-/

namespace A136256.P1706088532936267044
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104041 n - A010054 (A191827 n).toNat

end

end A136256.P1706088532936267044

/-! ## A136256.P10612756223855250591

`A176484(n)%A277203(A116608(n+1))`
-/

namespace A136256.P10612756223855250591
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A176484 n) (A277203 (A116608 (n + 1)).toNat)

end

end A136256.P10612756223855250591

/-! ## A136256.P16112756398166486584

`A345417(n+2)%A003963(A124506(2*n+3))`
-/

namespace A136256.P16112756398166486584
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A345417 (n + 2)) (A003963 (A124506 (2 * n + 3)).toNat)

end

end A136256.P16112756398166486584

/-!
# A136258: a(n) = 2*a(n-1) - 2*a(n-2), with a(0)=1, a(1)=5.

The programs for A136258, the canonical program `A136258.P16248532626864034061` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136258 has offset 0).

The definition of A136258 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `2*a(n-1)-2*a(n-2)` (program `A136258.P16248532626864034061`, by `A136258.P16248532626864034061.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136258.P16248532626864034061

`2*a(n-1)-2*a(n-2)` with `a(0)=1, a(1)=5`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136258

/-- `2*a(n-1)-2*a(n-2)` -/
def P16248532626864034061.Spec : Prop :=
  ∀ n, P16248532626864034061.a n = A136258 n

theorem P16248532626864034061.correct : P16248532626864034061.Spec := by
  intro n
  simp only [A136258]

end A136258

/-! ## A136258.P11129637617691171065

`3*A009545(n)+A009545(n+1)`
-/

namespace A136258.P11129637617691171065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * A009545 n + A009545 (n + 1)

end

end A136258.P11129637617691171065

namespace A136258

/-- `3*A009545(n)+A009545(n+1)` -/
def P11129637617691171065.Spec : Prop :=
  ∀ n, P11129637617691171065.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11129637617691171065.correct : P11129637617691171065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P11129637617691171065.a, A136258.P16248532626864034061.a] [A009545, A009545.P3649878572304201088.a]

end A136258

/-! ## A136258.P5756997150773749156

`ogf((1+3x)/(1-2x+2x^2))`
-/

namespace A136258.P5756997150773749156
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 3] [1, -2, 2] n

end

end A136258.P5756997150773749156

namespace A136258

/-- `ogf((1+3x)/(1-2x+2x^2))` -/
def P5756997150773749156.Spec : Prop :=
  ∀ n, P5756997150773749156.a n = A136258 n

/-- Found by the tactic `generating_function`. -/
theorem P5756997150773749156.correct : P5756997150773749156.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136258, Nat.add_sub_cancel, A136258.P5756997150773749156.a, A136258.P16248532626864034061.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A136258

/-! ## A136258.P1469616397571453359

`∏[2-2/a(n-1)]` with `a(0)=1, a(1)=5`
-/

namespace A136258.P1469616397571453359
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n f1 =>
  2 - 2 / f1 (n - 1)

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  ∏ j ∈ Finset.range (n + 1), f1 j

end

end A136258.P1469616397571453359

namespace A136258

/-- `∏[2-2/a(n-1)]` -/
def P1469616397571453359.Spec : Prop :=
  ∀ n, P1469616397571453359.a n = (A136258 n : ℚ)

end A136258

/-! ## A136258.P362935462595036475

`2*(a(n-1)-a(n-2))` with `a(0)=1, a(1)=5`
-/

namespace A136258.P362935462595036475
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5] fun n a =>
  2 * (a (n - 1) - a (n - 2))

end

end A136258.P362935462595036475

namespace A136258

/-- `2*(a(n-1)-a(n-2))` -/
def P362935462595036475.Spec : Prop :=
  ∀ n, P362935462595036475.a n = A136258 n

/-- Found by the tactic `unfold_ring`. -/
theorem P362935462595036475.correct : P362935462595036475.Spec := by
  intro n
  simp only [A136258, Nat.add_sub_cancel, A136258.P362935462595036475.a, A136258.P16248532626864034061.a, SequenceMachineLib.memo_apply]
  try push_cast
  try (first | ring1 | ring_nf)

end A136258

/-! ## A136258.P15946222300938127631

`(a(n-1)-a(n-2))/(1-1/2)` with `a(0)=1, a(1)=5`
-/

namespace A136258.P15946222300938127631
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.rec [1, 5] fun n a =>
  (a (n - 1) - a (n - 2)) / (1 - (1 : ℚ) / 2)

end

end A136258.P15946222300938127631

namespace A136258

/-- `(a(n-1)-a(n-2))/(1-1/2)` -/
def P15946222300938127631.Spec : Prop :=
  ∀ n, P15946222300938127631.a n = (A136258 n : ℚ)

/-- Found by the tactic `offset_window_closers`. -/
theorem P15946222300938127631.correct : P15946222300938127631.Spec := by
  sequence_tactic Tactics.offset_window_closers [A136258] [A136258.P15946222300938127631.a, A136258.P16248532626864034061.a] []

end A136258

/-! ## A136258.P11285238349305038016

`a(n-1)-(a(n-3)+a(n-3))` with `a(0)=1, a(1)=5, a(2)=8`
-/

namespace A136258.P11285238349305038016
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 8] fun n a =>
  a (n - 1) - (a (n - 3) + a (n - 3))

end

end A136258.P11285238349305038016

namespace A136258

/-- `a(n-1)-(a(n-3)+a(n-3))` -/
def P11285238349305038016.Spec : Prop :=
  ∀ n, P11285238349305038016.a n = A136258 n

/-- Found by the tactic `keepers_merged`. -/
theorem P11285238349305038016.correct : P11285238349305038016.Spec := by
  sequence_tactic Tactics.keepers_merged [A136258] [A136258.P11285238349305038016.a, A136258.P16248532626864034061.a] []

end A136258

/-! ## A136258.P1044922655531520154

`a(n-1)-a(n-3)-a(n-3)` with `a(0)=1, a(1)=5, a(2)=8`
-/

namespace A136258.P1044922655531520154
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 5, 8] fun n a =>
  a (n - 1) - a (n - 3) - a (n - 3)

end

end A136258.P1044922655531520154

namespace A136258

/-- `a(n-1)-a(n-3)-a(n-3)` -/
def P1044922655531520154.Spec : Prop :=
  ∀ n, P1044922655531520154.a n = A136258 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1044922655531520154.correct : P1044922655531520154.Spec := by
  sequence_tactic Tactics.keepers_merged [A136258] [A136258.P1044922655531520154.a, A136258.P16248532626864034061.a] []

end A136258

/-! ## A136258.P9317976496389439759

`A137444(n)+A009545(n)`
-/

namespace A136258.P9317976496389439759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137444 n + A009545 n

end

end A136258.P9317976496389439759

namespace A136258

/-- `A137444(n)+A009545(n)` -/
def P9317976496389439759.Spec : Prop :=
  ∀ n, P9317976496389439759.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9317976496389439759.correct : P9317976496389439759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P9317976496389439759.a, A136258.P16248532626864034061.a] [A009545, A009545.P3649878572304201088.a, A137444, A137444.P15274822118354202086.a]

end A136258

/-! ## A136258.P17635866289629931368

`A090131(n)-A146559(n+2)`
-/

namespace A136258.P17635866289629931368
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090131 n - A146559 (n + 2)

end

end A136258.P17635866289629931368

namespace A136258

/-- `A090131(n)-A146559(n+2)` -/
def P17635866289629931368.Spec : Prop :=
  ∀ n, P17635866289629931368.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17635866289629931368.correct : P17635866289629931368.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P17635866289629931368.a, A136258.P16248532626864034061.a] [A090131, A090131.P6093648606587308196.a, A146559, A146559.P10823798363315330489.a]

end A136258

/-! ## A136258.P8017015084643688095

`A090131(n)+2*A009545(n)`
-/

namespace A136258.P8017015084643688095
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A090131 n + 2 * A009545 n

end

end A136258.P8017015084643688095

namespace A136258

/-- `A090131(n)+2*A009545(n)` -/
def P8017015084643688095.Spec : Prop :=
  ∀ n, P8017015084643688095.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8017015084643688095.correct : P8017015084643688095.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P8017015084643688095.a, A136258.P16248532626864034061.a] [A009545, A009545.P3649878572304201088.a, A090131, A090131.P6093648606587308196.a]

end A136258

/-! ## A136258.P15174555716856400590

`A146559(n)-A099087(n+3)`
-/

namespace A136258.P15174555716856400590
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A146559 n - A099087 (n + 3)

end

end A136258.P15174555716856400590

namespace A136258

/-- `A146559(n)-A099087(n+3)` -/
def P15174555716856400590.Spec : Prop :=
  ∀ n, P15174555716856400590.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15174555716856400590.correct : P15174555716856400590.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P15174555716856400590.a, A136258.P16248532626864034061.a] [A099087, A099087.P2365621033626007359.a, A146559, A146559.P10823798363315330489.a]

end A136258

/-! ## A136258.P15337090573879675719

`2*A137444(n)-A090131(n)`
-/

namespace A136258.P15337090573879675719
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A137444 n - A090131 n

end

end A136258.P15337090573879675719

namespace A136258

/-- `2*A137444(n)-A090131(n)` -/
def P15337090573879675719.Spec : Prop :=
  ∀ n, P15337090573879675719.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15337090573879675719.correct : P15337090573879675719.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P15337090573879675719.a, A136258.P16248532626864034061.a] [A090131, A090131.P6093648606587308196.a, A137444, A137444.P15274822118354202086.a]

end A136258

/-! ## A136258.P4426460217538346359

`2*A090131(n)-A146559(n)`
-/

namespace A136258.P4426460217538346359
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A090131 n - A146559 n

end

end A136258.P4426460217538346359

namespace A136258

/-- `2*A090131(n)-A146559(n)` -/
def P4426460217538346359.Spec : Prop :=
  ∀ n, P4426460217538346359.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4426460217538346359.correct : P4426460217538346359.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P4426460217538346359.a, A136258.P16248532626864034061.a] [A090131, A090131.P6093648606587308196.a, A146559, A146559.P10823798363315330489.a]

end A136258

/-! ## A136258.P16245819763438008964

`A106664(n+1)+A090131(n)-A000035(n+1)`
-/

namespace A136258.P16245819763438008964
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106664 (n + 1) + (A090131 n - A000035 (n + 1))

end

end A136258.P16245819763438008964

namespace A136258

/-- `A106664(n+1)+A090131(n)-A000035(n+1)` -/
def P16245819763438008964.Spec : Prop :=
  ∀ n, P16245819763438008964.a n = A136258 n

end A136258

/-! ## A136258.P14164932604315535563

`A138231(2*n+1)-A099087(n+3)`
-/

namespace A136258.P14164932604315535563
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (2 * n + 1) - A099087 (n + 3)

end

end A136258.P14164932604315535563

namespace A136258

/-- `A138231(2*n+1)-A099087(n+3)` -/
def P14164932604315535563.Spec : Prop :=
  ∀ n, P14164932604315535563.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14164932604315535563.correct : P14164932604315535563.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P14164932604315535563.a, A136258.P16248532626864034061.a] [A099087, A099087.P2365621033626007359.a, A138231, A138231.P7497834536378262550.a]

end A136258

/-! ## A136258.P14023680412833029185

`A138232(2*n+1)+A137444(n)`
-/

namespace A136258.P14023680412833029185
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138232 (2 * n + 1) + A137444 n

end

end A136258.P14023680412833029185

namespace A136258

/-- `A138232(2*n+1)+A137444(n)` -/
def P14023680412833029185.Spec : Prop :=
  ∀ n, P14023680412833029185.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14023680412833029185.correct : P14023680412833029185.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P14023680412833029185.a, A136258.P16248532626864034061.a] [A137444, A137444.P15274822118354202086.a, A138232, A138232.P12341274772574374079.a]

end A136258

/-! ## A136258.P3642045073516908284

`A138231(2*n)-A138614(2*(n+1))`
-/

namespace A136258.P3642045073516908284
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138231 (2 * n) - A138614 (2 * (n + 1))

end

end A136258.P3642045073516908284

namespace A136258

/-- `A138231(2*n)-A138614(2*(n+1))` -/
def P3642045073516908284.Spec : Prop :=
  ∀ n, P3642045073516908284.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3642045073516908284.correct : P3642045073516908284.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P3642045073516908284.a, A136258.P16248532626864034061.a] [A138231, A138231.P7497834536378262550.a, A138614, A138614.P14557296219035577538.a]

end A136258

/-! ## A136258.P6890478619104454759

`A138232(2*n+1)-A138614(2*(n+1))`
-/

namespace A136258.P6890478619104454759
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138232 (2 * n + 1) - A138614 (2 * (n + 1))

end

end A136258.P6890478619104454759

namespace A136258

/-- `A138232(2*n+1)-A138614(2*(n+1))` -/
def P6890478619104454759.Spec : Prop :=
  ∀ n, P6890478619104454759.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6890478619104454759.correct : P6890478619104454759.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P6890478619104454759.a, A136258.P16248532626864034061.a] [A138232, A138232.P12341274772574374079.a, A138614, A138614.P14557296219035577538.a]

end A136258

/-! ## A136258.P8157939931637869310

`A100215(n)-A038504(n+3)`
-/

namespace A136258.P8157939931637869310
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A100215 n - A038504 (n + 3)

end

end A136258.P8157939931637869310

namespace A136258

/-- `A100215(n)-A038504(n+3)` -/
def P8157939931637869310.Spec : Prop :=
  ∀ n, P8157939931637869310.a n = A136258 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P8157939931637869310.correct : P8157939931637869310.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136258] [A136258.P8157939931637869310.a, A136258.P16248532626864034061.a] [A038504, A038504.P339107708639265369.a, A100215, A100215.P5784118584134466644.a]

end A136258

/-!
# A136259: Stone skipping numbers.

The programs for A136259, there is no canonical definition to state claims against.
-/

/-! ## A136259.P6355926087194846560

`∪[A238091(n+1), A238092(n+1)]`
-/

namespace A136259.P6355926087194846560
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238091 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238092 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136259.P6355926087194846560

/-! ## A136259.P8020000167418316921

`A373982(eq[A267483(n), A373957(n+1)])`
-/

namespace A136259.P8020000167418316921
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A267483 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373957 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A373982 (SequenceMachineLib.nth (fun j => f1 j = f2 j) n)

end

end A136259.P8020000167418316921

/-! ## A136259.P10424493171060651453

`lt[A033097(n+1), A275198(n)]+1`
-/

namespace A136259.P10424493171060651453
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A033097 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A275198 n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A136259.P10424493171060651453

/-!
# A136260: Primes which contain the digit 2 or the digit 3.

The programs for A136260, there is no canonical definition to state claims against.
-/

/-! ## A136260.P12977642166640841731

`p?[lt[A211396(n), 4]]`
-/

namespace A136260.P12977642166640841731
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A211396 n

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  4

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < (f3 j : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A136260.P12977642166640841731

/-! ## A136260.P14910299646984570796

`p?[lt[A102673(n), A102669(n)]]`
-/

namespace A136260.P14910299646984570796
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102673 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A102669 n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f2 j < f3 j) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A136260.P14910299646984570796

/-! ## A136260.P13122922692858662640

`p?[∪[A092451(n), A092452(n)]]`
-/

namespace A136260.P13122922692858662640
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092451 n

def f3 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A092452 n

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f2 j = (x : ℤ)) ∨ ∃ j, f3 j = (x : ℤ)) n

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A136260.P13122922692858662640

/-! ## A136260.P16086128800960378251

`p?[n*A002264(A211396(n)+1)]`
-/

namespace A136260.P16086128800960378251
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A002264 (A211396 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136260.P16086128800960378251

/-! ## A136260.P4108475462114227973

`p?[n*A103627(A211396(n)+1)]`
-/

namespace A136260.P4108475462114227973
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A103627 (A211396 n + 1).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136260.P4108475462114227973

/-! ## A136260.P15399331040874661365

`∪[A208272(n+1), A212525(n+1)]`
-/

namespace A136260.P15399331040874661365
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A208272 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A212525 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∨ ∃ j, f2 j = (x : ℤ)) n

end

end A136260.P15399331040874661365

/-! ## A136260.P17700170233978964151

`p?[lcm(n+1, A002264(A211396(n+1)+1))]`
-/

namespace A136260.P17700170233978964151
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (n + 1 : ℤ) (A002264 (A211396 (n + 1) + 1).toNat)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).Prime) n)

end

end A136260.P17700170233978964151

/-! ## A136260.P9791949015851959651

`p?[n*A004526(A211396(A091703(n)))]`
-/

namespace A136260.P9791949015851959651
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * A004526 (A211396 (A091703 n).toNat).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136260.P9791949015851959651

/-! ## A136260.P2403792016953071189

`p?[A008621(A211396(n))*A091703(n)]`
-/

namespace A136260.P2403792016953071189
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008621 (A211396 n).toNat * A091703 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136260.P2403792016953071189

/-! ## A136260.P7418514178689786896

`eq[2, A008624(A211396(n)*A319410(n))]`
-/

namespace A136260.P7418514178689786896
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008624 (A211396 n * A319410 n).toNat

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n

end

end A136260.P7418514178689786896

/-!
# A136261: Triangle T(n,k) = k*A122188(n,k), read by rows.

The programs for A136261, there is no canonical definition to state claims against.
-/

/-! ## A136261.P15834860235374255489

`(1-∑[3*T(n-1,k-1)]%8)*(col(n)+1)` with `a(0)=2`
-/

namespace A136261.P15834860235374255489
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [2] fun n f1 =>
  3 * SequenceMachineLib.triUpLeft f1 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (1 - (((∑ j ∈ Finset.range (n + 1), f1 j) % 8 : ℕ) : ℤ)) * (SequenceMachineLib.triCol n + 1 : ℤ)

end

end A136261.P15834860235374255489

/-! ## A136261.P15688184086921893173

`(-1)^A003056(n+1)*(col(n)+1)`
-/

namespace A136261.P15688184086921893173
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (-1 : ℚ) ^ (A003056 (n + 1) : ℤ) * (SequenceMachineLib.triCol n + 1 : ℚ)

end

end A136261.P15688184086921893173

/-! ## A136261.P10872533930073541270

`-((-1)^∑[char[∑[n+2]]]*A002260(n+1))`
-/

namespace A136261.P10872533930073541270
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j) * A002260 (n + 1))

end

end A136261.P10872533930073541270

/-! ## A136261.P14069179414766258963

`-((A002262(n)+1)*(-1)^∑[char[∑[n+2]]])`
-/

namespace A136261.P14069179414766258963
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((A002262 n + 1) * (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A136261.P14069179414766258963

/-! ## A136261.P10130748126161809224

`-((1-A057944(n)+n)*(-1)^∑[char[∑[n+2]]])`
-/

namespace A136261.P10130748126161809224
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((1 - A057944 n + (n : ℤ)) * (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A136261.P10130748126161809224

/-! ## A136261.P9514539481239232012

`-((A132118(n+1)-n)*(-1)^∑[char[∑[n+2]]])`
-/

namespace A136261.P9514539481239232012
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -((A132118 (n + 1) - (n : ℤ)) * (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A136261.P9514539481239232012

/-! ## A136261.P17561414757266453228

`-((2*n+1-A061885(n))*(-1)^∑[char[∑[n+2]]])`
-/

namespace A136261.P17561414757266453228
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((2 * n + 1 : ℤ) - A061885 n) * (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A136261.P17561414757266453228

/-! ## A136261.P1623299374105424330

`-((2*(n+1)-A004201(n+1))*(-1)^∑[char[∑[n+2]]])`
-/

namespace A136261.P1623299374105424330
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n + 2

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  if ∃ j, f2 j = n then 1 else 0

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(((2 * (n + 1) : ℤ) - A004201 (n + 1)) * (-1) ^ (∑ j ∈ Finset.range (n + 1), f1 j))

end

end A136261.P1623299374105424330

/-! ## A136261.P292806253337989700

`-(A002260(n+1)*A122188(n+1))`
-/

namespace A136261.P292806253337989700
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(A002260 (n + 1) * A122188 (n + 1))

end

end A136261.P292806253337989700

/-! ## A136261.P2411529931796936961

`Δ[A010751(n+1)]*A002260(n+1)`
-/

namespace A136261.P2411529931796936961
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010751 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) - f1 n) * A002260 (n + 1)

end

end A136261.P2411529931796936961

/-!
# A136263: Integral form based on A122188: Coefficients of recursive polynomial from: p(x,n)=x*IP(x,n)=-(1+x)*B(x,n)-B'(x,n).

The programs for A136263, there is no canonical definition to state claims against.
-/

/-! ## A136263.P782619822181526496

`A106400((3*n-2)*∑[∑[n]])*A111505(n)`
-/

namespace A136263.P782619822181526496
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A106400 (((3 * n : ℤ) - 2) * ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)).toNat * A111505 n

end

end A136263.P782619822181526496

/-! ## A136263.P5856411247009181083

`A162514(n)-A177995(A177984(n))`
-/

namespace A136263.P5856411247009181083
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A162514 n - A177995 (A177984 n).toNat

end

end A136263.P5856411247009181083

/-! ## A136263.P4620971811287458366

`A016409(A008598(n))*A111505(n)`
-/

namespace A136263.P4620971811287458366
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016409 (A008598 n).toNat * A111505 n

end

end A136263.P4620971811287458366

/-! ## A136263.P13806644004976549489

`A016409(A008598(n))*A193924(n)`
-/

namespace A136263.P13806644004976549489
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A016409 (A008598 n).toNat * A193924 n

end

end A136263.P13806644004976549489

/-! ## A136263.P16573647982140079505

`A062138(n)%A095213(A059328(n))`
-/

namespace A136263.P16573647982140079505
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A062138 n) (A095213 (A059328 n).toNat)

end

end A136263.P16573647982140079505

/-!
# A136264: Expansion of g.f. (1+x)^2*(x^2-6*x+1)/(x-1)^4.

The programs for A136264, the canonical program `A136264.P1646401324049126978` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136264 has offset 0).

The definition of A136264 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `ogf((1-4x-10x^2-4x^3+x^4)/(1-4x+6x^2-4x^3+x^4))` (program `A136264.P1646401324049126978`, by `A136264.P1646401324049126978.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136264.P1646401324049126978

`ogf((1-4x-10x^2-4x^3+x^4)/(1-4x+6x^2-4x^3+x^4))`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136264

/-- `ogf((1-4x-10x^2-4x^3+x^4)/(1-4x+6x^2-4x^3+x^4))` -/
def P1646401324049126978.Spec : Prop :=
  ∀ n, P1646401324049126978.a n = A136264 n

theorem P1646401324049126978.correct : P1646401324049126978.Spec := by
  intro n
  simp only [A136264]

end A136264

/-! ## A136264.P11438712697809354839

`a(n-1)-16*C(n, 2)` with `a(0)=1, a(1)=0`
-/

namespace A136264.P11438712697809354839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - (16 * Nat.choose n 2 : ℤ)

end

end A136264.P11438712697809354839

namespace A136264

/-- `a(n-1)-16*C(n, 2)` -/
def P11438712697809354839.Spec : Prop :=
  ∀ n, P11438712697809354839.a n = A136264 n

/-- Found by the tactic `generating_function`. -/
theorem P11438712697809354839.correct : P11438712697809354839.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136264, Nat.add_sub_cancel, A136264.P11438712697809354839.a, A136264.P1646401324049126978.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (qify; simp only [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_succ_right, descPochhammer_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Nat.factorial]; (try push_cast); (try field_simp); ring1) | (ring_nf; omega) | linarith

end A136264

/-! ## A136264.P2859373273234615664

`floor(1/(n+1))-∑[16*C(n, 2)]`
-/

namespace A136264.P2859373273234615664
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  16 * Nat.choose n 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊1 / (n + 1 : ℚ)⌋ - ((∑ j ∈ Finset.range (n + 1), f1 j : ℕ) : ℤ)

end

end A136264.P2859373273234615664

namespace A136264

/-- `floor(1/(n+1))-∑[16*C(n, 2)]` -/
def P2859373273234615664.Spec : Prop :=
  ∀ n, P2859373273234615664.a n = A136264 n

end A136264

/-! ## A136264.P6341536145259825224

`a(n-1)-(n-1)*8*n` with `a(0)=1, a(1)=0`
-/

namespace A136264.P6341536145259825224
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 0] fun n a =>
  a (n - 1) - ((n : ℤ) - 1) * (8 * n : ℤ)

end

end A136264.P6341536145259825224

namespace A136264

/-- `a(n-1)-(n-1)*8*n` -/
def P6341536145259825224.Spec : Prop :=
  ∀ n, P6341536145259825224.a n = A136264 n

/-- Found by the tactic `generating_function`. -/
theorem P6341536145259825224.correct : P6341536145259825224.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136264, Nat.add_sub_cancel, A136264.P6341536145259825224.a, A136264.P1646401324049126978.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A136264

/-! ## A136264.P10853818644110879565

`A000007(n)-∑[(n-1)*8*n]`
-/

namespace A136264.P10853818644110879565
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((n : ℤ) - 1) * (8 * n : ℤ)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000007 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136264.P10853818644110879565

namespace A136264

/-- `A000007(n)-∑[(n-1)*8*n]` -/
def P10853818644110879565.Spec : Prop :=
  ∀ n, P10853818644110879565.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10853818644110879565.correct : P10853818644110879565.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P10853818644110879565.f1, A136264.P10853818644110879565.a, A136264.P1646401324049126978.a] [A000007, A000007.P6599383543502402472.a]

end A136264

/-! ## A136264.P12211265521107200783

`A004275(n+1)-2*C(Δ[n²], 3)`
-/

namespace A136264.P12211265521107200783
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1) - (2 * Nat.choose ((f1 (n + 1) : ℤ) - (f1 n : ℤ)).toNat 3 : ℤ)

end

end A136264.P12211265521107200783

namespace A136264

/-- `A004275(n+1)-2*C(Δ[n²], 3)` -/
def P12211265521107200783.Spec : Prop :=
  ∀ n, P12211265521107200783.a n = A136264 n

end A136264

/-! ## A136264.P18323687122083943400

`A035471(n)-A016743(n)`
-/

namespace A136264.P18323687122083943400
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035471 n - A016743 n

end

end A136264.P18323687122083943400

namespace A136264

/-- `A035471(n)-A016743(n)` -/
def P18323687122083943400.Spec : Prop :=
  ∀ n, P18323687122083943400.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18323687122083943400.correct : P18323687122083943400.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P18323687122083943400.a, A136264.P1646401324049126978.a] [A016743, A016743.P7621108068918767533.a, A035471, A035471.P11443095032712327449.a]

end A136264

/-! ## A136264.P12868235001751103332

`A028310(n)-A063523(n)`
-/

namespace A136264.P12868235001751103332
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A028310 n - A063523 n

end

end A136264.P12868235001751103332

namespace A136264

/-- `A028310(n)-A063523(n)` -/
def P12868235001751103332.Spec : Prop :=
  ∀ n, P12868235001751103332.a n = A136264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P12868235001751103332.correct : P12868235001751103332.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136264, Nat.add_sub_cancel, A136264.P12868235001751103332.a, A136264.P1646401324049126978.a, A028310, A028310.P18130301328277559831.a, A063523, A063523.P8074895751634320080.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, -10, -4, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -1, 1] [1, -2, 1] [1, -2, 1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A136264

/-! ## A136264.P6343445241756902671

`A008486(n)-A143166(n)`
-/

namespace A136264.P6343445241756902671
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008486 n - A143166 n

end

end A136264.P6343445241756902671

namespace A136264

/-- `A008486(n)-A143166(n)` -/
def P6343445241756902671.Spec : Prop :=
  ∀ n, P6343445241756902671.a n = A136264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P6343445241756902671.correct : P6343445241756902671.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136264, Nat.add_sub_cancel, A136264.P6343445241756902671.a, A136264.P1646401324049126978.a, A008486, A008486.P11623131867527198563.a, A143166, A143166.P18077000197895037110.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, -10, -4, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 1, 1] [1, -2, 1] [1, -2, 1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A136264

/-! ## A136264.P3286009194915635191

`A004277(n)-A259110(n)`
-/

namespace A136264.P3286009194915635191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n - A259110 n

end

end A136264.P3286009194915635191

namespace A136264

/-- `A004277(n)-A259110(n)` -/
def P3286009194915635191.Spec : Prop :=
  ∀ n, P3286009194915635191.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3286009194915635191.correct : P3286009194915635191.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P3286009194915635191.a, A136264.P1646401324049126978.a] [A004277, A004277.P16884561295845951342.a, A259110, A259110.P15097758536881816686.a, A000447, A000447.P17250821094733215500.a]

end A136264

/-! ## A136264.P17663802699502610282

`A004275(n+1)-A259110(n)`
-/

namespace A136264.P17663802699502610282
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1) - A259110 n

end

end A136264.P17663802699502610282

namespace A136264

/-- `A004275(n+1)-A259110(n)` -/
def P17663802699502610282.Spec : Prop :=
  ∀ n, P17663802699502610282.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P17663802699502610282.correct : P17663802699502610282.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P17663802699502610282.a, A136264.P1646401324049126978.a] [A004275, A004275.P15310428355396401406.a, A259110, A259110.P15097758536881816686.a, A000447, A000447.P17250821094733215500.a]

end A136264

/-! ## A136264.P16694314822007153416

`A179865(n+1)-A172078(n)`
-/

namespace A136264.P16694314822007153416
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A179865 (n + 1) - A172078 n

end

end A136264.P16694314822007153416

namespace A136264

/-- `A179865(n+1)-A172078(n)` -/
def P16694314822007153416.Spec : Prop :=
  ∀ n, P16694314822007153416.a n = A136264 n

end A136264

/-! ## A136264.P2451221521034872356

`2*A008574(n)-A008412(n)`
-/

namespace A136264.P2451221521034872356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A008574 n - A008412 n

end

end A136264.P2451221521034872356

namespace A136264

/-- `2*A008574(n)-A008412(n)` -/
def P2451221521034872356.Spec : Prop :=
  ∀ n, P2451221521034872356.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2451221521034872356.correct : P2451221521034872356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P2451221521034872356.a, A136264.P1646401324049126978.a] [A008412, A008412.P13878766666542366952.a, A008574, A008574.P1300280032690682112.a, A005899, A005899.P4162979677913820766.a]

end A136264

/-! ## A136264.P27701412707294839

`A008574(n)-2*A035597(n)`
-/

namespace A136264.P27701412707294839
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n - 2 * A035597 n

end

end A136264.P27701412707294839

namespace A136264

/-- `A008574(n)-2*A035597(n)` -/
def P27701412707294839.Spec : Prop :=
  ∀ n, P27701412707294839.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P27701412707294839.correct : P27701412707294839.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P27701412707294839.a, A136264.P1646401324049126978.a] [A008574, A008574.P1300280032690682112.a, A035597, A035597.P2877365526569650475.a]

end A136264

/-! ## A136264.P4079326167361545712

`A022144(n)-2*A217873(n)`
-/

namespace A136264.P4079326167361545712
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A022144 n - 2 * A217873 n

end

end A136264.P4079326167361545712

namespace A136264

/-- `A022144(n)-2*A217873(n)` -/
def P4079326167361545712.Spec : Prop :=
  ∀ n, P4079326167361545712.a n = A136264 n

/-- Found by the tactic `common_recurrence`. -/
theorem P4079326167361545712.correct : P4079326167361545712.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136264, Nat.add_sub_cancel, A136264.P4079326167361545712.a, A136264.P1646401324049126978.a, A022144, A022144.P3637304218834470582.a, A217873, A217873.P11104823117186585775.a, SequenceMachineLib.memo_apply] at ih ⊢
    match n with
    | 0 | 1 | 2 | 3 | 4 =>
      simp only [SequenceMachineLib.ogf_succ, SequenceMachineLib.ogf_zero, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Int.reduceAdd, Int.reduceMul, Int.reduceSub, Int.reduceNeg, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
      try simp (disch := decide) [SequenceMachineLib.rec_of_lt, SequenceMachineLib.rec_of_le]
      try norm_num
    | m + 5 =>
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, -4, -10, -4, 1] [1, -4, 6, -4, 1] [1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try push_cast
      simp (disch := omega) only [← ih]
      try simp only [add_assoc, Nat.reduceAdd]
      rw [SequenceMachineLib.ogf_eq_lags_mul (n := m + 5) [1, 6, 1] [1, -2, 1] [1, -2, 1] [1, -4, 6, -4, 1] (by decide) (by decide) (by decide) (by simp only [List.length_cons, List.length_nil]; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
      try simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 2 = m + 2 by omega, show m + 2 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, show m + 4 - 4 = m by omega, show m < m + 4 by omega, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 2 = m + 3 by omega, show m + 3 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
      try push_cast
      all_goals first | ring1 | (push_cast; ring1) | (push_cast; field_simp; ring1) | linarith

end A136264

/-! ## A136264.P6972088835313243043

`A008574(n)-(A143166(n)+n)`
-/

namespace A136264.P6972088835313243043
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n - (A143166 n + (n : ℤ))

end

end A136264.P6972088835313243043

namespace A136264

/-- `A008574(n)-(A143166(n)+n)` -/
def P6972088835313243043.Spec : Prop :=
  ∀ n, P6972088835313243043.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6972088835313243043.correct : P6972088835313243043.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P6972088835313243043.a, A136264.P1646401324049126978.a] [A008574, A008574.P1300280032690682112.a, A143166, A143166.P18077000197895037110.a]

end A136264

/-! ## A136264.P13097987225097556908

`A035471(n)+n-A118465(n)`
-/

namespace A136264.P13097987225097556908
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A035471 n + ((n : ℤ) - A118465 n)

end

end A136264.P13097987225097556908

namespace A136264

/-- `A035471(n)+n-A118465(n)` -/
def P13097987225097556908.Spec : Prop :=
  ∀ n, P13097987225097556908.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13097987225097556908.correct : P13097987225097556908.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P13097987225097556908.a, A136264.P1646401324049126978.a] [A035471, A035471.P11443095032712327449.a, A118465, A118465.P10404194839924419518.a]

end A136264

/-! ## A136264.P3269162926542316031

`A004275(n+1)-2*A000447(n)`
-/

namespace A136264.P3269162926542316031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004275 (n + 1) - 2 * A000447 n

end

end A136264.P3269162926542316031

namespace A136264

/-- `A004275(n+1)-2*A000447(n)` -/
def P3269162926542316031.Spec : Prop :=
  ∀ n, P3269162926542316031.a n = A136264 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3269162926542316031.correct : P3269162926542316031.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136264] [A136264.P3269162926542316031.a, A136264.P1646401324049126978.a] [A000447, A000447.P17250821094733215500.a, A004275, A004275.P15310428355396401406.a]

end A136264

/-! ## A136264.P8585938001165324829

`A004277(n)-∑[2*A004273(n)²]`
-/

namespace A136264.P8585938001165324829
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004273 n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A004277 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136264.P8585938001165324829

namespace A136264

/-- `A004277(n)-∑[2*A004273(n)²]` -/
def P8585938001165324829.Spec : Prop :=
  ∀ n, P8585938001165324829.a n = A136264 n

end A136264

/-! ## A136264.P4512059539499521142

`1-A084990(A004273(n))`
-/

namespace A136264.P4512059539499521142
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - A084990 (A004273 n).toNat

end

end A136264.P4512059539499521142

namespace A136264

/-- `1-A084990(A004273(n))` -/
def P4512059539499521142.Spec : Prop :=
  ∀ n, P4512059539499521142.a n = A136264 n

end A136264

/-!
# A136266: Expansion of B(x, n) = x*B(x, A004001(n - 1)) + B(x, n - A004001(n - 1)), irregular table read by rows.

The programs for A136266, there is no canonical definition to state claims against.
-/

/-! ## A136266.P15428667003410717265

`A060016(lt[A238690(n+1), A104586(n+1)])`
-/

namespace A136266.P15428667003410717265
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A238690 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A104586 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060016 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A136266.P15428667003410717265

/-! ## A136266.P14714598205660395084

`A060016(lt[A103297(n), A180063(n+1)])`
-/

namespace A136266.P14714598205660395084
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A103297 n

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A180063 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A060016 (SequenceMachineLib.nth (fun j => f1 j < f2 j) n)

end

end A136266.P14714598205660395084

/-! ## A136266.P5282071525715502328

`A185646(2*(n+1))%A006519(A223172(n+2))`
-/

namespace A136266.P5282071525715502328
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A185646 (2 * (n + 1))) (A006519 (A223172 (n + 2)).toNat)

end

end A136266.P5282071525715502328

/-! ## A136266.P13884172064392539855

`A354527(A354544(3*n+7)+A000005(n+5))`
-/

namespace A136266.P13884172064392539855
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A354527 (A354544 (3 * n + 7) + A000005 (n + 5)).toNat

end

end A136266.P13884172064392539855

/-!
# A136268: Cyclic p-roots of prime lengths p(n).

The programs for A136268, there is no canonical definition to state claims against.
-/

/-! ## A136268.P13546057536274285665

`A000984(record[∏{p}[n, #-1]])`
-/

namespace A136268.P13546057536274285665
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∏ p ∈ Nat.primeFactors (f2 n), ((p : ℤ) - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000984 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A136268.P13546057536274285665

/-! ## A136268.P2702146452898008620

`A001405(A037168(n+1))`
-/

namespace A136268.P2702146452898008620
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001405 (A037168 (n + 1)).toNat

end

end A136268.P2702146452898008620

/-! ## A136268.P11123501034742148726

`A337499(A131426(n+1))`
-/

namespace A136268.P11123501034742148726
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A337499 (A131426 (n + 1)).toNat

end

end A136268.P11123501034742148726

/-! ## A136268.P7007115982608732280

`A047074(A076274(n+2))`
-/

namespace A136268.P7007115982608732280
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047074 (A076274 (n + 2)).toNat

end

end A136268.P7007115982608732280

/-! ## A136268.P2289936728933916588

`A120399(A176003(n+2))`
-/

namespace A136268.P2289936728933916588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A120399 (A176003 (n + 2)).toNat

end

end A136268.P2289936728933916588

/-!
# A136270: a(n) = 20*a(n-1) - 3*a(n-2).

The programs for A136270, the canonical program `A136270.P2797011700676310265` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136270 has offset 1).

The definition of A136270 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `20*a(n-1)-3*a(n-2)` (program `A136270.P2797011700676310265`, by `A136270.P2797011700676310265.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136270.P588536143410324975

`ogf((1-3x)/(1-20x+3x^2))`
-/

namespace A136270.P588536143410324975
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -3] [1, -20, 3] n

end

end A136270.P588536143410324975

namespace A136270

/-- `ogf((1-3x)/(1-20x+3x^2))` -/
def P588536143410324975.Spec : Prop :=
  ∀ n, P588536143410324975.a n = A136270 (n + 1)

/-- Found by the tactic `generating_function`. -/
theorem P588536143410324975.correct : P588536143410324975.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136270, Nat.add_sub_cancel, A136270.P588536143410324975.a, A136270.P2797011700676310265.a, SequenceMachineLib.memo_apply] at ih ⊢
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

end A136270

/-! ## A136270.P2797011700676310265

`20*a(n-1)-3*a(n-2)` with `a(0)=1, a(1)=17`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136270

/-- `20*a(n-1)-3*a(n-2)` -/
def P2797011700676310265.Spec : Prop :=
  ∀ n, P2797011700676310265.a n = A136270 (n + 1)

theorem P2797011700676310265.correct : P2797011700676310265.Spec := by
  intro n
  simp only [A136270, Nat.add_sub_cancel]

end A136270

/-!
# A136272: Waterbird take-off sequence. Complement of A166021.

The programs for A136272, there is no canonical definition to state claims against.
-/

/-! ## A136272.P16283836417681877070

`comp[1+2*n-col(n)]+1`
-/

namespace A136272.P16283836417681877070
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 + ((2 * n : ℤ) - (SequenceMachineLib.triCol n : ℤ))

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n + 1

end

end A136272.P16283836417681877070

/-! ## A136272.P2980005841929375566

`1+comp[1-col(n)+n+n]`
-/

namespace A136272.P2980005841929375566
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  1 - (SequenceMachineLib.triCol n : ℤ) + (n : ℤ) + (n : ℤ)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1 + SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ (x : ℤ)) n

end

end A136272.P2980005841929375566

/-! ## A136272.P8139617579859812064

`record[col(n+1)+1+row(n)²]`
-/

namespace A136272.P8139617579859812064
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.triCol (n + 1) + 1 + SequenceMachineLib.triRow n ^ 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136272.P8139617579859812064

/-! ## A136272.P8117978008996162885

`record[n*ceil(2*sqrt(n))%2]+1`
-/

namespace A136272.P8117978008996162885
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (n : ℤ) * Int.tmod ⌈2 * Real.sqrt (n : ℝ)⌉ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n) + 1

end

end A136272.P8117978008996162885

/-! ## A136272.P8773691464008276780

`fp[(n+1)*char[∑[n]]]+n+1`
-/

namespace A136272.P8773691464008276780
noncomputable section

def f3 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f3 j

open Classical in
def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 1) * (if ∃ j, f2 j = n then 1 else 0)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => n < f1 j) 0 + (n + 1)

end

end A136272.P8773691464008276780

/-! ## A136272.P9907817412960219070

`C(round(sqrt(2*n))+1, 2)+1+n`
-/

namespace A136272.P9907817412960219070
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway (Real.sqrt (2 * n : ℝ)) + 1).toNat 2 + 1 + n

end

end A136272.P9907817412960219070

/-! ## A136272.P17979705861776144602

`eq[1, 1-a(n-floor(sqrt(n)))]+1` with `a(0)=1`
-/

namespace A136272.P17979705861776144602
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  1

def f2 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f2 =>
  1 - f2 (n - Nat.sqrt n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => (f1 j : ℤ) = f2 j) n + 1

end

end A136272.P17979705861776144602

/-! ## A136272.P16411319021506513988

`lt[round(sqrt(n))², abs(1-n)+1]+1`
-/

namespace A136272.P16411319021506513988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.roundAway (Real.sqrt (n : ℝ)) ^ 2

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  |1 - (n : ℤ)| + 1

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun j => f1 j < f2 j) n + 1

end

end A136272.P16411319021506513988

/-! ## A136272.P9660558192711622251

`C(comp[∑[n]+1]-n, 2)+n+1`
-/

namespace A136272.P9660558192711622251
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j + 1

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose ((SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n : ℤ) - (n : ℤ)).toNat 2 + (n + 1)

end

end A136272.P9660558192711622251

/-! ## A136272.P17631526344811171817

`comp[(n+2)*floor(sqrt(4*n+1))%2]`
-/

namespace A136272.P17631526344811171817
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  (n + 2) * (Nat.sqrt (4 * n + 1) % 2)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => ∀ j, f1 j ≠ x) n

end

end A136272.P17631526344811171817

/-!
# A136273: a(0) = 0; for n>0, a(n) = period length of the decimal expansion of the number Sum_{i>=1} 2^(-n*i). Also period length of the fractions 1/b(n), where b(n) = 2*b(n-1) + 1, with b(1)=1.

The programs for A136273, there is no canonical definition to state claims against.
-/

/-! ## A136273.P10910474835008416832

`A051626(A109395(∑[2^n]))`
-/

namespace A136273.P10910474835008416832
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 ^ n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A051626 (A109395 (∑ j ∈ Finset.range (n + 1), f1 j)).toNat

end

end A136273.P10910474835008416832

/-! ## A136273.P11103015754590956630

`A007732(A213243(n+1))%(3^n)`
-/

namespace A136273.P11103015754590956630
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A007732 (A213243 (n + 1)).toNat) (3 ^ n : ℤ)

end

end A136273.P11103015754590956630

/-! ## A136273.P4708800399039271988

`char[A007318(n)]*A007732(A213243(n+1))`
-/

namespace A136273.P4708800399039271988
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A007318 n

open Classical in
def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ((if ∃ j, f1 j = (n : ℤ) then 1 else 0 : ℕ) : ℤ) * A007732 (A213243 (n + 1)).toNat

end

end A136273.P4708800399039271988

/-! ## A136273.P11154555836337198361

`lcm(A001221(n+1), A007732(A213243(n+1)))`
-/

namespace A136273.P11154555836337198361
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm (A001221 (n + 1)) (A007732 (A213243 (n + 1)).toNat)

end

end A136273.P11154555836337198361

/-! ## A136273.P2457361648992026165

`A000040(n+1)%2*A007732(A213243(n+1))`
-/

namespace A136273.P2457361648992026165
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A000040 (n + 1)) 2 * A007732 (A213243 (n + 1)).toNat

end

end A136273.P2457361648992026165

/-!
# A136274: Decimal expansion of 1/998999.

The programs for A136274, there is no canonical definition to state claims against.
-/

/-! ## A136274.P3122608609469283632

`Δ[A247049(n+4)%A331801(3*n+5)]`
-/

namespace A136274.P3122608609469283632
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  Int.tmod (A247049 (n + 4)) (A331801 (3 * n + 5))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (n + 1) - f1 n

end

end A136274.P3122608609469283632

/-! ## A136274.P16973015106736286283

`A059841(A329723(n))*A327035(n)`
-/

namespace A136274.P16973015106736286283
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A059841 (A329723 n).toNat * A327035 n

end

end A136274.P16973015106736286283

/-! ## A136274.P8603958171705737680

`A342845(A193294(n+1))`
-/

namespace A136274.P8603958171705737680
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A342845 (A193294 (n + 1)).toNat

end

end A136274.P8603958171705737680

/-!
# A136275: Similar to A137284, but considering Sum{ k = 1,2,3,... } 5^(-nk).

The programs for A136275, the canonical program `A136275.P7559480081781841529` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136275 has offset 0).

The definition of A136275 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 641 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A136275.P7559480081781841529

`ceil(a(n-1)+a(n-1)/log2(5))` with `a(0)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136275

/-- `ceil(a(n-1)+a(n-1)/log2(5))` -/
def P7559480081781841529.Spec : Prop :=
  ∀ n, P7559480081781841529.a n = A136275 n

theorem P7559480081781841529.correct : P7559480081781841529.Spec := by
  intro n
  simp only [A136275]

end A136275

/-! ## A136275.P6471514288261821629

`A226721(a(n-1))` with `a(0)=1`
-/

namespace A136275.P6471514288261821629
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  A226721 (a (n - 1)).toNat

end

end A136275.P6471514288261821629

namespace A136275

/-- `A226721(a(n-1))` -/
def P6471514288261821629.Spec : Prop :=
  ∀ n, P6471514288261821629.a n = A136275 n

end A136275

/-! ## A136275.P10321181556836957279

`1+A066344(a(n-1))` with `a(0)=1`
-/

namespace A136275.P10321181556836957279
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  1 + A066344 (a (n - 1)).toNat

end

end A136275.P10321181556836957279

namespace A136275

/-- `1+A066344(a(n-1))` -/
def P10321181556836957279.Spec : Prop :=
  ∀ n, P10321181556836957279.a n = A136275 n

end A136275

/-! ## A136275.P11758073272829240025

`abs(A274922(n))-(n-1-A066344(a(n-1)))` with `a(0)=1`
-/

namespace A136275.P11758073272829240025
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  |A274922 n| - ((n : ℤ) - 1 - A066344 (a (n - 1)).toNat)

end

end A136275.P11758073272829240025

namespace A136275

/-- `abs(A274922(n))-(n-1-A066344(a(n-1)))` -/
def P11758073272829240025.Spec : Prop :=
  ∀ n, P11758073272829240025.a n = A136275 n

end A136275

/-!
# A136277: From the binary representation of n: binomial(number of ones, number of blocks of contiguous ones).

The programs for A136277, the canonical program `A136277.P8666335175623531622` is in `Seq.B004.C001`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136277 has offset 0).

The definition of A136277 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136277.P8666335175623531622

`C(A000120(n), A069010(n))`

The canonical program, it is in `Seq.B004.C001`.
-/

namespace A136277

/-- `C(A000120(n), A069010(n))` -/
def P8666335175623531622.Spec : Prop :=
  ∀ n, (P8666335175623531622.a n : ℤ) = A136277 n

theorem P8666335175623531622.correct : P8666335175623531622.Spec := by
  intro n
  simp only [A136277]

end A136277

/-! ## A136277.P14697179378172432189

`A181591(A005940(1+n))`
-/

namespace A136277.P14697179378172432189
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181591 (A005940 (1 + n)).toNat

end

end A136277.P14697179378172432189

namespace A136277

/-- `A181591(A005940(1+n))` -/
def P14697179378172432189.Spec : Prop :=
  ∀ n, P14697179378172432189.a n = A136277 n

end A136277

/-! ## A136277.P12184464600844779539

`A178244(A385887(n))`
-/

namespace A136277.P12184464600844779539
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A178244 (A385887 n).toNat

end

end A136277.P12184464600844779539

namespace A136277

/-- `A178244(A385887(n))` -/
def P12184464600844779539.Spec : Prop :=
  ∀ n, P12184464600844779539.a n = A136277 n

end A136277

/-! ## A136277.P17312563076960678363

`C(A000120(n), A014081(n))`
-/

namespace A136277.P17312563076960678363
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A014081 n).toNat

end

end A136277.P17312563076960678363

namespace A136277

/-- `C(A000120(n), A014081(n))` -/
def P17312563076960678363.Spec : Prop :=
  ∀ n, (P17312563076960678363.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P16278067148546122074

`C(A000120(n), A000120(and(n, 2*n)))`
-/

namespace A136277.P16278067148546122074
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A000120 (Nat.land n (2 * n))).toNat

end

end A136277.P16278067148546122074

namespace A136277

/-- `C(A000120(n), A000120(and(n, 2*n)))` -/
def P16278067148546122074.Spec : Prop :=
  ∀ n, (P16278067148546122074.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P15676109406602484665

`C(A000120(n), A000120(A048735(n)))`
-/

namespace A136277.P15676109406602484665
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A000120 (A048735 n).toNat).toNat

end

end A136277.P15676109406602484665

namespace A136277

/-- `C(A000120(n), A000120(A048735(n)))` -/
def P15676109406602484665.Spec : Prop :=
  ∀ n, (P15676109406602484665.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P2487532179994957979

`C(A000120(n), A000120(A213370(n)))`
-/

namespace A136277.P2487532179994957979
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A000120 (A213370 n).toNat).toNat

end

end A136277.P2487532179994957979

namespace A136277

/-- `C(A000120(n), A000120(A213370(n)))` -/
def P2487532179994957979.Spec : Prop :=
  ∀ n, (P2487532179994957979.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P17611280093425931949

`C(A000120(n), A000120(A318921(n)))`
-/

namespace A136277.P17611280093425931949
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A000120 (A318921 n).toNat).toNat

end

end A136277.P17611280093425931949

namespace A136277

/-- `C(A000120(n), A000120(A318921(n)))` -/
def P17611280093425931949.Spec : Prop :=
  ∀ n, (P17611280093425931949.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P2187732202653689510

`C(A000120(n), A001221(A278222(n)))`
-/

namespace A136277.P2187732202653689510
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A001221 (A278222 n).toNat).toNat

end

end A136277.P2187732202653689510

namespace A136277

/-- `C(A000120(n), A001221(A278222(n)))` -/
def P2187732202653689510.Spec : Prop :=
  ∀ n, (P2187732202653689510.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P14973629122845059181

`C(A324467(n)/3, A001221(A278222(n)))`
-/

namespace A136277.P14973629122845059181
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((A324467 n : ℚ) / 3)).toNat (A001221 (A278222 n).toNat).toNat

end

end A136277.P14973629122845059181

namespace A136277

/-- `C(A324467(n)/3, A001221(A278222(n)))` -/
def P14973629122845059181.Spec : Prop :=
  ∀ n, (P14973629122845059181.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P2110689929315627318

`A107345(A010078(n+1))`
-/

namespace A136277.P2110689929315627318
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A107345 (A010078 (n + 1)).toNat

end

end A136277.P2110689929315627318

namespace A136277

/-- `A107345(A010078(n+1))` -/
def P2110689929315627318.Spec : Prop :=
  ∀ n, P2110689929315627318.a n = A136277 n

end A136277

/-! ## A136277.P8093929728318791104

`A181591(A278222(n))`
-/

namespace A136277.P8093929728318791104
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181591 (A278222 n).toNat

end

end A136277.P8093929728318791104

namespace A136277

/-- `A181591(A278222(n))` -/
def P8093929728318791104.Spec : Prop :=
  ∀ n, P8093929728318791104.a n = A136277 n

end A136277

/-! ## A136277.P12175429528230506375

`C(A000120(n), A001221(A005940(n+1)))`
-/

namespace A136277.P12175429528230506375
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (A000120 n).toNat (A001221 (A005940 (n + 1)).toNat).toNat

end

end A136277.P12175429528230506375

namespace A136277

/-- `C(A000120(n), A001221(A005940(n+1)))` -/
def P12175429528230506375.Spec : Prop :=
  ∀ n, (P12175429528230506375.a n : ℤ) = A136277 n

end A136277

/-! ## A136277.P13632034350421837758

`C(A324467(n)/3, A001221(A005940(n+1)))`
-/

namespace A136277.P13632034350421837758
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose (SequenceMachineLib.roundAway ((A324467 n : ℚ) / 3)).toNat (A001221 (A005940 (n + 1)).toNat).toNat

end

end A136277.P13632034350421837758

namespace A136277

/-- `C(A324467(n)/3, A001221(A005940(n+1)))` -/
def P13632034350421837758.Spec : Prop :=
  ∀ n, (P13632034350421837758.a n : ℤ) = A136277 n

end A136277

/-!
# A136278: Number of n X n Life configurations that are "still Life"s (unchanged in one step).

The programs for A136278, there is no canonical definition to state claims against.
-/

/-! ## A136278.P6395985267284689341

`A187185(∑[A289402(n)]²)`
-/

namespace A136278.P6395985267284689341
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A289402 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A187185 ((∑ j ∈ Finset.range (n + 1), f1 j) ^ 2).toNat

end

end A136278.P6395985267284689341

/-!
# A136279: Number of n X n Life configurations that are "flip-flops" (Life cycles of period 2).

The programs for A136279, there is no canonical definition to state claims against.
-/

/-! ## A136279.P7955326752624564688

`A136280(n+1)/2`
-/

namespace A136279.P7955326752624564688
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A136280 (n + 1) : ℚ) / 2

end

end A136279.P7955326752624564688

/-! ## A136279.P7792212506452878373

`floor(A136280(record[A025861(n)])/2)`
-/

namespace A136279.P7792212506452878373
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A025861 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ⌊(A136280 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat : ℚ) / 2⌋

end

end A136279.P7792212506452878373

/-! ## A136279.P246515013941055313

`A014682(A136280(n+1))`
-/

namespace A136279.P246515013941055313
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A014682 (A136280 (n + 1)).toNat

end

end A136279.P246515013941055313

/-!
# A136280: Twice A136279.

The programs for A136280, there is no canonical definition to state claims against.
-/

/-! ## A136280.P16333733145907760864

`2*A136279(n+1)`
-/

namespace A136280.P16333733145907760864
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A136279 (n + 1)

end

end A136280.P16333733145907760864

/-! ## A136280.P1639214414601543511

`A136279(n+1)+A136279(A005496(n))`
-/

namespace A136280.P1639214414601543511
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136279 (n + 1) + A136279 (A005496 n).toNat

end

end A136280.P1639214414601543511

/-! ## A136280.P12384052935452612216

`A136279(n+1)+A136279(A008727(n))`
-/

namespace A136280.P12384052935452612216
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136279 (n + 1) + A136279 (A008727 n).toNat

end

end A136280.P12384052935452612216

/-! ## A136280.P12922571456652689752

`A136279(n+1)+A136279(A077168(n))`
-/

namespace A136280.P12922571456652689752
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136279 (n + 1) + A136279 (A077168 n).toNat

end

end A136280.P12922571456652689752

/-! ## A136280.P11224715977290180814

`A136279(n+1)+A136279(A178787(n))`
-/

namespace A136280.P11224715977290180814
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136279 (n + 1) + A136279 (A178787 n).toNat

end

end A136280.P11224715977290180814

/-!
# A136281: Number of graphs on n labeled nodes with degree at most 2.

The programs for A136281, there is no canonical definition to state claims against.
-/

/-! ## A136281.P12363036482469147670

`A157253(2*n)`
-/

namespace A136281.P12363036482469147670
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A157253 (2 * n)

end

end A136281.P12363036482469147670

/-! ## A136281.P6651500278875041266

`A136284(A028310(n))+A000085(n)`
-/

namespace A136281.P6651500278875041266
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136284 (A028310 n).toNat + A000085 n

end

end A136281.P6651500278875041266

/-! ## A136281.P16479147234892953081

`A136284(A028310(n))+A099020(∑[n])`
-/

namespace A136281.P16479147234892953081
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136284 (A028310 n).toNat + A099020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136281.P16479147234892953081

/-! ## A136281.P10866899950332852426

`A136284(A233583(n+1))+A000085(n)`
-/

namespace A136281.P10866899950332852426
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136284 (A233583 (n + 1)).toNat + A000085 n

end

end A136281.P10866899950332852426

/-! ## A136281.P18322303190909098031

`A136284(A289207(n)+2)+A000085(n)`
-/

namespace A136281.P18322303190909098031
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136284 (A289207 n + 2).toNat + A000085 n

end

end A136281.P18322303190909098031

/-! ## A136281.P15058993308203734682

`A136284(A233583(n+1))+A099020(∑[n])`
-/

namespace A136281.P15058993308203734682
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136284 (A233583 (n + 1)).toNat + A099020 (∑ j ∈ Finset.range (n + 1), f1 j)

end

end A136281.P15058993308203734682

/-! ## A136281.P14267191971870953793

`A138177(A179865(n+1))+A136284(A028310(n))`
-/

namespace A136281.P14267191971870953793
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138177 (A179865 (n + 1)).toNat + A136284 (A028310 n).toNat

end

end A136281.P14267191971870953793

/-! ## A136281.P3433653144092293784

`A138177(A179865(n+1))+A136284(A233583(n+1))`
-/

namespace A136281.P3433653144092293784
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A138177 (A179865 (n + 1)).toNat + A136284 (A233583 (n + 1)).toNat

end

end A136281.P3433653144092293784

/-! ## A136281.P13807069932727992337

`A182222(∑[n])+A136284(A028310(n))`
-/

namespace A136281.P13807069932727992337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182222 (∑ j ∈ Finset.range (n + 1), f1 j) + A136284 (A028310 n).toNat

end

end A136281.P13807069932727992337

/-! ## A136281.P4447779342459070988

`A182222(∑[n])+A136284(A233583(n+1))`
-/

namespace A136281.P4447779342459070988
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A182222 (∑ j ∈ Finset.range (n + 1), f1 j) + A136284 (A233583 (n + 1)).toNat

end

end A136281.P4447779342459070988

/-!
# A136282: Number of graphs on n labeled nodes with degree at most 3.

The programs for A136282, there is no canonical definition to state claims against.
-/

/-! ## A136282.P16916295707533930520

`A136285(n+1)+A136281(n+1)`
-/

namespace A136282.P16916295707533930520
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136285 (n + 1) + A136281 (n + 1)

end

end A136282.P16916295707533930520

/-! ## A136282.P17058542034141436382

`A000085(n+1)+A136285(n+1)+A136284(n+1)`
-/

namespace A136282.P17058542034141436382
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000085 (n + 1) + (A136285 (n + 1) + A136284 (n + 1))

end

end A136282.P17058542034141436382

/-! ## A136282.P12665511187727880654

`A136283(n+1)-A136286(n+1)`
-/

namespace A136282.P12665511187727880654
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136283 (n + 1) - A136286 (n + 1)

end

end A136282.P12665511187727880654

/-!
# A136283: Number of graphs on n labeled nodes with degree at most 4.

The programs for A136283, there is no canonical definition to state claims against.
-/

/-! ## A136283.P5868493656668259599

`A136286(n+1)+A136282(n+1)`
-/

namespace A136283.P5868493656668259599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136286 (n + 1) + A136282 (n + 1)

end

end A136283.P5868493656668259599

/-! ## A136283.P1314845903560712579

`A136281(n+1)+A136286(n+1)+A136285(n+1)`
-/

namespace A136283.P1314845903560712579
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 (n + 1) + (A136286 (n + 1) + A136285 (n + 1))

end

end A136283.P1314845903560712579

/-! ## A136283.P15835854669900882546

`A136286(n+1)+A000085(n+1)+A136285(n+1)+A136284(n+1)`
-/

namespace A136283.P15835854669900882546
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136286 (n + 1) + (A000085 (n + 1) + (A136285 (n + 1) + A136284 (n + 1)))

end

end A136283.P15835854669900882546

/-!
# A136284: Number of graphs on n labeled nodes with maximal degree exactly 2.

The programs for A136284, there is no canonical definition to state claims against.
-/

/-! ## A136284.P11689984772110490546

`A136281(n+1)-Δ[A245176(n)]`
-/

namespace A136284.P11689984772110490546
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A245176 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 (n + 1) - (f1 (n + 1) - f1 n)

end

end A136284.P11689984772110490546

/-! ## A136284.P2923635532006665798

`A136281(n+1)-A000085(n+1)`
-/

namespace A136284.P2923635532006665798
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 (n + 1) - A000085 (n + 1)

end

end A136284.P2923635532006665798

/-! ## A136284.P549882056962370041

`A136281(n+1)-A099020(A179865(n+2))`
-/

namespace A136284.P549882056962370041
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 (n + 1) - A099020 (A179865 (n + 2)).toNat

end

end A136284.P549882056962370041

/-! ## A136284.P9734349557151112371

`A136281(n+1)-(A245176(n)+A067897(n+1))`
-/

namespace A136284.P9734349557151112371
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 (n + 1) - (A245176 n + A067897 (n + 1))

end

end A136284.P9734349557151112371

/-! ## A136284.P13310610614922251214

`A136281(n+1)+A245176(n)-A245176(n+1)`
-/

namespace A136284.P13310610614922251214
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 (n + 1) + (A245176 n - A245176 (n + 1))

end

end A136284.P13310610614922251214

/-! ## A136284.P9577892195324034336

`A136282(n+1)-(A136285(n+1)+A000085(n+1))`
-/

namespace A136284.P9577892195324034336
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136282 (n + 1) - (A136285 (n + 1) + A000085 (n + 1))

end

end A136284.P9577892195324034336

/-!
# A136285: Number of graphs on n labeled nodes with maximal degree exactly 3.

The programs for A136285, there is no canonical definition to state claims against.
-/

/-! ## A136285.P12342789528513354568

`A136282(1+n)-A136281(n+1)`
-/

namespace A136285.P12342789528513354568
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136282 (1 + n) - A136281 (n + 1)

end

end A136285.P12342789528513354568

/-! ## A136285.P16631204606121918851

`A136282(n+1)+Δ[-∑[A136281(n)]]`
-/

namespace A136285.P16631204606121918851
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136281 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  -(∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136282 (n + 1) + (f1 (n + 1) - f1 n)

end

end A136285.P16631204606121918851

/-! ## A136285.P3125504717988885553

`A136282(n+1)-(A136284(n+1)+A000085(n+1))`
-/

namespace A136285.P3125504717988885553
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136282 (n + 1) - (A136284 (n + 1) + A000085 (n + 1))

end

end A136285.P3125504717988885553

/-! ## A136285.P9530980198103241890

`A136283(n+1)-(A136286(n+1)+A136281(n+1))`
-/

namespace A136285.P9530980198103241890
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136283 (n + 1) - (A136286 (n + 1) + A136281 (n + 1))

end

end A136285.P9530980198103241890

/-!
# A136286: Number of graphs on n labeled nodes with maximal degree exactly 4.

The programs for A136286, there is no canonical definition to state claims against.
-/

/-! ## A136286.P8695491693609882326

`A136283(1+n)-A136282(n+1)`
-/

namespace A136286.P8695491693609882326
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136283 (1 + n) - A136282 (n + 1)

end

end A136286.P8695491693609882326

/-! ## A136286.P9069992300901557832

`A136283(n+1)-(A136285(n+1)+A136281(n+1))`
-/

namespace A136286.P9069992300901557832
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136283 (n + 1) - (A136285 (n + 1) + A136281 (n + 1))

end

end A136286.P9069992300901557832

/-! ## A136286.P4488800576898165770

`A136283(n+1)-(A000085(n+1)+A136285(n+1)+A136284(n+1))`
-/

namespace A136286.P4488800576898165770
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136283 (n + 1) - (A000085 (n + 1) + (A136285 (n + 1) + A136284 (n + 1)))

end

end A136286.P4488800576898165770

/-!
# A136288: Primes which are the absolute value of the alternating sum and difference of the first n primes.

The programs for A136288, the canonical program `A136288.P6117601976786394949` is in `Seq.B002.C003`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136288 has offset 1).

The definition of A136288 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 2802 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A136288.P6117601976786394949

`p?[A008347(n)]`

The canonical program, it is in `Seq.B002.C003`.
-/

namespace A136288

/-- `p?[A008347(n)]` -/
def P6117601976786394949.Spec : Prop :=
  ∀ n, P6117601976786394949.a n = A136288 (n + 1)

theorem P6117601976786394949.correct : P6117601976786394949.Spec := by
  intro n
  simp only [A136288, Nat.add_sub_cancel]

end A136288

/-! ## A136288.P14086958401986408588

`A008347(A131694(n+1))`
-/

namespace A136288.P14086958401986408588
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 (A131694 (n + 1)).toNat

end

end A136288.P14086958401986408588

namespace A136288

/-- `A008347(A131694(n+1))` -/
def P14086958401986408588.Spec : Prop :=
  ∀ n, P14086958401986408588.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P14769464067966718155

`p?[A010051(2*(n+1))+∑[A001223(2*n+1)]]`
-/

namespace A136288.P14769464067966718155
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A010051 (2 * (n + 1)) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P14769464067966718155

namespace A136288

/-- `p?[A010051(2*(n+1))+∑[A001223(2*n+1)]]` -/
def P14769464067966718155.Spec : Prop :=
  ∀ n, P14769464067966718155.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P15811707290296985321

`record[A006530(A008347(n+1))]`
-/

namespace A136288.P15811707290296985321
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A006530 (A008347 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136288.P15811707290296985321

namespace A136288

/-- `record[A006530(A008347(n+1))]` -/
def P15811707290296985321.Spec : Prop :=
  ∀ n, P15811707290296985321.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P7161652619604331832

`record[A020639(A008347(n+3))]`
-/

namespace A136288.P7161652619604331832
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (A008347 (n + 3)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136288.P7161652619604331832

namespace A136288

/-- `record[A020639(A008347(n+3))]` -/
def P7161652619604331832.Spec : Prop :=
  ∀ n, P7161652619604331832.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P6936278652080265273

`filter[A008347(n+1), A010051(#)]`
-/

namespace A136288.P6936278652080265273
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A010051 (f1 j).toNat = 1) n)

end

end A136288.P6936278652080265273

namespace A136288

/-- `filter[A008347(n+1), A010051(#)]` -/
def P6936278652080265273.Spec : Prop :=
  ∀ n, P6936278652080265273.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P12715310269913701313

`filter[A008347(n+1), A323153(#)]`
-/

namespace A136288.P12715310269913701313
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008347 (n + 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => A323153 (f1 j).toNat = 1) n)

end

end A136288.P12715310269913701313

namespace A136288

/-- `filter[A008347(n+1), A323153(#)]` -/
def P12715310269913701313.Spec : Prop :=
  ∀ n, P12715310269913701313.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P102515202627263165

`p?[Δ[A355726(n)]]`
-/

namespace A136288.P102515202627263165
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A355726 n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P102515202627263165

namespace A136288

/-- `p?[Δ[A355726(n)]]` -/
def P102515202627263165.Spec : Prop :=
  ∀ n, P102515202627263165.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P955700081787184727

`p?[A036467(n)-1]`
-/

namespace A136288.P955700081787184727
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A036467 n - 1

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P955700081787184727

namespace A136288

/-- `p?[A036467(n)-1]` -/
def P955700081787184727.Spec : Prop :=
  ∀ n, P955700081787184727.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P9582969039206544536

`p?[A008578(n)-a(n-1)]` with `a(0)=1`
-/

namespace A136288.P9582969039206544536
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [1] fun n f1 =>
  A008578 n - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P9582969039206544536

namespace A136288

/-- `p?[A008578(n)-a(n-1)]` -/
def P9582969039206544536.Spec : Prop :=
  ∀ n, P9582969039206544536.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P13462361298051453743

`p?[A040976(n+1)-a(n-1)]` with `a(0)=0`
-/

namespace A136288.P13462361298051453743
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [0] fun n f1 =>
  A040976 (n + 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P13462361298051453743

namespace A136288

/-- `p?[A040976(n+1)-a(n-1)]` -/
def P13462361298051453743.Spec : Prop :=
  ∀ n, P13462361298051453743.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P1937462092258694977

`p?[A000040(n+1)-a(n-1)]` with `a(0)=2`
-/

namespace A136288.P1937462092258694977
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  A000040 (n + 1) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P1937462092258694977

namespace A136288

/-- `p?[A000040(n+1)-a(n-1)]` -/
def P1937462092258694977.Spec : Prop :=
  ∀ n, P1937462092258694977.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P13514564064924976899

`p?[A080339(2*(n+1))+∑[A001223(2*n+1)]]`
-/

namespace A136288.P13514564064924976899
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001223 (2 * n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A080339 (2 * (n + 1)) + ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P13514564064924976899

namespace A136288

/-- `p?[A080339(2*(n+1))+∑[A001223(2*n+1)]]` -/
def P13514564064924976899.Spec : Prop :=
  ∀ n, P13514564064924976899.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P17249885663643988528

`p?[record[A020639(n+2)]-a(n-1)]` with `a(0)=2`
-/

namespace A136288.P17249885663643988528
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A020639 (n + 2)

def f1 : ℕ → ℤ := SequenceMachineLib.rec [2] fun n f1 =>
  f2 (SequenceMachineLib.nth (fun j => ∀ l < j, f2 l < f2 j) n) - f1 (n - 1)

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P17249885663643988528

namespace A136288

/-- `p?[record[A020639(n+2)]-a(n-1)]` -/
def P17249885663643988528.Spec : Prop :=
  ∀ n, P17249885663643988528.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P7746880512845232818

`record[A093074(∑[A054541(2*(n+1))])]`
-/

namespace A136288.P7746880512845232818
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A054541 (2 * (n + 1))

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A093074 (∑ j ∈ Finset.range (n + 1), f2 j).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136288.P7746880512845232818

namespace A136288

/-- `record[A093074(∑[A054541(2*(n+1))])]` -/
def P7746880512845232818.Spec : Prop :=
  ∀ n, P7746880512845232818.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P11582856443787323253

`p?[A131808(p?[2*n+1])]`
-/

namespace A136288.P11582856443787323253
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  2 * n + 1

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131808 (f2 (SequenceMachineLib.nth (fun j => (f2 j).Prime) n))

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P11582856443787323253

namespace A136288

/-- `p?[A131808(p?[2*n+1])]` -/
def P11582856443787323253.Spec : Prop :=
  ∀ n, P11582856443787323253.a n = A136288 (n + 1)

end A136288

/-! ## A136288.P986581139318169037

`p?[A131808(A000040(n+1))]`
-/

namespace A136288.P986581139318169037
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A131808 (A000040 (n + 1)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136288.P986581139318169037

namespace A136288

/-- `p?[A131808(A000040(n+1))]` -/
def P986581139318169037.Spec : Prop :=
  ∀ n, P986581139318169037.a n = A136288 (n + 1)

end A136288

/-!
# A136289: Start with three pennies touching each other on a tabletop. In each generation, add pennies subject to the rule that a penny can be placed only when (at least) two pennies are already in position to determine its position; sequence gives number of pennies added at generation n.

The programs for A136289, the canonical program `A136289.P5685548749294884616` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136289 has offset 0).

The definition of A136289 is `conjectured`: the Lean definition is a formula that matches the known terms it was checked against, but it is not proven. The canonical program matched 10000 terms. A proof of the Spec of a program (its theorem correct) only shows that the program equals the Lean definition, which is conjectured.
-/

/-! ## A136289.P15188209666604293060

`a(n-3)+6` with `a(0)=3, a(1)=3, a(2)=6`
-/

namespace A136289.P15188209666604293060
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [3, 3, 6] fun n a =>
  a (n - 3) + 6

end

end A136289.P15188209666604293060

namespace A136289

/-- `a(n-3)+6` -/
def P15188209666604293060.Spec : Prop :=
  ∀ n, (P15188209666604293060.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P16777016434372885191

`3*floor(2*n/3)+3`
-/

namespace A136289.P16777016434372885191
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * ⌊(2 * n : ℚ) / 3⌋ + 3

end

end A136289.P16777016434372885191

namespace A136289

/-- `3*floor(2*n/3)+3` -/
def P16777016434372885191.Spec : Prop :=
  ∀ n, P16777016434372885191.a n = A136289 n

end A136289

/-! ## A136289.P16050834639798119429

`2*(n+1+sin(2*(n+1)*π/3)/sqrt(3))`
-/

namespace A136289.P16050834639798119429
noncomputable section

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  2 * ((n + 1 : ℝ) + Real.sin ((2 * (n + 1) : ℝ) * Real.pi / 3) / Real.sqrt (3 : ℝ))

end

end A136289.P16050834639798119429

namespace A136289

/-- `2*(n+1+sin(2*(n+1)*π/3)/sqrt(3))` -/
def P16050834639798119429.Spec : Prop :=
  ∀ n, P16050834639798119429.a n = (A136289 n : ℝ)

end A136289

/-! ## A136289.P5685548749294884616

`∑[C(gcd(3, ∑[n]), 2)]`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136289

/-- `∑[C(gcd(3, ∑[n]), 2)]` -/
def P5685548749294884616.Spec : Prop :=
  ∀ n, (P5685548749294884616.a n : ℤ) = A136289 n

theorem P5685548749294884616.correct : P5685548749294884616.Spec := by
  intro n
  simp only [A136289]

end A136289

/-! ## A136289.P1267805998925308780

`∑[lcm(3, 1-n%3)]`
-/

namespace A136289.P1267805998925308780
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.lcm 3 (1 - ((n % 3 : ℕ) : ℤ))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P1267805998925308780

namespace A136289

/-- `∑[lcm(3, 1-n%3)]` -/
def P1267805998925308780.Spec : Prop :=
  ∀ n, (P1267805998925308780.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P11047872357403459168

`∑[3%gcd(9, ∑[n]²)]`
-/

namespace A136289.P11047872357403459168
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 % Nat.gcd 9 ((∑ j ∈ Finset.range (n + 1), f2 j) ^ 2)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P11047872357403459168

namespace A136289

/-- `∑[3%gcd(9, ∑[n]²)]` -/
def P11047872357403459168.Spec : Prop :=
  ∀ n, (P11047872357403459168.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P3486469156483420713

`∑[log2(gcd(8, ∑[n]%3))]`
-/

namespace A136289.P3486469156483420713
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n

def f1 : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  Real.logb 2 (Nat.gcd 8 ((∑ j ∈ Finset.range (n + 1), f2 j) % 3) : ℝ)

def a : ℕ → ℝ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P3486469156483420713

namespace A136289

/-- `∑[log2(gcd(8, ∑[n]%3))]` -/
def P3486469156483420713.Spec : Prop :=
  ∀ n, P3486469156483420713.a n = (A136289 n : ℝ)

end A136289

/-! ## A136289.P16763516461742119924

`∑[C(3, dr(Δ[n^3]))]`
-/

namespace A136289.P16763516461742119924
noncomputable section

def f2 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 3

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.choose 3 (SequenceMachineLib.digitalRoot ((f2 (n + 1) : ℤ) - (f2 n : ℤ)))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P16763516461742119924

namespace A136289

/-- `∑[C(3, dr(Δ[n^3]))]` -/
def P16763516461742119924.Spec : Prop :=
  ∀ n, (P16763516461742119924.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P9054432609654108732

`∑[abs(a(n-3))]` with `a(0)=3, a(1)=0, a(2)=3`
-/

namespace A136289.P9054432609654108732
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P9054432609654108732

namespace A136289

/-- `∑[abs(a(n-3))]` -/
def P9054432609654108732.Spec : Prop :=
  ∀ n, (P9054432609654108732.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P2971654611100558882

`∑[dr(a(n-3))]` with `a(0)=3, a(1)=0, a(2)=3`
-/

namespace A136289.P2971654611100558882
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  SequenceMachineLib.digitalRoot (f1 (n - 3) : ℤ)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P2971654611100558882

namespace A136289

/-- `∑[dr(a(n-3))]` -/
def P2971654611100558882.Spec : Prop :=
  ∀ n, (P2971654611100558882.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P5307762785642326603

`∑[floor(a(n-3))]` with `a(0)=3, a(1)=0, a(2)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A136289.P5307762785642326603
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P5307762785642326603

namespace A136289

/-- `∑[floor(a(n-3))]` -/
def P5307762785642326603.Spec : Prop :=
  ∀ n, (P5307762785642326603.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P8734815144569625183

`∑[ceil(a(n-3))]` with `a(0)=3, a(1)=0, a(2)=3`

`ceil` is left out, it is the identity on integers.
-/

namespace A136289.P8734815144569625183
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P8734815144569625183

namespace A136289

/-- `∑[ceil(a(n-3))]` -/
def P8734815144569625183.Spec : Prop :=
  ∀ n, (P8734815144569625183.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P5248652670388381166

`∑[round(a(n-3))]` with `a(0)=3, a(1)=0, a(2)=3`

`round` is left out, it is the identity on integers.
-/

namespace A136289.P5248652670388381166
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P5248652670388381166

namespace A136289

/-- `∑[round(a(n-3))]` -/
def P5248652670388381166.Spec : Prop :=
  ∀ n, (P5248652670388381166.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P9759880243222277231

`∑[3*(1-n)²%3]`
-/

namespace A136289.P9759880243222277231
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  3 * Int.tmod ((1 - (n : ℤ)) ^ 2) 3

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P9759880243222277231

namespace A136289

/-- `∑[3*(1-n)²%3]` -/
def P9759880243222277231.Spec : Prop :=
  ∀ n, P9759880243222277231.a n = A136289 n

end A136289

/-! ## A136289.P16078492316636730666

`∑[(3*(n+2)²)%9]`
-/

namespace A136289.P16078492316636730666
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  3 * (n + 2) ^ 2 % 9

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P16078492316636730666

namespace A136289

/-- `∑[(3*(n+2)²)%9]` -/
def P16078492316636730666.Spec : Prop :=
  ∀ n, (P16078492316636730666.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P495670303768409844

`∑[xor(2, ((n+1)%3)!)]`
-/

namespace A136289.P495670303768409844
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Nat.xor 2 (Nat.factorial ((n + 1) % 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P495670303768409844

namespace A136289

/-- `∑[xor(2, ((n+1)%3)!)]` -/
def P495670303768409844.Spec : Prop :=
  ∀ n, (P495670303768409844.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P15559911175655819028

`Δ[n²]+(n+2)%3`
-/

namespace A136289.P15559911175655819028
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  n ^ 2

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (f1 (n + 1) : ℤ) - (f1 n : ℤ) + (((n + 2) % 3 : ℕ) : ℤ)

end

end A136289.P15559911175655819028

namespace A136289

/-- `Δ[n²]+(n+2)%3` -/
def P15559911175655819028.Spec : Prop :=
  ∀ n, P15559911175655819028.a n = A136289 n

end A136289

/-! ## A136289.P14916420068370520337

`∑[C(a(n-3), 2)]` with `a(0)=3, a(1)=0, a(2)=3`
-/

namespace A136289.P14916420068370520337
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  Nat.choose (f1 (n - 3)) 2

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P14916420068370520337

namespace A136289

/-- `∑[C(a(n-3), 2)]` -/
def P14916420068370520337.Spec : Prop :=
  ∀ n, (P14916420068370520337.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P13392687898149508824

`∑[and(3, a(n-3))]` with `a(0)=3, a(1)=0, a(2)=3`
-/

namespace A136289.P13392687898149508824
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [3, 0, 3] fun n f1 =>
  Nat.land 3 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P13392687898149508824

namespace A136289

/-- `∑[and(3, a(n-3))]` -/
def P13392687898149508824.Spec : Prop :=
  ∀ n, (P13392687898149508824.a n : ℤ) = A136289 n

end A136289

/-! ## A136289.P15535855268805961003

`∑[∑[ogf((3+3x^2)/(1+x+x^2))]]`
-/

namespace A136289.P15535855268805961003
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [3, 0, 3] [1, 1, 1] n

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f2 j

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136289.P15535855268805961003

namespace A136289

/-- `∑[∑[ogf((3+3x^2)/(1+x+x^2))]]` -/
def P15535855268805961003.Spec : Prop :=
  ∀ n, P15535855268805961003.a n = A136289 n

end A136289

/-!
# A136290: a(0)=1, a(1)=3, a(2)=9, a(3)=12, a(4)=15; thereafter a(n) = a(n-1) + a(n-3) - a(n-4).

The programs for A136290, the canonical program `A136290.P8767531650031746160` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136290 has offset 0).

The definition of A136290 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `a(n-1)+a(n-3)-a(n-4)` (program `A136290.P8767531650031746160`, by `A136290.P8767531650031746160.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136290.P9534756801046984874

`ogf((1+2x+6x^2+2x^3+x^4)/(1-x-x^3+x^4))`
-/

namespace A136290.P9534756801046984874
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 2, 6, 2, 1] [1, -1, 0, -1, 1] n

end

end A136290.P9534756801046984874

namespace A136290

/-- `ogf((1+2x+6x^2+2x^3+x^4)/(1-x-x^3+x^4))` -/
def P9534756801046984874.Spec : Prop :=
  ∀ n, P9534756801046984874.a n = A136290 n

/-- Found by the tactic `generating_function`. -/
theorem P9534756801046984874.correct : P9534756801046984874.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136290, Nat.add_sub_cancel, A136290.P9534756801046984874.a, A136290.P8767531650031746160.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 5) _ _ (by simp)]
        simp only [show m + 5 - 1 = m + 4 by omega, show m + 4 < m + 5 by omega, show m + 5 - 3 = m + 2 by omega, show m + 2 < m + 5 by omega, show m + 5 - 4 = m + 1 by omega, show m + 1 < m + 5 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A136290

/-! ## A136290.P8767531650031746160

`a(n-1)+a(n-3)-a(n-4)` with `a(0)=1, a(1)=3, a(2)=9, a(3)=12, a(4)=15`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136290

/-- `a(n-1)+a(n-3)-a(n-4)` -/
def P8767531650031746160.Spec : Prop :=
  ∀ n, P8767531650031746160.a n = A136290 n

theorem P8767531650031746160.correct : P8767531650031746160.Spec := by
  intro n
  simp only [A136290]

end A136290

/-! ## A136290.P9596090512444665014

`a(n-3)+12` with `a(0)=1, a(1)=3, a(2)=9, a(3)=12`
-/

namespace A136290.P9596090512444665014
noncomputable section

def a : ℕ → ℕ := SequenceMachineLib.rec [1, 3, 9, 12] fun n a =>
  a (n - 3) + 12

end

end A136290.P9596090512444665014

namespace A136290

/-- `a(n-3)+12` -/
def P9596090512444665014.Spec : Prop :=
  ∀ n, (P9596090512444665014.a n : ℤ) = A136290 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9596090512444665014.correct : P9596090512444665014.Spec := by
  sequence_tactic Tactics.keepers_merged [A136290] [A136290.P9596090512444665014.a, A136290.P8767531650031746160.a] []

end A136290

/-! ## A136290.P9562493031189815250

`∑[floor(a(n-3))]` with `a(0)=1, a(1)=2, a(2)=6, a(3)=3, a(4)=3`

`floor` is left out, it is the identity on integers.
-/

namespace A136290.P9562493031189815250
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6, 3, 3] fun n f1 =>
  f1 (n - 3)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136290.P9562493031189815250

namespace A136290

/-- `∑[floor(a(n-3))]` -/
def P9562493031189815250.Spec : Prop :=
  ∀ n, (P9562493031189815250.a n : ℤ) = A136290 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9562493031189815250.correct : P9562493031189815250.Spec := by
  sequence_tactic Tactics.keepers_merged [A136290] [A136290.P9562493031189815250.f1, A136290.P9562493031189815250.a, A136290.P8767531650031746160.a] []

end A136290

/-! ## A136290.P7764232202005240567

`∑[gcd(6, a(n-3))]` with `a(0)=1, a(1)=2, a(2)=6, a(3)=3, a(4)=3`
-/

namespace A136290.P7764232202005240567
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6, 3, 3] fun n f1 =>
  Nat.gcd 6 (f1 (n - 3))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136290.P7764232202005240567

namespace A136290

/-- `∑[gcd(6, a(n-3))]` -/
def P7764232202005240567.Spec : Prop :=
  ∀ n, (P7764232202005240567.a n : ℤ) = A136290 n

end A136290

/-! ## A136290.P1583674059781154041

`∑[a(n-3)%7]` with `a(0)=1, a(1)=2, a(2)=6, a(3)=3, a(4)=3`
-/

namespace A136290.P1583674059781154041
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.rec [1, 2, 6, 3, 3] fun n f1 =>
  f1 (n - 3) % 7

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136290.P1583674059781154041

namespace A136290

/-- `∑[a(n-3)%7]` -/
def P1583674059781154041.Spec : Prop :=
  ∀ n, (P1583674059781154041.a n : ℤ) = A136290 n

/-- Found by the tactic `keepers_merged`. -/
theorem P1583674059781154041.correct : P1583674059781154041.Spec := by
  sequence_tactic Tactics.keepers_merged [A136290] [A136290.P1583674059781154041.f1, A136290.P1583674059781154041.a, A136290.P8767531650031746160.a] []

end A136290

/-! ## A136290.P1493177210290753862

`∑[gcd(6, A099838(n))]`
-/

namespace A136290.P1493177210290753862
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  Int.gcd 6 (A099838 n)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136290.P1493177210290753862

namespace A136290

/-- `∑[gcd(6, A099838(n))]` -/
def P1493177210290753862.Spec : Prop :=
  ∀ n, (P1493177210290753862.a n : ℤ) = A136290 n

end A136290

/-! ## A136290.P15819272965841097498

`A163804(n)+4*n`
-/

namespace A136290.P15819272965841097498
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A163804 n + (4 * n : ℤ)

end

end A136290.P15819272965841097498

namespace A136290

/-- `A163804(n)+4*n` -/
def P15819272965841097498.Spec : Prop :=
  ∀ n, P15819272965841097498.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15819272965841097498.correct : P15819272965841097498.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P15819272965841097498.a, A136290.P8767531650031746160.a] [A163804, A163804.P6059804995327160136.a]

end A136290

/-! ## A136290.P2785287456148777634

`∑[dr(A101096(n+1))]`
-/

namespace A136290.P2785287456148777634
noncomputable section

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (A101096 (n + 1))

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136290.P2785287456148777634

namespace A136290

/-- `∑[dr(A101096(n+1))]` -/
def P2785287456148777634.Spec : Prop :=
  ∀ n, (P2785287456148777634.a n : ℤ) = A136290 n

end A136290

/-! ## A136290.P3637683888121656113

`∑[dr(∑[A101095(n+1)])]`
-/

namespace A136290.P3637683888121656113
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A101095 (n + 1)

def f1 : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.digitalRoot (∑ j ∈ Finset.range (n + 1), f2 j)

def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136290.P3637683888121656113

namespace A136290

/-- `∑[dr(∑[A101095(n+1)])]` -/
def P3637683888121656113.Spec : Prop :=
  ∀ n, (P3637683888121656113.a n : ℤ) = A136290 n

end A136290

/-! ## A136290.P2192719535398999646

`A008574(n)+1-(n+1)%3`
-/

namespace A136290.P2192719535398999646
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n + (1 - (((n + 1) % 3 : ℕ) : ℤ))

end

end A136290.P2192719535398999646

namespace A136290

/-- `A008574(n)+1-(n+1)%3` -/
def P2192719535398999646.Spec : Prop :=
  ∀ n, P2192719535398999646.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P2192719535398999646.correct : P2192719535398999646.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P2192719535398999646.a, A136290.P8767531650031746160.a] [A008574, A008574.P1300280032690682112.a]

end A136290

/-! ## A136290.P7215728993603622536

`A008706(n)-A064429(n)`
-/

namespace A136290.P7215728993603622536
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008706 n - A064429 n

end

end A136290.P7215728993603622536

namespace A136290

/-- `A008706(n)-A064429(n)` -/
def P7215728993603622536.Spec : Prop :=
  ∀ n, P7215728993603622536.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7215728993603622536.correct : P7215728993603622536.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P7215728993603622536.a, A136290.P8767531650031746160.a] [A008706, A008706.P1571514609299617601.a, A064429, A064429.P9109266708527274454.a]

end A136290

/-! ## A136290.P4413401966675540421

`A008574(n)-A102283(n)`
-/

namespace A136290.P4413401966675540421
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008574 n - A102283 n

end

end A136290.P4413401966675540421

namespace A136290

/-- `A008574(n)-A102283(n)` -/
def P4413401966675540421.Spec : Prop :=
  ∀ n, P4413401966675540421.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P4413401966675540421.correct : P4413401966675540421.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P4413401966675540421.a, A136290.P8767531650031746160.a] [A008574, A008574.P1300280032690682112.a, A102283, A102283.P18218274576938374007.a]

end A136290

/-! ## A136290.P12603256141624649974

`A298024(n)-A004396(n)`
-/

namespace A136290.P12603256141624649974
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A298024 n - A004396 n

end

end A136290.P12603256141624649974

namespace A136290

/-- `A298024(n)-A004396(n)` -/
def P12603256141624649974.Spec : Prop :=
  ∀ n, P12603256141624649974.a n = A136290 n

end A136290

/-! ## A136290.P14800196646765821410

`A047266(n+1)+A004277(n)`
-/

namespace A136290.P14800196646765821410
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A047266 (n + 1) + A004277 n

end

end A136290.P14800196646765821410

namespace A136290

/-- `A047266(n+1)+A004277(n)` -/
def P14800196646765821410.Spec : Prop :=
  ∀ n, P14800196646765821410.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14800196646765821410.correct : P14800196646765821410.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P14800196646765821410.a, A136290.P8767531650031746160.a] [A004277, A004277.P16884561295845951342.a, A047266, A047266.P2940400626504877787.a]

end A136290

/-! ## A136290.P1489608025351351911

`A347838(n+1)-A040000(n)`
-/

namespace A136290.P1489608025351351911
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A347838 (n + 1) - A040000 n

end

end A136290.P1489608025351351911

namespace A136290

/-- `A347838(n+1)-A040000(n)` -/
def P1489608025351351911.Spec : Prop :=
  ∀ n, P1489608025351351911.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P1489608025351351911.correct : P1489608025351351911.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P1489608025351351911.a, A136290.P8767531650031746160.a] [A040000, A040000.P13981935369101830614.a, A347838, A347838.P5759428233313741391.a]

end A136290

/-! ## A136290.P11961224064281898124

`2*A004277(n)-A106510(n)`
-/

namespace A136290.P11961224064281898124
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A004277 n - A106510 n

end

end A136290.P11961224064281898124

namespace A136290

/-- `2*A004277(n)-A106510(n)` -/
def P11961224064281898124.Spec : Prop :=
  ∀ n, P11961224064281898124.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P11961224064281898124.correct : P11961224064281898124.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P11961224064281898124.a, A136290.P8767531650031746160.a] [A004277, A004277.P16884561295845951342.a, A106510, A106510.P17145326176693079754.a]

end A136290

/-! ## A136290.P5888733400365073634

`A219529(n)-2*A004396(n)`
-/

namespace A136290.P5888733400365073634
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A219529 n - 2 * A004396 n

end

end A136290.P5888733400365073634

namespace A136290

/-- `A219529(n)-2*A004396(n)` -/
def P5888733400365073634.Spec : Prop :=
  ∀ n, P5888733400365073634.a n = A136290 n

end A136290

/-! ## A136290.P15214302039850129638

`2*A298024(n)-A219529(n)`
-/

namespace A136290.P15214302039850129638
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  2 * A298024 n - A219529 n

end

end A136290.P15214302039850129638

namespace A136290

/-- `2*A298024(n)-A219529(n)` -/
def P15214302039850129638.Spec : Prop :=
  ∀ n, P15214302039850129638.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15214302039850129638.correct : P15214302039850129638.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P15214302039850129638.a, A136290.P8767531650031746160.a] [A219529, A219529.P17213401734047467764.a, A298024, A298024.P3777845383164226265.a]

end A136290

/-! ## A136290.P10087088538704014088

`A008458(n)-(A064429(n)+n)`
-/

namespace A136290.P10087088538704014088
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A008458 n - (A064429 n + (n : ℤ))

end

end A136290.P10087088538704014088

namespace A136290

/-- `A008458(n)-(A064429(n)+n)` -/
def P10087088538704014088.Spec : Prop :=
  ∀ n, P10087088538704014088.a n = A136290 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P10087088538704014088.correct : P10087088538704014088.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136290] [A136290.P10087088538704014088.a, A136290.P8767531650031746160.a] [A008458, A008458.P7339383310184415644.a, A064429, A064429.P9109266708527274454.a]

end A136290

/-!
# A136293: Linear bound on the genera of Heegaard splittings of closed, orientable 3-manifolds that admit a generalized triangulation with n generalized tetrahedra.

The programs for A136293, the canonical program `A136293.P9085425086307939767` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136293 has offset 0).

The definition of A136293 is `assumedProven` (OEIS-proven): the Lean definition is an OEIS formula that is not marked as a conjecture, and every sequence it uses is verified or OEIS-proven. Lean has not checked the formula. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: OEIS-proven.
-/

/-! ## A136293.P9085425086307939767

`76*n+26`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136293

/-- `76*n+26` -/
def P9085425086307939767.Spec : Prop :=
  ∀ n, (P9085425086307939767.a n : ℤ) = A136293 n

theorem P9085425086307939767.correct : P9085425086307939767.Spec := by
  intro n
  simp only [A136293]

end A136293

/-!
# A136294: Primes of the form a^a + b^b + c^c + d^d + e^e + f^f.

The programs for A136294, there is no canonical definition to state claims against.
-/

/-! ## A136294.P8061477979502108806

`p?[A206813(2*n+5)-7]`
-/

namespace A136294.P8061477979502108806
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A206813 (2 * n + 5) - 7

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => (f1 j).toNat.Prime) n)

end

end A136294.P8061477979502108806

/-! ## A136294.P3143245637542191273

`A166063(record[Δ[A400692(n+1)]])`
-/

namespace A136294.P3143245637542191273
noncomputable section

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A400692 (n + 1)

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f2 (n + 1) - f2 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A166063 (f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)).toNat

end

end A136294.P3143245637542191273

/-!
# A136295: Multiples of 100 which begin a span of 100 composite numbers.

The programs for A136295, there is no canonical definition to state claims against.
-/

/-! ## A136295.P5069864386539951384

`10*10*A181098(n+1)`
-/

namespace A136295.P5069864386539951384
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  10 * (10 * A181098 (n + 1))

end

end A136295.P5069864386539951384

/-!
# A136296: "Special augmented primes": primes p such that the decimal number 1p1 is divisible by p.

The programs for A136296, there is no canonical definition to state claims against.
-/

/-! ## A136296.P1805332884561758329

`record[A001271(A367583(3*n+2))]`
-/

namespace A136296.P1805332884561758329
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001271 (A367583 (3 * n + 2)).toNat

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  f1 (SequenceMachineLib.nth (fun j => ∀ l < j, f1 l < f1 j) n)

end

end A136296.P1805332884561758329

/-! ## A136296.P16921949820607370249

`∩[A116436(n+1), A181086(n+1)]`
-/

namespace A136296.P16921949820607370249
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A116436 (n + 1)

def f2 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A181086 (n + 1)

open Classical in
def a : ℕ → ℕ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.nth (fun x => (∃ j, f1 j = (x : ℤ)) ∧ ∃ j, f2 j = (x : ℤ)) n

end

end A136296.P16921949820607370249

/-!
# A136297: a(n) = 3*a(n-1) - 3*a(n-2) + 3*a(n-3), with a(0)=1, a(1)=3, a(2)=1.

The programs for A136297, the canonical program `A136297.P4402827435123461567` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136297 has offset 0).

The definition of A136297 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-3*a(n-2)+3*a(n-3)` (program `A136297.P4402827435123461567`, by `A136297.P4402827435123461567.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136297.P7314750106603693564

`ogf((1-5x^2)/(1-3x+3x^2-3x^3))`
-/

namespace A136297.P7314750106603693564
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, 0, -5] [1, -3, 3, -3] n

end

end A136297.P7314750106603693564

namespace A136297

/-- `ogf((1-5x^2)/(1-3x+3x^2-3x^3))` -/
def P7314750106603693564.Spec : Prop :=
  ∀ n, P7314750106603693564.a n = A136297 n

/-- Found by the tactic `generating_function`. -/
theorem P7314750106603693564.correct : P7314750106603693564.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136297, Nat.add_sub_cancel, A136297.P7314750106603693564.a, A136297.P4402827435123461567.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 3) _ _ (by simp)]
        simp only [show m + 3 - 1 = m + 2 by omega, show m + 2 < m + 3 by omega, show m + 3 - 2 = m + 1 by omega, show m + 1 < m + 3 by omega, show m + 3 - 3 = m by omega, show m < m + 3 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A136297

/-! ## A136297.P4402827435123461567

`3*a(n-1)-3*a(n-2)+3*a(n-3)` with `a(0)=1, a(1)=3, a(2)=1`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136297

/-- `3*a(n-1)-3*a(n-2)+3*a(n-3)` -/
def P4402827435123461567.Spec : Prop :=
  ∀ n, P4402827435123461567.a n = A136297 n

theorem P4402827435123461567.correct : P4402827435123461567.Spec := by
  intro n
  simp only [A136297]

end A136297

/-! ## A136297.P9251272310056694024

`3*(a(n-1)+a(n-3)-a(n-2))` with `a(0)=1, a(1)=3, a(2)=1`
-/

namespace A136297.P9251272310056694024
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 3, 1] fun n a =>
  3 * (a (n - 1) + (a (n - 3) - a (n - 2)))

end

end A136297.P9251272310056694024

namespace A136297

/-- `3*(a(n-1)+a(n-3)-a(n-2))` -/
def P9251272310056694024.Spec : Prop :=
  ∀ n, P9251272310056694024.a n = A136297 n

/-- Found by the tactic `keepers_merged`. -/
theorem P9251272310056694024.correct : P9251272310056694024.Spec := by
  sequence_tactic Tactics.keepers_merged [A136297] [A136297.P9251272310056694024.a, A136297.P4402827435123461567.a] []

end A136297

/-! ## A136297.P7454782879139077278

`A140498(n)-6*A052103(n)`
-/

namespace A136297.P7454782879139077278
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140498 n - 6 * A052103 n

end

end A136297.P7454782879139077278

namespace A136297

/-- `A140498(n)-6*A052103(n)` -/
def P7454782879139077278.Spec : Prop :=
  ∀ n, P7454782879139077278.a n = A136297 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P7454782879139077278.correct : P7454782879139077278.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P7454782879139077278.a, A136297.P4402827435123461567.a] [A052103, A052103.P5621406826376020817.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-! ## A136297.P410143370870214958

`A140498(n)-6*Δ[A137247(n)]`
-/

namespace A136297.P410143370870214958
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137247 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140498 n - 6 * (f1 (n + 1) - f1 n)

end

end A136297.P410143370870214958

namespace A136297

/-- `A140498(n)-6*Δ[A137247(n)]` -/
def P410143370870214958.Spec : Prop :=
  ∀ n, P410143370870214958.a n = A136297 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P410143370870214958.correct : P410143370870214958.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P410143370870214958.f1, A136297.P410143370870214958.a, A136297.P4402827435123461567.a] [A137247, A137247.P11055038134138132314.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-! ## A136297.P18178416243460453407

`A140498(n)-6*Δ[A052101(n)/2]`
-/

namespace A136297.P18178416243460453407
noncomputable section

def f1 : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A052101 n : ℚ) / 2

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A140498 n : ℚ) - 6 * (f1 (n + 1) - f1 n)

end

end A136297.P18178416243460453407

namespace A136297

/-- `A140498(n)-6*Δ[A052101(n)/2]` -/
def P18178416243460453407.Spec : Prop :=
  ∀ n, P18178416243460453407.a n = (A136297 n : ℚ)

/-- Found by the tactic `keepers_merged_references`. -/
theorem P18178416243460453407.correct : P18178416243460453407.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P18178416243460453407.f1, A136297.P18178416243460453407.a, A136297.P4402827435123461567.a] [A052101, A052101.P9772168536753560830.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-! ## A136297.P14492829050016680261

`A140498(n)-6*(∑[A052102(n)]-A052102(n))`
-/

namespace A136297.P14492829050016680261
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A052102 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140498 n - 6 * (∑ j ∈ Finset.range (n + 1), f1 j - A052102 n)

end

end A136297.P14492829050016680261

namespace A136297

/-- `A140498(n)-6*(∑[A052102(n)]-A052102(n))` -/
def P14492829050016680261.Spec : Prop :=
  ∀ n, P14492829050016680261.a n = A136297 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P14492829050016680261.correct : P14492829050016680261.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P14492829050016680261.f1, A136297.P14492829050016680261.a, A136297.P4402827435123461567.a] [A052102, A052102.P8974302052694830250.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-! ## A136297.P9818140909675636103

`A140498(n)-6*(A137256(n)-A052102(n+1))`
-/

namespace A136297.P9818140909675636103
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140498 n - 6 * (A137256 n - A052102 (n + 1))

end

end A136297.P9818140909675636103

namespace A136297

/-- `A140498(n)-6*(A137256(n)-A052102(n+1))` -/
def P9818140909675636103.Spec : Prop :=
  ∀ n, P9818140909675636103.a n = A136297 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9818140909675636103.correct : P9818140909675636103.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P9818140909675636103.a, A136297.P4402827435123461567.a] [A052102, A052102.P8974302052694830250.a, A137256, A137256.P9545406633931337133.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-! ## A136297.P6101411640211122431

`A140498(n)-6*(A137247(n+1)-A137247(n))`
-/

namespace A136297.P6101411640211122431
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140498 n - 6 * (A137247 (n + 1) - A137247 n)

end

end A136297.P6101411640211122431

namespace A136297

/-- `A140498(n)-6*(A137247(n+1)-A137247(n))` -/
def P6101411640211122431.Spec : Prop :=
  ∀ n, P6101411640211122431.a n = A136297 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6101411640211122431.correct : P6101411640211122431.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P6101411640211122431.a, A136297.P4402827435123461567.a] [A137247, A137247.P11055038134138132314.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-! ## A136297.P16716492911452299825

`A140498(n)-6*(Δ[A137256(n)]-A137256(n))`
-/

namespace A136297.P16716492911452299825
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A137256 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A140498 n - 6 * (f1 (n + 1) - f1 n - A137256 n)

end

end A136297.P16716492911452299825

namespace A136297

/-- `A140498(n)-6*(Δ[A137256(n)]-A137256(n))` -/
def P16716492911452299825.Spec : Prop :=
  ∀ n, P16716492911452299825.a n = A136297 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16716492911452299825.correct : P16716492911452299825.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136297] [A136297.P16716492911452299825.f1, A136297.P16716492911452299825.a, A136297.P4402827435123461567.a] [A137256, A137256.P9545406633931337133.a, A140498, A140498.P16666208644782225024.a]

end A136297

/-!
# A136298: a(n) = 3*a(n-1) - 4*a(n-3), with a(0)=1, a(1)=2, a(2)=4, a(3)=9.

The programs for A136298, the canonical program `A136298.P9408471787013603673` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136298 has offset 0).

The definition of A136298 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-4*a(n-3)` (program `A136298.P9408471787013603673`, by `A136298.P9408471787013603673.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136298.P17816912987841077258

`ogf((1-x-2x^2+x^3)/(1-3x+4x^3))`
-/

namespace A136298.P17816912987841077258
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -2, 1] [1, -3, 0, 4] n

end

end A136298.P17816912987841077258

namespace A136298

/-- `ogf((1-x-2x^2+x^3)/(1-3x+4x^3))` -/
def P17816912987841077258.Spec : Prop :=
  ∀ n, P17816912987841077258.a n = A136298 n

/-- Found by the tactic `generating_function`. -/
theorem P17816912987841077258.correct : P17816912987841077258.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136298, Nat.add_sub_cancel, A136298.P17816912987841077258.a, A136298.P9408471787013603673.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A136298

/-! ## A136298.P9408471787013603673

`3*a(n-1)-4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=9`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136298

/-- `3*a(n-1)-4*a(n-3)` -/
def P9408471787013603673.Spec : Prop :=
  ∀ n, P9408471787013603673.a n = A136298 n

theorem P9408471787013603673.correct : P9408471787013603673.Spec := by
  intro n
  simp only [A136298]

end A136298

/-! ## A136298.P16633431335495071599

`2^(n+1)-A136299(n)`
-/

namespace A136298.P16633431335495071599
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A136299 n

end

end A136298.P16633431335495071599

namespace A136298

/-- `2^(n+1)-A136299(n)` -/
def P16633431335495071599.Spec : Prop :=
  ∀ n, P16633431335495071599.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16633431335495071599.correct : P16633431335495071599.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P16633431335495071599.a, A136298.P9408471787013603673.a] [A136299, A136299.P10708239343404160645.a]

end A136298

/-! ## A136298.P12793613120431613152

`A000051(n)+A000225(n)-A136299(n)`
-/

namespace A136298.P12793613120431613152
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n + (A000225 n - A136299 n)

end

end A136298.P12793613120431613152

namespace A136298

/-- `A000051(n)+A000225(n)-A136299(n)` -/
def P12793613120431613152.Spec : Prop :=
  ∀ n, P12793613120431613152.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12793613120431613152.correct : P12793613120431613152.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P12793613120431613152.a, A136298.P9408471787013603673.a] [A000051, A000051.P14067217022188782580.a, A000225, A000225.P6535533121115206393.a, A136299, A136299.P10708239343404160645.a]

end A136298

/-! ## A136298.P16717283003968163078

`A159694(n-2)-a(n-1)` with `a(0)=1, a(1)=2`
-/

namespace A136298.P16717283003968163078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.rec [1, 2] fun n a =>
  A159694 (n - 2) - a (n - 1)

end

end A136298.P16717283003968163078

namespace A136298

/-- `A159694(n-2)-a(n-1)` -/
def P16717283003968163078.Spec : Prop :=
  ∀ n, P16717283003968163078.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P16717283003968163078.correct : P16717283003968163078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P16717283003968163078.a, A136298.P9408471787013603673.a] [A159694, A159694.P9554522275770969141.a]

end A136298

/-! ## A136298.P9653729900819821619

`(A175656(n)+A011782(n))/2`
-/

namespace A136298.P9653729900819821619
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A175656 n + A011782 n : ℚ) / 2

end

end A136298.P9653729900819821619

namespace A136298

/-- `(A175656(n)+A011782(n))/2` -/
def P9653729900819821619.Spec : Prop :=
  ∀ n, P9653729900819821619.a n = (A136298 n : ℚ)

end A136298

/-! ## A136298.P3374021870278378112

`A172481(n)+A139790(n)-A136299(n)`
-/

namespace A136298.P3374021870278378112
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n + (A139790 n - A136299 n)

end

end A136298.P3374021870278378112

namespace A136298

/-- `A172481(n)+A139790(n)-A136299(n)` -/
def P3374021870278378112.Spec : Prop :=
  ∀ n, P3374021870278378112.a n = A136298 n

end A136298

/-! ## A136298.P12453555766621226226

`Δ[A111297(n)]-a(n-1)` with `a(0)=1`
-/

namespace A136298.P12453555766621226226
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A111297 n

def a : ℕ → ℤ := SequenceMachineLib.rec [1] fun n a =>
  f1 (n + 1) - f1 n - a (n - 1)

end

end A136298.P12453555766621226226

namespace A136298

/-- `Δ[A111297(n)]-a(n-1)` -/
def P12453555766621226226.Spec : Prop :=
  ∀ n, P12453555766621226226.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P12453555766621226226.correct : P12453555766621226226.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P12453555766621226226.f1, A136298.P12453555766621226226.a, A136298.P9408471787013603673.a] [A111297, A111297.P3373144259820617431.a]

end A136298

/-! ## A136298.P6442304530094424273

`A139790(n)+A139756(n)`
-/

namespace A136298.P6442304530094424273
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139790 n + A139756 n

end

end A136298.P6442304530094424273

namespace A136298

/-- `A139790(n)+A139756(n)` -/
def P6442304530094424273.Spec : Prop :=
  ∀ n, P6442304530094424273.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6442304530094424273.correct : P6442304530094424273.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P6442304530094424273.a, A136298.P9408471787013603673.a] [A139756, A139756.P3003362342514748727.a, A139790, A139790.P14669236720214145597.a]

end A136298

/-! ## A136298.P12639603637386251447

`A034007(n+2)-A172481(n)`
-/

namespace A136298.P12639603637386251447
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A034007 (n + 2) - A172481 n

end

end A136298.P12639603637386251447

namespace A136298

/-- `A034007(n+2)-A172481(n)` -/
def P12639603637386251447.Spec : Prop :=
  ∀ n, P12639603637386251447.a n = A136298 n

end A136298

/-! ## A136298.P16135918108717608482

`A045623(n)-A140960(n)/2`
-/

namespace A136298.P16135918108717608482
noncomputable section

def a : ℕ → ℚ := SequenceMachineLib.memo fun n =>
  (A045623 n : ℚ) - (A140960 n : ℚ) / 2

end

end A136298.P16135918108717608482

namespace A136298

/-- `A045623(n)-A140960(n)/2` -/
def P16135918108717608482.Spec : Prop :=
  ∀ n, P16135918108717608482.a n = (A136298 n : ℚ)

end A136298

/-! ## A136298.P3974693831480144197

`A172481(n+1)-A045891(n+1)`
-/

namespace A136298.P3974693831480144197
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 (n + 1) - A045891 (n + 1)

end

end A136298.P3974693831480144197

namespace A136298

/-- `A172481(n+1)-A045891(n+1)` -/
def P3974693831480144197.Spec : Prop :=
  ∀ n, P3974693831480144197.a n = A136298 n

end A136298

/-! ## A136298.P9931632162656483065

`A084858(n)-A113861(n+1)`
-/

namespace A136298.P9931632162656483065
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A084858 n - A113861 (n + 1)

end

end A136298.P9931632162656483065

namespace A136298

/-- `A084858(n)-A113861(n+1)` -/
def P9931632162656483065.Spec : Prop :=
  ∀ n, P9931632162656483065.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P9931632162656483065.correct : P9931632162656483065.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P9931632162656483065.a, A136298.P9408471787013603673.a] [A084858, A084858.P6395500371567663106.a, A113861, A113861.P9034229237717301485.a]

end A136298

/-! ## A136298.P6251980645409764356

`A098156(n+1)-A045883(n+1)`
-/

namespace A136298.P6251980645409764356
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A098156 (n + 1) - A045883 (n + 1)

end

end A136298.P6251980645409764356

namespace A136298

/-- `A098156(n+1)-A045883(n+1)` -/
def P6251980645409764356.Spec : Prop :=
  ∀ n, P6251980645409764356.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6251980645409764356.correct : P6251980645409764356.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P6251980645409764356.a, A136298.P9408471787013603673.a] [A045883, A045883.P18250751842134863464.a, A098156, A098156.P10348490731476923558.a]

end A136298

/-! ## A136298.P13053306036359890857

`A127984(n+1)+A045623(n)-A001792(n)`
-/

namespace A136298.P13053306036359890857
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127984 (n + 1) + (A045623 n - A001792 n)

end

end A136298.P13053306036359890857

namespace A136298

/-- `A127984(n+1)+A045623(n)-A001792(n)` -/
def P13053306036359890857.Spec : Prop :=
  ∀ n, P13053306036359890857.a n = A136298 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P13053306036359890857.correct : P13053306036359890857.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136298] [A136298.P13053306036359890857.a, A136298.P9408471787013603673.a] [A001792, A001792.P8277491211121309808.a, A045623, A045623.P6583215818188714141.a, A127984, A127984.P2426901999184663514.a]

end A136298

/-! ## A136298.P2420771956482305967

`A172481(n+1)+A045623(n)-A045623(n+1)`
-/

namespace A136298.P2420771956482305967
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 (n + 1) + (A045623 n - A045623 (n + 1))

end

end A136298.P2420771956482305967

namespace A136298

/-- `A172481(n+1)+A045623(n)-A045623(n+1)` -/
def P2420771956482305967.Spec : Prop :=
  ∀ n, P2420771956482305967.a n = A136298 n

end A136298

/-! ## A136298.P11138370788890356011

`A001792(n+1)-(A136299(n)+A001787(n+1))`
-/

namespace A136298.P11138370788890356011
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001792 (n + 1) - (A136299 n + A001787 (n + 1))

end

end A136298.P11138370788890356011

namespace A136298

/-- `A001792(n+1)-(A136299(n)+A001787(n+1))` -/
def P11138370788890356011.Spec : Prop :=
  ∀ n, P11138370788890356011.a n = A136298 n

end A136298

/-!
# A136299: a(n) = 3*a(n-1) - 4*a(n-3), with a(0)=1, a(1)=2, a(2)=4, a(3)=7.

The programs for A136299, the canonical program `A136299.P10708239343404160645` is in `Seq.B000.C024`. Each `Spec` is the claim that a program equals the definition of its sequence at every index (A136299 has offset 0).

The definition of A136299 is `verified`: the Lean definition is proven equivalent to the name formula of the sequence (the formula in its OEIS name, parsed automatically): `3*a(n-1)-4*a(n-3)` (program `A136299.P10708239343404160645`, by `A136299.P10708239343404160645.correct`). Lean does not check the parsing of the name. A proof of the Spec of a program (its theorem correct) shows that the program equals the Lean definition, so it is as trusted as the definition: verified.
-/

/-! ## A136299.P17092732488337080225

`ogf((1-x-2x^2-x^3)/(1-3x+4x^3))`
-/

namespace A136299.P17092732488337080225
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  SequenceMachineLib.ogf [1, -1, -2, -1] [1, -3, 0, 4] n

end

end A136299.P17092732488337080225

namespace A136299

/-- `ogf((1-x-2x^2-x^3)/(1-3x+4x^3))` -/
def P17092732488337080225.Spec : Prop :=
  ∀ n, P17092732488337080225.a n = A136299 n

/-- Found by the tactic `generating_function`. -/
theorem P17092732488337080225.correct : P17092732488337080225.Spec := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    simp only [A136299, Nat.add_sub_cancel, A136299.P17092732488337080225.a, A136299.P10708239343404160645.a, SequenceMachineLib.memo_apply] at ih ⊢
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
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        simp (disch := omega) only [ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.rec_of_le, show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith
      | rw [SequenceMachineLib.rec_of_le (n := m + 4) _ _ (by simp)]
        simp only [show m + 4 - 1 = m + 3 by omega, show m + 3 < m + 4 by omega, show m + 4 - 3 = m + 1 by omega, show m + 1 < m + 4 by omega, ↓reduceIte]
        try push_cast
        simp (disch := omega) only [← ih]
        simp (disch := (simp only [List.length_cons, List.length_nil]; omega)) only [SequenceMachineLib.ogf_eq_lags, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
        try push_cast
        first | ring1 | omega | (push_cast; ring1) | (field_simp; ring1) | (push_cast; field_simp; ring1) | (ring_nf; omega) | linarith

end A136299

/-! ## A136299.P10708239343404160645

`3*a(n-1)-4*a(n-3)` with `a(0)=1, a(1)=2, a(2)=4, a(3)=7`

The canonical program, it is in `Seq.B000.C024`.
-/

namespace A136299

/-- `3*a(n-1)-4*a(n-3)` -/
def P10708239343404160645.Spec : Prop :=
  ∀ n, P10708239343404160645.a n = A136299 n

theorem P10708239343404160645.correct : P10708239343404160645.Spec := by
  intro n
  simp only [A136299]

end A136299

/-! ## A136299.P15932809942911189561

`2^(n+1)-A136298(n)`
-/

namespace A136299.P15932809942911189561
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  (2 ^ (n + 1) : ℤ) - A136298 n

end

end A136299.P15932809942911189561

namespace A136299

/-- `2^(n+1)-A136298(n)` -/
def P15932809942911189561.Spec : Prop :=
  ∀ n, P15932809942911189561.a n = A136299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15932809942911189561.correct : P15932809942911189561.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136299] [A136299.P15932809942911189561.a, A136299.P10708239343404160645.a] [A136298, A136298.P9408471787013603673.a]

end A136299

/-! ## A136299.P3667510838233926355

`A000051(n)+A000225(n)-A136298(n)`
-/

namespace A136299.P3667510838233926355
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A000051 n + (A000225 n - A136298 n)

end

end A136299.P3667510838233926355

namespace A136299

/-- `A000051(n)+A000225(n)-A136298(n)` -/
def P3667510838233926355.Spec : Prop :=
  ∀ n, P3667510838233926355.a n = A136299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3667510838233926355.correct : P3667510838233926355.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136299] [A136299.P3667510838233926355.a, A136299.P10708239343404160645.a] [A000051, A000051.P14067217022188782580.a, A000225, A000225.P6535533121115206393.a, A136298, A136298.P9408471787013603673.a]

end A136299

/-! ## A136299.P11759234528682714390

`A139790(n)+A172481(n)-A136298(n)`
-/

namespace A136299.P11759234528682714390
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A139790 n + (A172481 n - A136298 n)

end

end A136299.P11759234528682714390

namespace A136299

/-- `A139790(n)+A172481(n)-A136298(n)` -/
def P11759234528682714390.Spec : Prop :=
  ∀ n, P11759234528682714390.a n = A136299 n

end A136299

/-! ## A136299.P6388896646289357529

`A172481(n)-A139756(n)`
-/

namespace A136299.P6388896646289357529
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n - A139756 n

end

end A136299.P6388896646289357529

namespace A136299

/-- `A172481(n)-A139756(n)` -/
def P6388896646289357529.Spec : Prop :=
  ∀ n, P6388896646289357529.a n = A136299 n

end A136299

/-! ## A136299.P11253175239672982412

`A172481(n)-∑[A049610(n)]`
-/

namespace A136299.P11253175239672982412
noncomputable section

def f1 : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A049610 n

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 n - ∑ j ∈ Finset.range (n + 1), f1 j

end

end A136299.P11253175239672982412

namespace A136299

/-- `A172481(n)-∑[A049610(n)]` -/
def P11253175239672982412.Spec : Prop :=
  ∀ n, P11253175239672982412.a n = A136299 n

end A136299

/-! ## A136299.P15403049462944162078

`A045891(n+1)-A045883(n)`
-/

namespace A136299.P15403049462944162078
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A045891 (n + 1) - A045883 n

end

end A136299.P15403049462944162078

namespace A136299

/-- `A045891(n+1)-A045883(n)` -/
def P15403049462944162078.Spec : Prop :=
  ∀ n, P15403049462944162078.a n = A136299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P15403049462944162078.correct : P15403049462944162078.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136299] [A136299.P15403049462944162078.a, A136299.P10708239343404160645.a] [A045883, A045883.P18250751842134863464.a, A045891, A045891.P15686489490705584355.a]

end A136299

/-! ## A136299.P3227693231571041585

`A136298(n+1)-A045623(n)`
-/

namespace A136299.P3227693231571041585
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A136298 (n + 1) - A045623 n

end

end A136299.P3227693231571041585

namespace A136299

/-- `A136298(n+1)-A045623(n)` -/
def P3227693231571041585.Spec : Prop :=
  ∀ n, P3227693231571041585.a n = A136299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P3227693231571041585.correct : P3227693231571041585.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136299] [A136299.P3227693231571041585.a, A136299.P10708239343404160645.a] [A045623, A045623.P6583215818188714141.a, A136298, A136298.P9408471787013603673.a]

end A136299

/-! ## A136299.P17378330912862498622

`A172481(A000007(n)+n)-A097067(n)`
-/

namespace A136299.P17378330912862498622
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 (A000007 n + (n : ℤ)).toNat - A097067 n

end

end A136299.P17378330912862498622

namespace A136299

/-- `A172481(A000007(n)+n)-A097067(n)` -/
def P17378330912862498622.Spec : Prop :=
  ∀ n, P17378330912862498622.a n = A136299 n

end A136299

/-! ## A136299.P2344500834260618791

`A172481(xor(n, A000007(n)))-A097067(n)`
-/

namespace A136299.P2344500834260618791
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A172481 (Int.xor (n : ℤ) (A000007 n)).toNat - A097067 n

end

end A136299.P2344500834260618791

namespace A136299

/-- `A172481(xor(n, A000007(n)))-A097067(n)` -/
def P2344500834260618791.Spec : Prop :=
  ∀ n, P2344500834260618791.a n = A136299 n

end A136299

/-! ## A136299.P6572301036562889803

`A127984(n+2)-(A045623(n)+A001792(n))`
-/

namespace A136299.P6572301036562889803
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A127984 (n + 2) - (A045623 n + A001792 n)

end

end A136299.P6572301036562889803

namespace A136299

/-- `A127984(n+2)-(A045623(n)+A001792(n))` -/
def P6572301036562889803.Spec : Prop :=
  ∀ n, P6572301036562889803.a n = A136299 n

/-- Found by the tactic `keepers_merged_references`. -/
theorem P6572301036562889803.correct : P6572301036562889803.Spec := by
  sequence_tactic Tactics.keepers_merged_references [A136299] [A136299.P6572301036562889803.a, A136299.P10708239343404160645.a] [A001792, A001792.P8277491211121309808.a, A045623, A045623.P6583215818188714141.a, A127984, A127984.P2426901999184663514.a]

end A136299

/-! ## A136299.P3549291089215463412

`A001787(n+1)+A045891(n+1)-A113861(n+2)`
-/

namespace A136299.P3549291089215463412
noncomputable section

def a : ℕ → ℤ := SequenceMachineLib.memo fun n =>
  A001787 (n + 1) + (A045891 (n + 1) - A113861 (n + 2))

end

end A136299.P3549291089215463412

namespace A136299

/-- `A001787(n+1)+A045891(n+1)-A113861(n+2)` -/
def P3549291089215463412.Spec : Prop :=
  ∀ n, P3549291089215463412.a n = A136299 n

end A136299

